use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use diagnostics::Span;
use lexer::Symbol;
use parser::{
    BinOp, Block, ContractClause, ElseBranch, Expr, ExprId, FnKind, QuantifierKind, Stmt, UnaryOp,
};
use sema::{
    AxiomId, ConstParamDef, ConstVal, DefId, FnId, IntWidth, ResolvedTraitImpl, SemaResult,
    Signedness, StructId, Ty, TypeParamDef,
};

use super::adts::{sanitize_lean_ident, tuple_ctor_lean};
use super::match_vc::collect_pattern_bound_syms;
use super::{
    LeanDecl, TranslateEnv, VcGen, VcKind, conjoin_props, int_range_strings, tarjan_scc,
    unwrap_ref_ty,
};

pub(super) type DeferredRecSpec<'a> = (usize, &'a Expr, String);

impl<'a> VcGen<'a> {
    // ========================================================================
    // Pass 1: `spec fn` Pre-Pass (Tarjan SCC: Acyclic + Self-Recursive `decreases`)
    // ========================================================================

    pub(super) fn emit_spec_fns_pre_traits(
        &mut self,
    ) -> (Vec<DeferredRecSpec<'a>>, Vec<Vec<usize>>) {
        let mut spec_indices = Vec::new();
        for (idx, f) in self.fn_decls.iter().enumerate() {
            if f.kind == FnKind::Spec {
                spec_indices.push(idx);
            }
        }
        if spec_indices.is_empty() {
            return (Vec::new(), Vec::new());
        }

        let deps = self.build_spec_fn_deps(&spec_indices);
        let sccs = tarjan_scc(&spec_indices, &deps);

        let mut deferred_rec = Vec::new();
        let mut remaining = Vec::new();
        let mut deferred_nodes: HashSet<usize> = HashSet::new();

        for comp in sccs {
            let needs_traits = comp.iter().any(|&idx| {
                let sig = &self.sema.symbols.fns[idx];
                let f = self.fn_decls[idx];
                sig.type_params.iter().any(|tp| !tp.bounds.is_empty())
                    || self.sema.symbols.impl_method_info.contains_key(&sig.id)
                    || block_mentions_trait_method(&f.body, self.sema)
                    || f.contracts.iter().any(|c| match c {
                        ContractClause::Decreases { expr, .. } => {
                            expr_mentions_trait_method(expr, self.sema)
                        }
                        _ => false,
                    })
                    || deps
                        .get(&idx)
                        .is_some_and(|cs| cs.iter().any(|c| deferred_nodes.contains(c)))
            });

            if needs_traits {
                for &idx in &comp {
                    deferred_nodes.insert(idx);
                }
                remaining.push(comp);
            } else {
                self.emit_single_spec_scc(comp, &deps, &mut deferred_rec);
            }
        }

        (deferred_rec, remaining)
    }

    pub(super) fn emit_spec_fns_post_traits(
        &mut self,
        remaining: Vec<Vec<usize>>,
    ) -> (Vec<DeferredRecSpec<'a>>, Vec<Vec<usize>>) {
        if remaining.is_empty() {
            return (Vec::new(), Vec::new());
        }
        let spec_indices: Vec<usize> = self
            .fn_decls
            .iter()
            .enumerate()
            .filter_map(|(i, f)| (f.kind == FnKind::Spec).then_some(i))
            .collect();
        let deps = self.build_spec_fn_deps(&spec_indices);

        let mut deferred_rec = Vec::new();
        let mut post_impl = Vec::new();
        let mut post_impl_nodes: HashSet<usize> = HashSet::new();

        for comp in remaining {
            let needs_post_impl = comp.iter().any(|&idx| {
                self.spec_fn_needs_post_impl(idx)
                    || deps
                        .get(&idx)
                        .is_some_and(|cs| cs.iter().any(|c| post_impl_nodes.contains(c)))
            });

            if needs_post_impl {
                for &idx in &comp {
                    post_impl_nodes.insert(idx);
                }
                post_impl.push(comp);
            } else {
                self.emit_single_spec_scc(comp, &deps, &mut deferred_rec);
            }
        }

        (deferred_rec, post_impl)
    }

    pub(super) fn emit_spec_fn_sccs(
        &mut self,
        sccs: Vec<Vec<usize>>,
    ) -> Vec<(usize, &'a Expr, String)> {
        if sccs.is_empty() {
            return Vec::new();
        }
        let spec_indices: Vec<usize> = self
            .fn_decls
            .iter()
            .enumerate()
            .filter_map(|(i, f)| (f.kind == FnKind::Spec).then_some(i))
            .collect();
        let deps = self.build_spec_fn_deps(&spec_indices);
        let mut deferred_rec = Vec::new();
        for comp in sccs {
            self.emit_single_spec_scc(comp, &deps, &mut deferred_rec);
        }
        deferred_rec
    }

    fn build_spec_fn_deps(&self, spec_indices: &[usize]) -> HashMap<usize, Vec<usize>> {
        let mut deps: HashMap<usize, Vec<usize>> = HashMap::new();
        for &idx in spec_indices {
            let active_tps = &self.sema.symbols.fns[idx].type_params;
            let mut called = Vec::new();
            for clause in &self.fn_decls[idx].contracts {
                if let ContractClause::Decreases { expr, .. } = clause {
                    collect_spec_calls_in_expr(expr, active_tps, self.sema, &mut called);
                }
            }
            collect_spec_calls_in_block(
                &self.fn_decls[idx].body,
                active_tps,
                self.sema,
                &mut called,
            );
            deps.insert(idx, called);
        }
        deps
    }

    fn emit_single_spec_scc(
        &mut self,
        comp: Vec<usize>,
        deps: &HashMap<usize, Vec<usize>>,
        deferred_rec: &mut Vec<(usize, &'a Expr, String)>,
    ) {
        if comp.len() > 1 {
            // Mutually recursive `spec fn`s are strictly rejected with `E0501`.
            for idx in comp {
                let f = self.fn_decls[idx];
                let name = self
                    .sema
                    .symbols
                    .fn_display_name(FnId(idx as u32), self.interner);
                self.fn_name = name.clone();
                self.binders.clear();
                self.hyps.clear();
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("spec function `{name}`"),
                    f.span,
                    format!(
                        "mutually recursive `spec fn` `{name}` is not supported in Lean 4 VCGen"
                    ),
                );
            }
        } else {
            let idx = comp[0];
            let is_self_rec = deps.get(&idx).is_some_and(|c| c.contains(&idx));
            if is_self_rec {
                if let Some(item) = self.emit_recursive_spec_fn(idx, deps) {
                    deferred_rec.push(item);
                }
            } else {
                self.emit_spec_fn(idx);
            }
        }
    }

    fn spec_fn_needs_post_impl(&self, fn_idx: usize) -> bool {
        let sig = &self.sema.symbols.fns[fn_idx];
        let f = self.fn_decls[fn_idx];
        block_needs_concrete_trait_dict(&f.body, &sig.type_params, self.sema)
            || f.contracts.iter().any(|c| match c {
                ContractClause::Decreases { expr, .. } => {
                    expr_needs_concrete_trait_dict(expr, &sig.type_params, self.sema)
                }
                _ => false,
            })
    }

    pub(super) fn axiom_needs_post_impl(&self, ax_idx: usize) -> bool {
        let sig = &self.sema.symbols.axioms[ax_idx];
        let decl = self.axiom_decls[ax_idx];
        decl.contracts.iter().any(|c| match c {
            ContractClause::Requires { expr, .. } | ContractClause::Ensures { expr, .. } => {
                expr_needs_concrete_trait_dict(expr, &sig.type_params, self.sema)
            }
            _ => false,
        })
    }

    // ========================================================================
    // Pass 1b: Struct Representation Invariant Predicates (`spec_inv_<S>`)
    // ========================================================================

    pub(super) fn emit_all_struct_invariants(&mut self) {
        // Any struct with invariants that could not be emitted in Pass 0 is strictly untranslatable.
        for (idx, sdecl) in self.struct_decls.iter().enumerate() {
            let sid = StructId(idx as u32);
            if !sdecl.invariants.is_empty() && !self.emitted_structs.contains(&sid) {
                self.untranslatable_inv_structs.insert(sid);
            }
        }

        let order = self.emitted_struct_order.clone();
        for sid in order {
            let idx = sid.0 as usize;
            let Some(sdecl) = self.struct_decls.get(idx).copied() else {
                continue;
            };
            if sdecl.invariants.is_empty() {
                continue;
            }
            let sdef = self.sema.symbols.structs[idx].clone();
            let self_ty = Ty::Struct(
                sid,
                sdef.type_params
                    .iter()
                    .enumerate()
                    .map(|(i, tp)| Ty::Param {
                        index: i as u32,
                        name: tp.name,
                    })
                    .collect(),
                sdef.const_params
                    .iter()
                    .enumerate()
                    .map(|(j, cp)| ConstVal::Param {
                        index: j as u32,
                        name: cp.name,
                    })
                    .collect(),
            );
            let Some(self_lean_ty) = self.lean_type_for(&self_ty) else {
                self.untranslatable_inv_structs.insert(sid);
                continue;
            };

            self.current_type_params = sdef.type_params.clone();
            self.current_const_params = sdef.const_params.clone();

            let mut param_vars: HashMap<Symbol, String> = HashMap::new();
            if let Some(self_sym) = self.interner.lookup("self") {
                param_vars.insert(self_sym, "v_self".into());
            }
            let env = TranslateEnv {
                var_expr: &param_vars,
                old_expr: &param_vars,
                result_term: None,
                type_subst: &[],
                const_subst: &[],
                active_type_params: &sdef.type_params,
                active_const_params: &sdef.const_params,
            };

            let mut inv_props = Vec::new();
            let mut ok = true;
            for clause in &sdecl.invariants {
                if let ContractClause::Invariant { expr, .. } = clause {
                    if let Some(p) = self.translate_prop_in(expr, &env) {
                        inv_props.push(p);
                    } else {
                        ok = false;
                        break;
                    }
                }
            }

            self.current_type_params.clear();
            self.current_const_params.clear();

            if !ok {
                self.untranslatable_inv_structs.insert(sid);
                continue;
            }

            let inv_name = self.struct_inv_lean_names[idx].clone();
            let mut sig_str =
                self.format_generic_header(&sdef.type_params, &sdef.const_params, true);
            let _ = write!(sig_str, " (v_self : {self_lean_ty})");
            let body = conjoin_props(&inv_props);
            let code = format!(
                "@[simp, grind =] noncomputable def {inv_name}{sig_str} : Prop :=\n  {body}"
            );

            self.module_decls.push(LeanDecl {
                code,
                unfold_in_goal: None,
                is_recursive_spec: false,
                error_anchor: None,
            });
            self.emitted_inv_structs.insert(sid);
        }
    }

    fn emit_recursive_spec_fn(
        &mut self,
        fn_idx: usize,
        deps: &HashMap<usize, Vec<usize>>,
    ) -> Option<(usize, &'a Expr, String)> {
        let f = self.fn_decls[fn_idx];
        let sig = self.sema.symbols.fns[fn_idx].clone();
        let fid = FnId(fn_idx as u32);
        let raw_name = self.sema.symbols.fn_display_name(fid, self.interner);
        let spec_name = self.spec_fn_lean_names[fn_idx].clone();

        self.fn_name = raw_name.clone();
        self.current_type_params = sig.type_params.clone();
        self.current_const_params = sig.const_params.clone();
        self.binders.clear();
        self.hyps.clear();

        // Ensure all non-self callees are already translated.
        if let Some(callees) = deps.get(&fn_idx) {
            for &c_idx in callees {
                if c_idx != fn_idx && !self.translated_spec_fns.contains(&FnId(c_idx as u32)) {
                    self.push_unsupported(
                        VcKind::Postcondition,
                        format!("recursive spec function `{raw_name}`"),
                        f.span,
                        format!(
                            "recursive `spec fn` `{raw_name}` calls untranslatable spec function `{}`",
                            self.sema
                                .symbols
                                .fn_display_name(FnId(c_idx as u32), self.interner)
                        ),
                    );
                    self.current_type_params.clear();
                    self.current_const_params.clear();
                    return None;
                }
            }
        }

        let Some((dec_expr, dec_span)) = f.contracts.iter().find_map(|c| match c {
            ContractClause::Decreases { expr, span } => Some((expr, *span)),
            _ => None,
        }) else {
            self.push_unsupported(
                VcKind::Postcondition,
                format!("recursive spec function `{raw_name}`"),
                f.span,
                format!("recursive `spec fn` `{raw_name}` is missing a `decreases` clause"),
            );
            self.current_type_params.clear();
            self.current_const_params.clear();
            return None;
        };

        let Some(ret_lean_ty) = self.lean_type_for(&sig.ret) else {
            self.push_unsupported(
                VcKind::Postcondition,
                format!("recursive spec function `{raw_name}`"),
                f.span,
                format!(
                    "return type of recursive `spec fn` `{raw_name}` is outside the supported Lean 4 fragment"
                ),
            );
            self.current_type_params.clear();
            self.current_const_params.clear();
            return None;
        };

        let mut param_vars: HashMap<Symbol, String> = HashMap::new();
        let mut param_decls: Vec<(String, String)> = Vec::with_capacity(sig.params.len());
        let mut param_bounds: Vec<String> = Vec::new();
        let (min_usize, max_usize) =
            int_range_strings(Signedness::Unsigned, IntWidth::Ptr, self.ptr_width);
        for j in 0..sig.const_params.len() {
            param_bounds.push(format!("({min_usize} <= (c_{j}) ∧ (c_{j}) <= {max_usize})"));
        }
        for p in &sig.params {
            let Some(pty) = self.lean_type_for(&p.ty) else {
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("recursive spec function `{raw_name}`"),
                    f.span,
                    format!(
                        "parameter `{}` of recursive `spec fn` `{raw_name}` has unsupported type in Lean 4 VCGen",
                        self.interner.resolve(p.name)
                    ),
                );
                self.current_type_params.clear();
                self.current_const_params.clear();
                return None;
            };
            let lean_var = sanitize_lean_ident(self.interner.resolve(p.name));
            self.collect_type_bounds(&p.ty, &lean_var, &mut param_bounds);
            param_vars.insert(p.name, lean_var.clone());
            param_decls.push((lean_var, pty));
        }

        let param_env = TranslateEnv {
            var_expr: &param_vars,
            old_expr: &param_vars,
            result_term: None,
            type_subst: &[],
            const_subst: &[],
            active_type_params: &sig.type_params,
            active_const_params: &sig.const_params,
        };

        // Translate `decreases` BEFORE adding `fid` to `translated_spec_fns`.
        let Some(dec_str) = self.translate_term_in(dec_expr, &param_env, false) else {
            self.push_unsupported(
                VcKind::Postcondition,
                format!("recursive spec function `{raw_name}`"),
                dec_span,
                format!(
                    "`decreases` measure of recursive `spec fn` `{raw_name}` cannot be translated into Lean 4"
                ),
            );
            self.current_type_params.clear();
            self.current_const_params.clear();
            return None;
        };

        // Pre-insert `fid` and mark `active_rec_spec_fn` while translating the body.
        self.translated_spec_fns.insert(fid);
        self.active_rec_spec_fn = Some(fid);
        let body_str = if sig.ret == Ty::Prop {
            self.translate_spec_block_prop(&f.body, &param_env)
        } else {
            self.translate_spec_block_term(&f.body, &param_env, false)
        };
        self.active_rec_spec_fn = None;

        let Some(body_str) = body_str else {
            self.translated_spec_fns.remove(&fid);
            self.push_unsupported(
                VcKind::Postcondition,
                format!("recursive spec function `{raw_name}`"),
                f.span,
                format!(
                    "body of recursive `spec fn` `{raw_name}` uses constructs outside the supported Lean 4 translation fragment"
                ),
            );
            self.current_type_params.clear();
            self.current_const_params.clear();
            return None;
        };

        let guarded_body = if param_bounds.is_empty() {
            body_str
        } else {
            let Some(default_term) = self.default_lean_term(&sig.ret) else {
                self.translated_spec_fns.remove(&fid);
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("recursive spec function `{raw_name}`"),
                    f.span,
                    format!(
                        "cannot construct default fallback term for return type of recursive `spec fn` `{raw_name}`"
                    ),
                );
                self.current_type_params.clear();
                self.current_const_params.clear();
                return None;
            };
            let bounds_prop = conjoin_props(&param_bounds);
            format!("(if ({bounds_prop}) then ({body_str}) else ({default_term}))")
        };

        let mut param_sig_str =
            self.format_generic_header(&sig.type_params, &sig.const_params, true);
        for (n, t) in &param_decls {
            let _ = write!(param_sig_str, " ({n} : {t})");
        }

        let code = format!(
            "@[grind =] noncomputable def {spec_name}{param_sig_str} : {ret_lean_ty} :=\n  {guarded_body}\ntermination_by (({dec_str}) + 1).toNat\ndecreasing_by all_goals (simp_wf; first | omega | grind)"
        );

        self.push_emitted_decl(LeanDecl {
            code,
            unfold_in_goal: None,
            is_recursive_spec: true,
            error_anchor: Some((raw_name, dec_span)),
        });

        self.current_type_params.clear();
        self.current_const_params.clear();
        // Defer termination VCs until Pass 1c (after `spec_inv_<S>` predicates exist).
        Some((fn_idx, dec_expr, dec_str))
    }

    fn default_lean_term(&self, ty: &Ty) -> Option<String> {
        match ty {
            Ty::Int(_, _) | Ty::IntVar | Ty::MathInt | Ty::MathNat => Some("0".into()),
            Ty::Bool => Some("false".into()),
            Ty::Unit | Ty::Never => Some("()".into()),
            Ty::Prop => Some("False".into()),
            Ty::Param { index, .. } => Some(format!("(default : T_{index})")),
            Ty::Seq(elem) | Ty::Slice(elem) | Ty::Array(elem, _) => {
                let elem_lean = self.lean_type_for(elem)?;
                if elem_lean == "Prop" {
                    return None;
                }
                let elem_def = self.default_lean_term(elem)?;
                Some(format!(
                    "({{ len := 0, data := fun (_ : Int) => ({elem_def}) }} : Seq {elem_lean})"
                ))
            }
            Ty::Tuple(elems) => {
                if elems.is_empty() {
                    Some("()".into())
                } else if elems.len() == 1 {
                    self.default_lean_term(&elems[0])
                } else {
                    let mut defs = Vec::with_capacity(elems.len());
                    for e in elems {
                        defs.push(self.default_lean_term(e)?);
                    }
                    Some(tuple_ctor_lean(&defs))
                }
            }
            Ty::Struct(sid, args, cargs) | Ty::StructView(sid, args, cargs) => {
                if !self.emitted_structs.contains(sid) {
                    return None;
                }
                let sdef = self.sema.symbols.structs.get(sid.0 as usize)?;
                let mut fdefs = Vec::with_capacity(sdef.fields.len());
                for f in &sdef.fields {
                    let fty = f.ty.subst(args, cargs);
                    let ft = self.default_lean_term(&fty)?;
                    fdefs.push(ft);
                }
                self.lean_struct_ctor_app(*sid, args, &fdefs)
            }
            Ty::Enum(eid, args, cargs) | Ty::EnumView(eid, args, cargs) => {
                if !self.emitted_enums.contains(eid) {
                    return None;
                }
                let edef = self.sema.symbols.enums.get(eid.0 as usize)?;
                for (v_idx, vdef) in edef.variants.iter().enumerate() {
                    let mut fdefs = Vec::with_capacity(vdef.fields.len());
                    let mut ok = true;
                    for fty in &vdef.fields {
                        let sub_fty = fty.subst(args, cargs);
                        if let Some(ft) = self.default_lean_term(&sub_fty) {
                            fdefs.push(ft);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        return self.lean_variant_ctor_app(*eid, v_idx as u32, args, &fdefs);
                    }
                }
                None
            }
            Ty::Ref { inner, .. } => self.default_lean_term(inner),
            _ => None,
        }
    }

    pub(super) fn gen_spec_fn_termination_vcs(
        &mut self,
        fn_idx: usize,
        dec_expr: &Expr,
        dec_str: &str,
    ) {
        let f = self.fn_decls[fn_idx];
        let sig = self.sema.symbols.fns[fn_idx].clone();
        let fid = FnId(fn_idx as u32);

        self.fn_name = self.sema.symbols.fn_display_name(fid, self.interner);
        self.current_type_params = sig.type_params.clone();
        self.current_const_params = sig.const_params.clone();
        self.binders.clear();
        self.hyps.clear();
        self.var_expr.clear();
        self.var_types.clear();
        self.old_expr.clear();
        self.reborrow_scopes.clear();
        self.loop_modified_stack.clear();
        self.fresh_counter = 0;

        self.push_type_param_binders(&sig.type_params);
        self.push_const_param_binders(&sig.const_params);
        self.push_trait_bound_binders(&sig.type_params);
        for p in &sig.params {
            let pname = self.interner.resolve(p.name);
            let lean_var = sanitize_lean_ident(pname);
            if let Some(lean_ty) = self.lean_type_for(&p.ty) {
                self.binders.push((lean_var.clone(), lean_ty));
                self.push_type_bounds(&p.ty, &lean_var);
                self.assume_type_invariants(
                    &p.ty,
                    Some(&lean_var),
                    format!(
                        "type invariant of parameter `{pname}` of `{}`",
                        self.fn_name
                    ),
                    p.span,
                );
                self.var_expr.insert(p.name, lean_var.clone());
                self.old_expr.insert(p.name, lean_var);
                self.var_types.insert(p.name, p.ty.clone());
            } else {
                self.assume_type_invariants(
                    &p.ty,
                    None,
                    format!(
                        "type invariant of parameter `{pname}` of `{}`",
                        self.fn_name
                    ),
                    p.span,
                );
            }
        }

        self.walk_spec_block_term_vcs(&f.body, fid, &sig, dec_expr, dec_str);
        self.current_type_params.clear();
        self.current_const_params.clear();
    }

    fn walk_spec_block_term_vcs(
        &mut self,
        block: &Block,
        fid: FnId,
        sig: &sema::FnSig,
        dec_expr: &Expr,
        dec_str: &str,
    ) {
        let saved_binders_len = self.binders.len();
        let saved_hyps_len = self.hyps.len();
        let saved_vars = self.var_expr.clone();
        let saved_old = self.old_expr.clone();
        let saved_var_types = self.var_types.clone();

        for stmt in &block.stmts {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    self.walk_spec_expr_term_vcs(value, fid, sig, dec_expr, dec_str);
                    if let Some(sym) = *name {
                        let val_ty = self
                            .sema
                            .expr_types
                            .get(&value.id())
                            .cloned()
                            .unwrap_or(Ty::Error);
                        let translated = if val_ty == Ty::Prop {
                            self.translate_prop(value, None)
                        } else {
                            self.translate_term(value, None, false)
                        };
                        self.var_types.insert(sym, val_ty);
                        if let Some(t) = translated {
                            self.var_expr.insert(sym, t.clone());
                            self.old_expr.insert(sym, t);
                        } else {
                            self.var_expr.remove(&sym);
                            self.old_expr.remove(&sym);
                        }
                    }
                }
                Stmt::Expr { expr, .. } => {
                    self.walk_spec_expr_term_vcs(expr, fid, sig, dec_expr, dec_str);
                }
                _ => {}
            }
        }
        if let Some(tail) = &block.tail {
            self.walk_spec_expr_term_vcs(tail, fid, sig, dec_expr, dec_str);
        }

        self.binders.truncate(saved_binders_len);
        self.hyps.truncate(saved_hyps_len);
        self.var_expr = saved_vars;
        self.old_expr = saved_old;
        self.var_types = saved_var_types;
    }

    #[allow(clippy::too_many_arguments)]
    fn check_rec_spec_call_vcs(
        &mut self,
        call_id: ExprId,
        callee_id: Option<ExprId>,
        args: &[&Expr],
        span: Span,
        sig: &sema::FnSig,
        dec_expr: &Expr,
        dec_str: &str,
    ) {
        let call_targs: Vec<Ty> = self
            .sema
            .expr_type_args
            .get(&call_id)
            .or_else(|| callee_id.and_then(|cid| self.sema.expr_type_args.get(&cid)))
            .cloned()
            .unwrap_or_default();
        let call_cargs: Vec<ConstVal> = self
            .sema
            .expr_const_args
            .get(&call_id)
            .or_else(|| callee_id.and_then(|cid| self.sema.expr_const_args.get(&cid)))
            .cloned()
            .unwrap_or_default();
        let mut callee_vars: HashMap<Symbol, String> = HashMap::new();
        let mut all_args_ok = true;
        for (p, a) in sig.params.iter().zip(args.iter()) {
            let inst_p_ty = p.ty.subst(&call_targs, &call_cargs);
            let translated = if inst_p_ty == Ty::Prop {
                self.translate_prop(a, None)
            } else {
                self.translate_term(a, None, false)
            };
            let pname = self.interner.resolve(p.name);
            self.check_type_invariants(
                &inst_p_ty,
                translated.as_deref(),
                format!(
                    "type invariant for argument `{pname}` of `{}`",
                    self.fn_name
                ),
                span,
            );
            if let Some(t) = translated {
                let mut arg_bounds = Vec::new();
                self.collect_type_bounds(&inst_p_ty, &t, &mut arg_bounds);
                if !arg_bounds.is_empty() {
                    self.push_vc(
                        VcKind::CallPrecondition,
                        format!("domain bound for argument `{pname}` of `{}`", self.fn_name),
                        span,
                        conjoin_props(&arg_bounds),
                    );
                }
                callee_vars.insert(p.name, t);
            } else {
                all_args_ok = false;
            }
        }

        self.push_vc(
            VcKind::CallDecreasesNonNeg,
            format!("termination measure of `{}` is non-negative", self.fn_name),
            span,
            format!("(0 <= ({dec_str}))"),
        );

        let callee_dec = if all_args_ok {
            let callee_env = TranslateEnv {
                var_expr: &callee_vars,
                old_expr: &callee_vars,
                result_term: None,
                type_subst: &call_targs,
                const_subst: &call_cargs,
                active_type_params: &sig.type_params,
                active_const_params: &sig.const_params,
            };
            self.translate_term_in(dec_expr, &callee_env, false)
        } else {
            None
        };

        if let Some(d1) = callee_dec {
            self.push_vc(
                VcKind::CallDecreasesStrict,
                format!(
                    "termination measure of `{}` strictly decreases",
                    self.fn_name
                ),
                span,
                format!("(({d1}) < ({dec_str}))"),
            );
        } else {
            self.push_unsupported(
                VcKind::CallDecreasesStrict,
                format!(
                    "termination measure of `{}` strictly decreases",
                    self.fn_name
                ),
                span,
                format!(
                    "cannot translate recursive call `decreases` measure in `{}`",
                    self.fn_name
                ),
            );
        }
    }

    fn walk_spec_expr_term_vcs(
        &mut self,
        expr: &Expr,
        fid: FnId,
        sig: &sema::FnSig,
        dec_expr: &Expr,
        dec_str: &str,
    ) {
        match expr {
            Expr::Call {
                callee, args, span, ..
            } => {
                for a in args {
                    self.walk_spec_expr_term_vcs(a, fid, sig, dec_expr, dec_str);
                }
                if self.sema.expr_defs.get(&callee.id()) == Some(&DefId::Fn(fid)) {
                    let arg_refs: Vec<&Expr> = args.iter().collect();
                    self.check_rec_spec_call_vcs(
                        expr.id(),
                        Some(callee.id()),
                        &arg_refs,
                        *span,
                        sig,
                        dec_expr,
                        dec_str,
                    );
                }
            }
            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                self.walk_spec_expr_term_vcs(cond, fid, sig, dec_expr, dec_str);
                let cond_prop = self.translate_prop(cond, None);
                let base_hyps_len = self.hyps.len();

                if let Some(cp) = &cond_prop {
                    self.hyps.push(cp.clone());
                }
                self.walk_spec_block_term_vcs(then_block, fid, sig, dec_expr, dec_str);
                self.hyps.truncate(base_hyps_len);

                if let Some(cp) = &cond_prop {
                    self.hyps.push(format!("(¬({cp}))"));
                }
                match else_branch {
                    Some(ElseBranch::Block(b)) => {
                        self.walk_spec_block_term_vcs(b, fid, sig, dec_expr, dec_str);
                    }
                    Some(ElseBranch::If(e)) => {
                        self.walk_spec_expr_term_vcs(e, fid, sig, dec_expr, dec_str);
                    }
                    None => {}
                }
                self.hyps.truncate(base_hyps_len);
            }
            Expr::Binary { op, lhs, rhs, .. } => {
                self.walk_spec_expr_term_vcs(lhs, fid, sig, dec_expr, dec_str);
                match op {
                    BinOp::And | BinOp::Implies => {
                        let base_hyps_len = self.hyps.len();
                        if let Some(lp) = self.translate_prop(lhs, None) {
                            self.hyps.push(lp);
                        }
                        self.walk_spec_expr_term_vcs(rhs, fid, sig, dec_expr, dec_str);
                        self.hyps.truncate(base_hyps_len);
                    }
                    BinOp::Or => {
                        let base_hyps_len = self.hyps.len();
                        if let Some(lp) = self.translate_prop(lhs, None) {
                            self.hyps.push(format!("(¬({lp}))"));
                        }
                        self.walk_spec_expr_term_vcs(rhs, fid, sig, dec_expr, dec_str);
                        self.hyps.truncate(base_hyps_len);
                    }
                    _ => {
                        self.walk_spec_expr_term_vcs(rhs, fid, sig, dec_expr, dec_str);
                    }
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.walk_spec_expr_term_vcs(scrutinee, fid, sig, dec_expr, dec_str);
                let scrut_term = self.translate_term(scrutinee, None, false);
                let raw_scrut_ty = self
                    .sema
                    .expr_types
                    .get(&scrutinee.id())
                    .cloned()
                    .unwrap_or(Ty::Error);
                let scrut_ty = unwrap_ref_ty(&raw_scrut_ty);
                let mut scrut_supported = scrut_term.is_some()
                    && self.lean_type_for(&scrut_ty).is_some_and(|lt| lt != "Prop");

                let match_binders_len = self.binders.len();
                let match_hyps_len = self.hyps.len();
                let saved_vars = self.var_expr.clone();
                let saved_old = self.old_expr.clone();
                let saved_var_types = self.var_types.clone();

                let mut prior_neg_conds: Vec<String> = Vec::new();
                for arm in arms {
                    let arm_binders_len = self.binders.len();
                    let pre_wit_hyps_len = self.hyps.len();

                    self.var_expr = saved_vars.clone();
                    self.old_expr = saved_old.clone();
                    self.var_types = saved_var_types.clone();

                    let mut prepared = None;
                    if scrut_supported && let Some(st) = scrut_term.as_deref() {
                        if let Some(p) = self.compile_exec_pattern(&arm.pat, &scrut_ty, st) {
                            prepared = Some(p);
                        } else {
                            self.binders.truncate(arm_binders_len);
                            self.hyps.truncate(pre_wit_hyps_len);
                            scrut_supported = false;
                        }
                    }

                    let has_uninhabited =
                        prepared.as_ref().is_some_and(|p| p.has_uninhabited_binder);

                    if let Some(prep) = &prepared
                        && let Some(wh) = &prep.wit_hyp
                    {
                        self.hyps.push(wh.clone());
                    }
                    let arm_base_hyps_len = if has_uninhabited {
                        pre_wit_hyps_len
                    } else {
                        self.hyps.len()
                    };

                    let eff_cond = if let Some(prep) = &prepared {
                        let mut parts = prior_neg_conds.clone();
                        if prep.raw_cond != "True" {
                            parts.push(prep.raw_cond.clone());
                        }
                        conjoin_props(&parts)
                    } else {
                        "True".to_string()
                    };

                    if prepared.is_some() && eff_cond != "True" {
                        self.hyps.push(eff_cond.clone());
                    }

                    if let Some(prep) = &prepared {
                        for (sym, lean_v, bty) in &prep.bindings {
                            self.var_types.insert(*sym, bty.clone());
                            self.var_expr.insert(*sym, lean_v.clone());
                            self.old_expr.insert(*sym, lean_v.clone());
                        }
                    } else {
                        let mut pat_syms = Vec::new();
                        collect_pattern_bound_syms(&arm.pat, &mut pat_syms);
                        for sym in pat_syms {
                            self.var_expr.remove(&sym);
                            self.old_expr.remove(&sym);
                        }
                    }

                    self.walk_spec_expr_term_vcs(&arm.body, fid, sig, dec_expr, dec_str);
                    self.hyps.truncate(arm_base_hyps_len);

                    if has_uninhabited {
                        self.binders.truncate(arm_binders_len);
                        self.hyps.truncate(pre_wit_hyps_len);
                    } else if let Some(prep) = &prepared {
                        if prep.raw_cond == "True" {
                            prior_neg_conds.push("False".into());
                        } else {
                            prior_neg_conds.push(format!("(¬({}))", prep.raw_cond));
                        }
                    }
                }

                self.binders.truncate(match_binders_len);
                self.hyps.truncate(match_hyps_len);
                self.var_expr = saved_vars;
                self.old_expr = saved_old;
                self.var_types = saved_var_types;
            }
            Expr::Quantifier { binders, body, .. } => {
                let saved_binders_len = self.binders.len();
                let saved_hyps_len = self.hyps.len();
                let saved_vars = self.var_expr.clone();
                let saved_old = self.old_expr.clone();
                let saved_var_types = self.var_types.clone();

                for b in binders {
                    let resolved =
                        self.sema
                            .quant_binder_types
                            .get(&b.span)
                            .cloned()
                            .or_else(|| {
                                self.resolve_quant_ty_in(
                                    &b.ty,
                                    &self.current_type_params,
                                    &self.current_const_params,
                                    &[],
                                    &[],
                                )
                            });
                    if let Some(ty) = resolved
                        && let Some(lean_ty) = self.lean_type_for(&ty)
                        && lean_ty != "Prop"
                    {
                        let qname = self.fresh_name(self.interner.resolve(b.name));
                        self.binders.push((qname.clone(), lean_ty));
                        self.push_type_bounds(&ty, &qname);
                        self.var_expr.insert(b.name, qname.clone());
                        self.old_expr.insert(b.name, qname);
                        self.var_types.insert(b.name, ty);
                    } else {
                        self.var_expr.remove(&b.name);
                        self.old_expr.remove(&b.name);
                    }
                }
                self.walk_spec_expr_term_vcs(body, fid, sig, dec_expr, dec_str);

                self.binders.truncate(saved_binders_len);
                self.hyps.truncate(saved_hyps_len);
                self.var_expr = saved_vars;
                self.old_expr = saved_old;
                self.var_types = saved_var_types;
            }
            Expr::Block { block, .. } => {
                self.walk_spec_block_term_vcs(block, fid, sig, dec_expr, dec_str);
            }
            Expr::Unary { operand, .. }
            | Expr::View { expr: operand, .. }
            | Expr::Old { expr: operand, .. }
            | Expr::Cast { expr: operand, .. }
            | Expr::FieldAccess {
                target: operand, ..
            }
            | Expr::TupleIndex {
                target: operand, ..
            } => {
                self.walk_spec_expr_term_vcs(operand, fid, sig, dec_expr, dec_str);
            }
            Expr::Index { target, index, .. } => {
                self.walk_spec_expr_term_vcs(target, fid, sig, dec_expr, dec_str);
                self.walk_spec_expr_term_vcs(index, fid, sig, dec_expr, dec_str);
            }
            Expr::MethodCall {
                id,
                receiver,
                args,
                span,
                ..
            } => {
                self.walk_spec_expr_term_vcs(receiver, fid, sig, dec_expr, dec_str);
                for a in args {
                    self.walk_spec_expr_term_vcs(a, fid, sig, dec_expr, dec_str);
                }
                if self.sema.expr_defs.get(id) == Some(&DefId::Fn(fid)) {
                    let mut arg_refs = Vec::with_capacity(1 + args.len());
                    arg_refs.push(receiver.as_ref());
                    arg_refs.extend(args.iter());
                    self.check_rec_spec_call_vcs(
                        *id, None, &arg_refs, *span, sig, dec_expr, dec_str,
                    );
                }
            }
            Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
                for e in elems {
                    self.walk_spec_expr_term_vcs(e, fid, sig, dec_expr, dec_str);
                }
            }
            Expr::ArrayRepeat { value, count, .. } => {
                self.walk_spec_expr_term_vcs(value, fid, sig, dec_expr, dec_str);
                self.walk_spec_expr_term_vcs(count, fid, sig, dec_expr, dec_str);
            }
            Expr::StructLit { fields, .. } => {
                for fld in fields {
                    self.walk_spec_expr_term_vcs(&fld.value, fid, sig, dec_expr, dec_str);
                }
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.walk_spec_expr_term_vcs(s, fid, sig, dec_expr, dec_str);
                }
                if let Some(e) = end {
                    self.walk_spec_expr_term_vcs(e, fid, sig, dec_expr, dec_str);
                }
            }
            _ => {}
        }
    }

    fn emit_spec_fn(&mut self, fn_idx: usize) {
        let f = self.fn_decls[fn_idx];
        let sig = self.sema.symbols.fns[fn_idx].clone();
        let spec_name = self.spec_fn_lean_names[fn_idx].clone();

        self.current_type_params = sig.type_params.clone();
        self.current_const_params = sig.const_params.clone();

        let Some(ret_lean_ty) = self.lean_type_for(&sig.ret) else {
            self.current_type_params.clear();
            self.current_const_params.clear();
            return;
        };

        let has_trait_bounds = sig.type_params.iter().any(|tp| !tp.bounds.is_empty());
        let mut param_vars: HashMap<Symbol, String> = HashMap::new();
        let mut param_decls: Vec<(String, String)> = Vec::with_capacity(sig.params.len());
        let mut param_sig_str =
            self.format_generic_header(&sig.type_params, &sig.const_params, true);
        let mut param_arg_names: Vec<String> = if has_trait_bounds {
            self.format_generic_arg_names(&sig.type_params, &sig.const_params)
        } else {
            let mut v = Vec::with_capacity(
                sig.type_params.len() + sig.const_params.len() + sig.params.len(),
            );
            for i in 0..sig.type_params.len() {
                v.push(format!("T_{i}"));
            }
            for j in 0..sig.const_params.len() {
                v.push(format!("c_{j}"));
            }
            v
        };
        for p in &sig.params {
            let Some(pty) = self.lean_type_for(&p.ty) else {
                self.current_type_params.clear();
                self.current_const_params.clear();
                return;
            };
            let lean_var = sanitize_lean_ident(self.interner.resolve(p.name));
            param_vars.insert(p.name, lean_var.clone());
            param_decls.push((lean_var.clone(), pty));
            param_arg_names.push(lean_var);
        }

        for (n, t) in &param_decls {
            let _ = write!(param_sig_str, " ({n} : {t})");
        }

        // Special case: `spec fn` returning `Prop` whose body is a top-level `forall`.
        if sig.ret == Ty::Prop
            && f.body.stmts.is_empty()
            && let Some(tail) = f.body.tail.as_deref()
            && matches!(
                tail,
                Expr::Quantifier {
                    kind: QuantifierKind::Forall,
                    ..
                }
            )
            && let Some(decl) = self.try_emit_quantified_spec_prop(
                &spec_name,
                has_trait_bounds,
                &param_sig_str,
                &param_arg_names,
                &param_vars,
                &sig.type_params,
                &sig.const_params,
                tail,
            )
        {
            self.push_emitted_decl(decl);
            self.translated_spec_fns.insert(FnId(fn_idx as u32));
            self.current_type_params.clear();
            self.current_const_params.clear();
            return;
        }

        // Standard `spec fn`: emit `@[simp, grind =] noncomputable def spec_<name> ... := <body>`.
        let env = TranslateEnv {
            var_expr: &param_vars,
            old_expr: &param_vars,
            result_term: None,
            type_subst: &[],
            const_subst: &[],
            active_type_params: &sig.type_params,
            active_const_params: &sig.const_params,
        };
        let body_str = if sig.ret == Ty::Prop {
            self.translate_spec_block_prop(&f.body, &env)
        } else {
            self.translate_spec_block_term(&f.body, &env, false)
        };
        let Some(body_str) = body_str else {
            self.current_type_params.clear();
            self.current_const_params.clear();
            return;
        };

        let code = format!(
            "@[simp, grind =] noncomputable def {spec_name}{param_sig_str} : {ret_lean_ty} :=\n  {body_str}"
        );
        self.push_emitted_decl(LeanDecl {
            code,
            unfold_in_goal: None,
            is_recursive_spec: false,
            error_anchor: None,
        });
        self.translated_spec_fns.insert(FnId(fn_idx as u32));
        self.current_type_params.clear();
        self.current_const_params.clear();
    }

    #[allow(clippy::too_many_arguments)]
    fn try_emit_quantified_spec_prop(
        &self,
        spec_name: &str,
        has_trait_bounds: bool,
        param_sig_str: &str,
        param_arg_names: &[String],
        param_vars: &HashMap<Symbol, String>,
        type_params: &[TypeParamDef],
        const_params: &[ConstParamDef],
        tail: &Expr,
    ) -> Option<LeanDecl> {
        let mut ext_vars = param_vars.clone();
        let mut ext_old = param_vars.clone();
        let mut q_binders: Vec<(Symbol, String, String, Option<String>)> = Vec::new();
        let mut outer_q_syms: HashSet<Symbol> = HashSet::new();

        // Peel all consecutive top-level `forall` quantifiers.
        let mut cur = tail;
        while let Expr::Quantifier {
            kind: QuantifierKind::Forall,
            binders,
            body,
            ..
        } = cur
        {
            for b in binders {
                let qname = format!("q_{}_{}", self.interner.resolve(b.name), b.span.start);
                let (lean_ty, guard) = self.quant_binder_lean_ty_and_guard_in(
                    b,
                    &qname,
                    type_params,
                    const_params,
                    &[],
                    &[],
                )?;
                ext_vars.insert(b.name, qname.clone());
                ext_old.insert(b.name, qname.clone());
                outer_q_syms.insert(b.name);
                q_binders.push((b.name, qname, lean_ty, guard));
            }
            cur = body.as_ref();
        }

        if q_binders.is_empty() {
            return None;
        }

        let ext_env = TranslateEnv {
            var_expr: &ext_vars,
            old_expr: &ext_old,
            result_term: None,
            type_subst: &[],
            const_subst: &[],
            active_type_params: type_params,
            active_const_params: const_params,
        };
        let inner_prop = self.translate_prop_in(cur, &ext_env)?;

        // Wrap any binder type guards inside all `∀` binders so `h q1 q2 ...` has exact type `guarded_inner`.
        let mut guarded_inner = inner_prop;
        for (_, _, _, guard) in q_binders.iter().rev() {
            if let Some(g) = guard {
                guarded_inner = format!("(({g}) → ({guarded_inner}))");
            }
        }
        let mut full_body = guarded_inner.clone();
        for (_, qname, lean_ty, _) in q_binders.iter().rev() {
            full_body = format!("(∀ ({qname} : {lean_ty}), {full_body})");
        }

        // Extract covering first-order non-arithmetic trigger terms (`Seq.get` first, then `spec_*`).
        let mut seq_get_candidates: Vec<(String, HashSet<Symbol>)> = Vec::new();
        let mut spec_call_candidates: Vec<(String, HashSet<Symbol>)> = Vec::new();
        let mut inner_bound: HashSet<Symbol> = HashSet::new();
        self.collect_trigger_candidates(
            cur,
            &ext_env,
            &outer_q_syms,
            &mut inner_bound,
            &mut seq_get_candidates,
            &mut spec_call_candidates,
        );

        let mut covered: HashSet<Symbol> = HashSet::new();
        let mut chosen_triggers: Vec<String> = Vec::new();
        for (term, syms) in seq_get_candidates.into_iter().chain(spec_call_candidates) {
            if syms.iter().any(|s| !covered.contains(s)) {
                covered.extend(syms);
                if !chosen_triggers.contains(&term) {
                    chosen_triggers.push(term);
                }
            }
            if covered.len() == outer_q_syms.len() {
                break;
            }
        }

        if covered.len() != outer_q_syms.len() {
            // No covering first-order triggers found: fall back to `@[simp, grind =]` def.
            let code = format!(
                "@[simp, grind =] noncomputable def {spec_name}{param_sig_str} : Prop :=\n  {full_body}"
            );
            return Some(LeanDecl {
                code,
                unfold_in_goal: None,
                is_recursive_spec: false,
                error_anchor: None,
            });
        }

        let spec_head = if has_trait_bounds {
            format!("(@{spec_name} {})", param_arg_names.join(" "))
        } else if param_arg_names.is_empty() {
            spec_name.to_string()
        } else {
            format!("{spec_name} {}", param_arg_names.join(" "))
        };
        let q_sig_str: String = q_binders
            .iter()
            .map(|(_, qn, qty, _)| format!(" ({qn} : {qty})"))
            .collect();
        let q_apply_str: String = q_binders
            .iter()
            .map(|(_, qn, _, _)| qn.as_str())
            .collect::<Vec<_>>()
            .join(" ");

        let mut patterns = Vec::with_capacity(1 + chosen_triggers.len());
        patterns.push(spec_head.clone());
        patterns.extend(chosen_triggers);

        let code = format!(
            "noncomputable def {spec_name}{param_sig_str} : Prop :=\n  {full_body}\n\n\
             theorem {spec_name}_elim{param_sig_str}{q_sig_str} (h : {spec_head}) :\n  {guarded_inner} :=\n  h {q_apply_str}\n\n\
             grind_pattern {spec_name}_elim => {}",
            patterns.join(", ")
        );

        Some(LeanDecl {
            code,
            unfold_in_goal: Some(spec_name.to_string()),
            is_recursive_spec: false,
            error_anchor: None,
        })
    }

    fn collect_trigger_candidates(
        &self,
        expr: &Expr,
        env: &TranslateEnv<'_>,
        outer_q: &HashSet<Symbol>,
        inner_bound: &mut HashSet<Symbol>,
        seq_gets: &mut Vec<(String, HashSet<Symbol>)>,
        spec_calls: &mut Vec<(String, HashSet<Symbol>)>,
    ) {
        match expr {
            Expr::Index { target, index, .. } if !matches!(index.as_ref(), Expr::Range { .. }) => {
                let mut syms = HashSet::new();
                if self.trigger_arg_is_clean(target, outer_q, inner_bound, &mut syms)
                    && self.trigger_arg_is_clean(index, outer_q, inner_bound, &mut syms)
                    && !syms.is_empty()
                    && let Some(term) = self.translate_term_in(expr, env, false)
                {
                    seq_gets.push((term, syms));
                }
                self.collect_trigger_candidates(
                    target,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                self.collect_trigger_candidates(
                    index,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
            }
            Expr::Call { callee, args, .. } => {
                match self.sema.expr_defs.get(&callee.id()) {
                    Some(&DefId::Fn(fid)) if self.translated_spec_fns.contains(&fid) => {
                        let mut syms = HashSet::new();
                        let all_clean = args
                            .iter()
                            .all(|a| self.trigger_arg_is_clean(a, outer_q, inner_bound, &mut syms));
                        if all_clean && !syms.is_empty() {
                            let callee_sig = &self.sema.symbols.fns[fid.0 as usize];
                            let term = if callee_sig.ret == Ty::Prop {
                                self.translate_prop_in(expr, env)
                            } else {
                                self.translate_term_in(expr, env, false)
                            };
                            if let Some(t) = term {
                                spec_calls.push((t, syms));
                            }
                        }
                    }
                    Some(&DefId::TraitMethod(tid, midx)) if self.emitted_traits.contains(&tid) => {
                        let tm_sig =
                            &self.sema.symbols.traits[tid.0 as usize].methods[midx as usize];
                        if tm_sig.kind == FnKind::Spec {
                            let mut syms = HashSet::new();
                            let all_clean = args.iter().all(|a| {
                                self.trigger_arg_is_clean(a, outer_q, inner_bound, &mut syms)
                            });
                            if all_clean && !syms.is_empty() {
                                let term = if tm_sig.ret == Ty::Prop {
                                    self.translate_prop_in(expr, env)
                                } else {
                                    self.translate_term_in(expr, env, false)
                                };
                                if let Some(t) = term {
                                    spec_calls.push((t, syms));
                                }
                            }
                        }
                    }
                    _ => {}
                }
                for a in args {
                    self.collect_trigger_candidates(
                        a,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    );
                }
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.collect_trigger_candidates(
                    lhs,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                self.collect_trigger_candidates(
                    rhs,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
            }
            Expr::Unary { operand, .. }
            | Expr::View { expr: operand, .. }
            | Expr::Old { expr: operand, .. }
            | Expr::Cast { expr: operand, .. }
            | Expr::FieldAccess {
                target: operand, ..
            }
            | Expr::TupleIndex {
                target: operand, ..
            } => {
                self.collect_trigger_candidates(
                    operand,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
            }
            Expr::StructLit { fields, .. } => {
                for f in fields {
                    self.collect_trigger_candidates(
                        &f.value,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    );
                }
            }
            Expr::MethodCall {
                id, receiver, args, ..
            } => {
                match self.sema.expr_defs.get(id) {
                    Some(&DefId::Fn(fid)) if self.translated_spec_fns.contains(&fid) => {
                        let mut syms = HashSet::new();
                        let all_clean =
                            self.trigger_arg_is_clean(receiver, outer_q, inner_bound, &mut syms)
                                && args.iter().all(|a| {
                                    self.trigger_arg_is_clean(a, outer_q, inner_bound, &mut syms)
                                });
                        if all_clean && !syms.is_empty() {
                            let callee_sig = &self.sema.symbols.fns[fid.0 as usize];
                            let term = if callee_sig.ret == Ty::Prop {
                                self.translate_prop_in(expr, env)
                            } else {
                                self.translate_term_in(expr, env, false)
                            };
                            if let Some(t) = term {
                                spec_calls.push((t, syms));
                            }
                        }
                    }
                    Some(&DefId::TraitMethod(tid, midx)) if self.emitted_traits.contains(&tid) => {
                        let tm_sig =
                            &self.sema.symbols.traits[tid.0 as usize].methods[midx as usize];
                        if tm_sig.kind == FnKind::Spec {
                            let mut syms = HashSet::new();
                            let all_clean = self.trigger_arg_is_clean(
                                receiver,
                                outer_q,
                                inner_bound,
                                &mut syms,
                            ) && args.iter().all(|a| {
                                self.trigger_arg_is_clean(a, outer_q, inner_bound, &mut syms)
                            });
                            if all_clean && !syms.is_empty() {
                                let term = if tm_sig.ret == Ty::Prop {
                                    self.translate_prop_in(expr, env)
                                } else {
                                    self.translate_term_in(expr, env, false)
                                };
                                if let Some(t) = term {
                                    spec_calls.push((t, syms));
                                }
                            }
                        }
                    }
                    _ => {}
                }
                self.collect_trigger_candidates(
                    receiver,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                for a in args {
                    self.collect_trigger_candidates(
                        a,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    );
                }
            }
            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                self.collect_trigger_candidates(
                    cond,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                self.collect_trigger_candidates_in_block(
                    then_block,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                match else_branch {
                    Some(ElseBranch::Block(b)) => self.collect_trigger_candidates_in_block(
                        b,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    ),
                    Some(ElseBranch::If(e)) => self.collect_trigger_candidates(
                        e,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    ),
                    None => {}
                }
            }
            Expr::Block { block, .. } => {
                self.collect_trigger_candidates_in_block(
                    block,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
            }
            Expr::Quantifier { binders, body, .. } => {
                let mut added = Vec::new();
                for b in binders {
                    if inner_bound.insert(b.name) {
                        added.push(b.name);
                    }
                }
                self.collect_trigger_candidates(
                    body,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                for s in added {
                    inner_bound.remove(&s);
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.collect_trigger_candidates(
                    scrutinee,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                for arm in arms {
                    let mut pat_syms = Vec::new();
                    collect_pattern_bound_syms(&arm.pat, &mut pat_syms);
                    let mut added = Vec::new();
                    for sym in pat_syms {
                        if inner_bound.insert(sym) {
                            added.push(sym);
                        }
                    }
                    self.collect_trigger_candidates(
                        &arm.body,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    );
                    for s in added {
                        inner_bound.remove(&s);
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_trigger_candidates_in_block(
        &self,
        block: &Block,
        env: &TranslateEnv<'_>,
        outer_q: &HashSet<Symbol>,
        inner_bound: &mut HashSet<Symbol>,
        seq_gets: &mut Vec<(String, HashSet<Symbol>)>,
        spec_calls: &mut Vec<(String, HashSet<Symbol>)>,
    ) {
        let mut added = Vec::new();
        for stmt in &block.stmts {
            if let Stmt::Let { name, value, .. } = stmt {
                self.collect_trigger_candidates(
                    value,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                if let Some(sym) = name
                    && inner_bound.insert(*sym)
                {
                    added.push(*sym);
                }
            }
        }
        if let Some(tail) = &block.tail {
            self.collect_trigger_candidates(tail, env, outer_q, inner_bound, seq_gets, spec_calls);
        }
        for s in added {
            inner_bound.remove(&s);
        }
    }

    /// Returns `true` iff `expr` is a first-order, non-arithmetic term referencing
    /// no inner-bound variables, recording any referenced outer `forall` variables.
    pub(super) fn trigger_arg_is_clean(
        &self,
        expr: &Expr,
        outer_q: &HashSet<Symbol>,
        inner_bound: &HashSet<Symbol>,
        covered: &mut HashSet<Symbol>,
    ) -> bool {
        match expr {
            Expr::Path { id, segments, .. } => {
                if let Some((eid, _)) = self.resolve_variant_expr(expr) {
                    return self.emitted_enums.contains(&eid);
                }
                if matches!(
                    self.sema.expr_defs.get(id),
                    Some(&DefId::Const(_) | &DefId::ConstParam(_))
                ) {
                    return true;
                }
                if segments.len() == 1 {
                    let sym = segments[0];
                    if inner_bound.contains(&sym) {
                        return false;
                    }
                    if outer_q.contains(&sym) {
                        covered.insert(sym);
                    }
                    true
                } else {
                    false
                }
            }
            Expr::IntLit { .. } | Expr::BoolLit { .. } | Expr::ByteLit { .. } => true,
            Expr::View { expr: inner, .. }
            | Expr::Old { expr: inner, .. }
            | Expr::Unary {
                op: UnaryOp::Deref | UnaryOp::Ref | UnaryOp::RefMut,
                operand: inner,
                ..
            }
            | Expr::FieldAccess { target: inner, .. }
            | Expr::TupleIndex { target: inner, .. } => {
                self.trigger_arg_is_clean(inner, outer_q, inner_bound, covered)
            }
            Expr::StructLit { id, fields, .. } => {
                matches!(
                    self.sema.expr_defs.get(id),
                    Some(&DefId::Struct(sid)) if self.emitted_structs.contains(&sid)
                ) && fields
                    .iter()
                    .all(|f| self.trigger_arg_is_clean(&f.value, outer_q, inner_bound, covered))
            }
            Expr::Index { target, index, .. } if !matches!(index.as_ref(), Expr::Range { .. }) => {
                self.trigger_arg_is_clean(target, outer_q, inner_bound, covered)
                    && self.trigger_arg_is_clean(index, outer_q, inner_bound, covered)
            }
            Expr::Call { callee, args, .. } => {
                if let Some(&DefId::Fn(fid)) = self.sema.expr_defs.get(&callee.id())
                    && self.translated_spec_fns.contains(&fid)
                {
                    args.iter()
                        .all(|a| self.trigger_arg_is_clean(a, outer_q, inner_bound, covered))
                } else if let Some(&DefId::TraitMethod(tid, midx)) =
                    self.sema.expr_defs.get(&callee.id())
                    && self.emitted_traits.contains(&tid)
                    && self.sema.symbols.traits[tid.0 as usize].methods[midx as usize].kind
                        == FnKind::Spec
                {
                    args.iter()
                        .all(|a| self.trigger_arg_is_clean(a, outer_q, inner_bound, covered))
                } else if let Some((eid, _)) = self.resolve_variant_call(expr, callee)
                    && self.emitted_enums.contains(&eid)
                {
                    args.iter()
                        .all(|a| self.trigger_arg_is_clean(a, outer_q, inner_bound, covered))
                } else {
                    false
                }
            }
            Expr::MethodCall {
                id, receiver, args, ..
            } => {
                if let Some(&DefId::Fn(fid)) = self.sema.expr_defs.get(id)
                    && self.translated_spec_fns.contains(&fid)
                {
                    self.trigger_arg_is_clean(receiver, outer_q, inner_bound, covered)
                        && args
                            .iter()
                            .all(|a| self.trigger_arg_is_clean(a, outer_q, inner_bound, covered))
                } else if let Some(&DefId::TraitMethod(tid, midx)) = self.sema.expr_defs.get(id)
                    && self.emitted_traits.contains(&tid)
                    && self.sema.symbols.traits[tid.0 as usize].methods[midx as usize].kind
                        == FnKind::Spec
                {
                    self.trigger_arg_is_clean(receiver, outer_q, inner_bound, covered)
                        && args
                            .iter()
                            .all(|a| self.trigger_arg_is_clean(a, outer_q, inner_bound, covered))
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    // ========================================================================
    // Pass 2: `axiom` Emission
    // ========================================================================

    pub(super) fn emit_axiom(&mut self, ax_idx: usize) {
        let decl = self.axiom_decls[ax_idx];
        let sig = self.sema.symbols.axioms[ax_idx].clone();
        let raw_name = self.interner.resolve(decl.name).to_string();
        let ax_lean_name = self.axiom_lean_names[ax_idx].clone();

        self.fn_name = raw_name.clone();
        self.current_type_params = sig.type_params.clone();
        self.current_const_params = sig.const_params.clone();
        self.binders.clear();
        self.hyps.clear();

        let mut param_vars: HashMap<Symbol, String> = HashMap::new();
        let mut param_decls: Vec<(String, String)> = Vec::with_capacity(sig.params.len());
        let mut bound_hyps: Vec<String> = Vec::new();
        let (min_usize, max_usize) =
            int_range_strings(Signedness::Unsigned, IntWidth::Ptr, self.ptr_width);
        for j in 0..sig.const_params.len() {
            bound_hyps.push(format!("({min_usize} <= (c_{j}) ∧ (c_{j}) <= {max_usize})"));
        }

        for p in &sig.params {
            let Some(pty) = self.lean_type_for(&p.ty) else {
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("axiom `{raw_name}`"),
                    decl.span,
                    format!(
                        "parameter `{}` of axiom `{raw_name}` has unsupported type in Lean 4 VCGen",
                        self.interner.resolve(p.name)
                    ),
                );
                self.current_type_params.clear();
                self.current_const_params.clear();
                return;
            };
            let lean_var = sanitize_lean_ident(self.interner.resolve(p.name));
            self.collect_type_bounds(&p.ty, &lean_var, &mut bound_hyps);
            if let Err(reason) =
                self.collect_type_invariants(&p.ty, &lean_var, &[], &mut bound_hyps)
            {
                self.push_unsupported(
                    VcKind::TypeInvariant,
                    format!("axiom `{raw_name}`"),
                    decl.span,
                    reason,
                );
                self.current_type_params.clear();
                self.current_const_params.clear();
                return;
            }
            param_vars.insert(p.name, lean_var.clone());
            param_decls.push((lean_var, pty));
        }

        let env = TranslateEnv {
            var_expr: &param_vars,
            old_expr: &param_vars,
            result_term: None,
            type_subst: &[],
            const_subst: &[],
            active_type_params: &sig.type_params,
            active_const_params: &sig.const_params,
        };

        let mut req_props = Vec::new();
        let mut ens_props = Vec::new();
        for clause in &decl.contracts {
            match clause {
                ContractClause::Requires { expr, span } => {
                    if let Some(p) = self.translate_prop_in(expr, &env) {
                        req_props.push(p);
                    } else {
                        self.push_unsupported(
                            VcKind::Postcondition,
                            format!("precondition of axiom `{raw_name}`"),
                            *span,
                            "axiom `requires` clause uses constructs outside the supported Lean 4 translation fragment",
                        );
                        self.current_type_params.clear();
                        self.current_const_params.clear();
                        return;
                    }
                }
                ContractClause::Ensures { expr, span } => {
                    if let Some(p) = self.translate_prop_in(expr, &env) {
                        ens_props.push(p);
                    } else {
                        self.push_unsupported(
                            VcKind::Postcondition,
                            format!("postcondition of axiom `{raw_name}`"),
                            *span,
                            "axiom `ensures` clause uses constructs outside the supported Lean 4 translation fragment",
                        );
                        self.current_type_params.clear();
                        self.current_const_params.clear();
                        return;
                    }
                }
                _ => {}
            }
        }

        let goal = if ens_props.is_empty() {
            "True".to_string()
        } else {
            let mut acc = ens_props.last().unwrap().clone();
            for p in ens_props[..ens_props.len() - 1].iter().rev() {
                acc = format!("(({p}) ∧ ({acc}))");
            }
            acc
        };

        let mut code = format!(
            "axiom {ax_lean_name}{}",
            self.format_generic_header(&sig.type_params, &sig.const_params, false)
        );
        for (n, t) in &param_decls {
            let _ = write!(code, " ({n} : {t})");
        }
        for (i, b) in bound_hyps.iter().enumerate() {
            let _ = write!(code, " (hb_{i} : {b})");
        }
        for (i, r) in req_props.iter().enumerate() {
            let _ = write!(code, " (hr_{i} : {r})");
        }
        let _ = write!(code, " : {goal}");

        self.push_emitted_decl(LeanDecl {
            code,
            unfold_in_goal: None,
            is_recursive_spec: false,
            error_anchor: None,
        });
        self.translated_axioms.insert(AxiomId(ax_idx as u32));
        self.current_type_params.clear();
        self.current_const_params.clear();
    }
}

fn collect_spec_calls_in_block(
    block: &Block,
    active_tps: &[TypeParamDef],
    sema: &SemaResult,
    out: &mut Vec<usize>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => collect_spec_calls_in_expr(value, active_tps, sema, out),
            Stmt::Expr { expr, .. } => collect_spec_calls_in_expr(expr, active_tps, sema, out),
            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } => {
                collect_spec_calls_in_expr(expr, active_tps, sema, out)
            }
            Stmt::Return { value: Some(v), .. } => {
                collect_spec_calls_in_expr(v, active_tps, sema, out);
            }
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_spec_calls_in_expr(tail, active_tps, sema, out);
    }
}

fn collect_spec_calls_in_expr(
    expr: &Expr,
    active_tps: &[TypeParamDef],
    sema: &SemaResult,
    out: &mut Vec<usize>,
) {
    match expr {
        Expr::Call { callee, args, .. } => {
            match sema.expr_defs.get(&callee.id()) {
                Some(&DefId::Fn(fid)) => {
                    if sema.symbols.fns[fid.0 as usize].kind == FnKind::Spec
                        && !out.contains(&(fid.0 as usize))
                    {
                        out.push(fid.0 as usize);
                    }
                }
                Some(&DefId::TraitMethod(tid, midx)) => {
                    if let Some(self_ty) = sema
                        .expr_type_args
                        .get(&expr.id())
                        .or_else(|| sema.expr_type_args.get(&callee.id()))
                        .and_then(|v| v.first())
                        && let Some(ResolvedTraitImpl::Concrete { impl_id, .. }) = sema
                            .symbols
                            .resolve_trait_impl_in_bounds(self_ty, tid, active_tps)
                        && let Some(fid) = sema.symbols.trait_impls[impl_id.0 as usize]
                            .methods
                            .get(midx as usize)
                            .copied()
                            .flatten()
                        && sema.symbols.fns[fid.0 as usize].kind == FnKind::Spec
                        && !out.contains(&(fid.0 as usize))
                    {
                        out.push(fid.0 as usize);
                    }
                }
                _ => {}
            }
            collect_spec_calls_in_expr(callee, active_tps, sema, out);
            for a in args {
                collect_spec_calls_in_expr(a, active_tps, sema, out);
            }
        }
        Expr::MethodCall {
            id, receiver, args, ..
        } => {
            match sema.expr_defs.get(id) {
                Some(&DefId::Fn(fid)) => {
                    if sema.symbols.fns[fid.0 as usize].kind == FnKind::Spec
                        && !out.contains(&(fid.0 as usize))
                    {
                        out.push(fid.0 as usize);
                    }
                }
                Some(&DefId::TraitMethod(tid, midx)) => {
                    if let Some(self_ty) = sema.expr_type_args.get(id).and_then(|v| v.first())
                        && let Some(ResolvedTraitImpl::Concrete { impl_id, .. }) = sema
                            .symbols
                            .resolve_trait_impl_in_bounds(self_ty, tid, active_tps)
                        && let Some(fid) = sema.symbols.trait_impls[impl_id.0 as usize]
                            .methods
                            .get(midx as usize)
                            .copied()
                            .flatten()
                        && sema.symbols.fns[fid.0 as usize].kind == FnKind::Spec
                        && !out.contains(&(fid.0 as usize))
                    {
                        out.push(fid.0 as usize);
                    }
                }
                _ => {}
            }
            collect_spec_calls_in_expr(receiver, active_tps, sema, out);
            for a in args {
                collect_spec_calls_in_expr(a, active_tps, sema, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_spec_calls_in_expr(lhs, active_tps, sema, out);
            collect_spec_calls_in_expr(rhs, active_tps, sema, out);
        }
        Expr::Unary { operand, .. }
        | Expr::View { expr: operand, .. }
        | Expr::Old { expr: operand, .. }
        | Expr::Cast { expr: operand, .. }
        | Expr::FieldAccess {
            target: operand, ..
        }
        | Expr::TupleIndex {
            target: operand, ..
        } => collect_spec_calls_in_expr(operand, active_tps, sema, out),
        Expr::Index { target, index, .. } => {
            collect_spec_calls_in_expr(target, active_tps, sema, out);
            collect_spec_calls_in_expr(index, active_tps, sema, out);
        }
        Expr::Quantifier { body, .. } => collect_spec_calls_in_expr(body, active_tps, sema, out),
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_spec_calls_in_expr(cond, active_tps, sema, out);
            collect_spec_calls_in_block(then_block, active_tps, sema, out);
            match else_branch {
                Some(ElseBranch::Block(b)) => {
                    collect_spec_calls_in_block(b, active_tps, sema, out);
                }
                Some(ElseBranch::If(e)) => {
                    collect_spec_calls_in_expr(e, active_tps, sema, out);
                }
                None => {}
            }
        }
        Expr::Block { block, .. }
        | Expr::ProofBlock { block, .. }
        | Expr::UnsafeBlock { block, .. } => {
            collect_spec_calls_in_block(block, active_tps, sema, out);
        }
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            for e in elems {
                collect_spec_calls_in_expr(e, active_tps, sema, out);
            }
        }
        Expr::ArrayRepeat { value, count, .. } => {
            collect_spec_calls_in_expr(value, active_tps, sema, out);
            collect_spec_calls_in_expr(count, active_tps, sema, out);
        }
        Expr::StructLit { fields, .. } => {
            for f in fields {
                collect_spec_calls_in_expr(&f.value, active_tps, sema, out);
            }
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_spec_calls_in_expr(s, active_tps, sema, out);
            }
            if let Some(e) = end {
                collect_spec_calls_in_expr(e, active_tps, sema, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_spec_calls_in_expr(scrutinee, active_tps, sema, out);
            for arm in arms {
                collect_spec_calls_in_expr(&arm.body, active_tps, sema, out);
            }
        }
        _ => {}
    }
}

fn block_mentions_trait_method(block: &Block, sema: &SemaResult) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => {
                if expr_mentions_trait_method(value, sema) {
                    return true;
                }
            }
            Stmt::Expr { expr, .. } | Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } => {
                if expr_mentions_trait_method(expr, sema) {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } if expr_mentions_trait_method(v, sema) => {
                return true;
            }
            _ => {}
        }
    }
    block
        .tail
        .as_deref()
        .is_some_and(|t| expr_mentions_trait_method(t, sema))
}

fn expr_mentions_trait_method(expr: &Expr, sema: &SemaResult) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            if matches!(
                sema.expr_defs.get(&callee.id()),
                Some(&DefId::TraitMethod(_, _))
            ) {
                return true;
            }
            expr_mentions_trait_method(callee, sema)
                || args.iter().any(|a| expr_mentions_trait_method(a, sema))
        }
        Expr::MethodCall {
            id, receiver, args, ..
        } => {
            if matches!(sema.expr_defs.get(id), Some(&DefId::TraitMethod(_, _))) {
                return true;
            }
            expr_mentions_trait_method(receiver, sema)
                || args.iter().any(|a| expr_mentions_trait_method(a, sema))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_mentions_trait_method(lhs, sema) || expr_mentions_trait_method(rhs, sema)
        }
        Expr::Unary { operand, .. }
        | Expr::View { expr: operand, .. }
        | Expr::Old { expr: operand, .. }
        | Expr::Cast { expr: operand, .. }
        | Expr::FieldAccess {
            target: operand, ..
        }
        | Expr::TupleIndex {
            target: operand, ..
        } => expr_mentions_trait_method(operand, sema),
        Expr::Index { target, index, .. } => {
            expr_mentions_trait_method(target, sema) || expr_mentions_trait_method(index, sema)
        }
        Expr::Quantifier { body, .. } => expr_mentions_trait_method(body, sema),
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            expr_mentions_trait_method(cond, sema)
                || block_mentions_trait_method(then_block, sema)
                || match else_branch {
                    Some(ElseBranch::Block(b)) => block_mentions_trait_method(b, sema),
                    Some(ElseBranch::If(e)) => expr_mentions_trait_method(e, sema),
                    None => false,
                }
        }
        Expr::Block { block, .. }
        | Expr::ProofBlock { block, .. }
        | Expr::UnsafeBlock { block, .. } => block_mentions_trait_method(block, sema),
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            elems.iter().any(|e| expr_mentions_trait_method(e, sema))
        }
        Expr::ArrayRepeat { value, count, .. } => {
            expr_mentions_trait_method(value, sema) || expr_mentions_trait_method(count, sema)
        }
        Expr::StructLit { fields, .. } => fields
            .iter()
            .any(|f| expr_mentions_trait_method(&f.value, sema)),
        Expr::Range { start, end, .. } => {
            start
                .as_deref()
                .is_some_and(|s| expr_mentions_trait_method(s, sema))
                || end
                    .as_deref()
                    .is_some_and(|e| expr_mentions_trait_method(e, sema))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_mentions_trait_method(scrutinee, sema)
                || arms
                    .iter()
                    .any(|arm| expr_mentions_trait_method(&arm.body, sema))
        }
        _ => false,
    }
}

fn block_needs_concrete_trait_dict(
    block: &Block,
    active_tps: &[TypeParamDef],
    sema: &SemaResult,
) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => {
                if expr_needs_concrete_trait_dict(value, active_tps, sema) {
                    return true;
                }
            }
            Stmt::Expr { expr, .. } | Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } => {
                if expr_needs_concrete_trait_dict(expr, active_tps, sema) {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. }
                if expr_needs_concrete_trait_dict(v, active_tps, sema) =>
            {
                return true;
            }
            _ => {}
        }
    }
    block
        .tail
        .as_deref()
        .is_some_and(|t| expr_needs_concrete_trait_dict(t, active_tps, sema))
}

fn expr_needs_concrete_trait_dict(
    expr: &Expr,
    active_tps: &[TypeParamDef],
    sema: &SemaResult,
) -> bool {
    let check_fn_call = |call_id: ExprId, callee_id: Option<ExprId>, fid: FnId| -> bool {
        let sig = &sema.symbols.fns[fid.0 as usize];
        if !sig.type_params.iter().any(|tp| !tp.bounds.is_empty()) {
            return false;
        }
        let Some(targs) = sema
            .expr_type_args
            .get(&call_id)
            .or_else(|| callee_id.and_then(|cid| sema.expr_type_args.get(&cid)))
        else {
            return false;
        };
        for (tp, targ) in sig.type_params.iter().zip(targs.iter()) {
            for &tid in &tp.bounds {
                if matches!(
                    sema.symbols
                        .resolve_trait_impl_in_bounds(targ, tid, active_tps),
                    Some(ResolvedTraitImpl::Concrete { .. })
                ) {
                    return true;
                }
            }
        }
        false
    };

    match expr {
        Expr::Call { callee, args, .. } => {
            if let Some(&DefId::Fn(fid)) = sema.expr_defs.get(&callee.id())
                && check_fn_call(expr.id(), Some(callee.id()), fid)
            {
                return true;
            }
            expr_needs_concrete_trait_dict(callee, active_tps, sema)
                || args
                    .iter()
                    .any(|a| expr_needs_concrete_trait_dict(a, active_tps, sema))
        }
        Expr::MethodCall {
            id, receiver, args, ..
        } => {
            if let Some(&DefId::Fn(fid)) = sema.expr_defs.get(id)
                && check_fn_call(*id, None, fid)
            {
                return true;
            }
            expr_needs_concrete_trait_dict(receiver, active_tps, sema)
                || args
                    .iter()
                    .any(|a| expr_needs_concrete_trait_dict(a, active_tps, sema))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_needs_concrete_trait_dict(lhs, active_tps, sema)
                || expr_needs_concrete_trait_dict(rhs, active_tps, sema)
        }
        Expr::Unary { operand, .. }
        | Expr::View { expr: operand, .. }
        | Expr::Old { expr: operand, .. }
        | Expr::Cast { expr: operand, .. }
        | Expr::FieldAccess {
            target: operand, ..
        }
        | Expr::TupleIndex {
            target: operand, ..
        } => expr_needs_concrete_trait_dict(operand, active_tps, sema),
        Expr::Index { target, index, .. } => {
            expr_needs_concrete_trait_dict(target, active_tps, sema)
                || expr_needs_concrete_trait_dict(index, active_tps, sema)
        }
        Expr::Quantifier { body, .. } => expr_needs_concrete_trait_dict(body, active_tps, sema),
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            expr_needs_concrete_trait_dict(cond, active_tps, sema)
                || block_needs_concrete_trait_dict(then_block, active_tps, sema)
                || match else_branch {
                    Some(ElseBranch::Block(b)) => {
                        block_needs_concrete_trait_dict(b, active_tps, sema)
                    }
                    Some(ElseBranch::If(e)) => expr_needs_concrete_trait_dict(e, active_tps, sema),
                    None => false,
                }
        }
        Expr::Block { block, .. }
        | Expr::ProofBlock { block, .. }
        | Expr::UnsafeBlock { block, .. } => {
            block_needs_concrete_trait_dict(block, active_tps, sema)
        }
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => elems
            .iter()
            .any(|e| expr_needs_concrete_trait_dict(e, active_tps, sema)),
        Expr::ArrayRepeat { value, count, .. } => {
            expr_needs_concrete_trait_dict(value, active_tps, sema)
                || expr_needs_concrete_trait_dict(count, active_tps, sema)
        }
        Expr::StructLit { fields, .. } => fields
            .iter()
            .any(|f| expr_needs_concrete_trait_dict(&f.value, active_tps, sema)),
        Expr::Range { start, end, .. } => {
            start
                .as_deref()
                .is_some_and(|s| expr_needs_concrete_trait_dict(s, active_tps, sema))
                || end
                    .as_deref()
                    .is_some_and(|e| expr_needs_concrete_trait_dict(e, active_tps, sema))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_needs_concrete_trait_dict(scrutinee, active_tps, sema)
                || arms
                    .iter()
                    .any(|arm| expr_needs_concrete_trait_dict(&arm.body, active_tps, sema))
        }
        _ => false,
    }
}
