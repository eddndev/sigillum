use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use lexer::Symbol;
use parser::{Block, ContractClause, ElseBranch, Expr, FnKind, Stmt};
use sema::{
    ConstParamDef, ConstVal, DefId, IntWidth, ResolvedTraitImpl, Signedness, TheoremId, TraitId,
    TraitImplId, Ty, TypeParamDef,
};

use super::adts::{lean_field_name, lean_variant_name, sanitize_lean_ident, tuple_proj_lean};
use super::{LeanDecl, TranslateEnv, VcGen, VcKind, conjoin_props, int_range_strings, tarjan_scc};

pub(super) fn lean_trait_method_field(raw: &str) -> String {
    if raw == "wf" {
        "«spec wf»".into()
    } else {
        lean_field_name(raw)
    }
}

impl<'a> VcGen<'a> {
    pub(super) fn trait_law_field_name(&self, tid: TraitId, lidx: usize) -> String {
        let tdef = &self.sema.symbols.traits[tid.0 as usize];
        let raw = self.interner.resolve(tdef.laws[lidx].name);
        let cand = if raw.starts_with("law_") {
            lean_field_name(raw)
        } else {
            lean_field_name(&format!("law_{raw}"))
        };
        let collides = cand == "wf"
            || tdef.methods.iter().any(|m| {
                m.kind == FnKind::Spec
                    && lean_trait_method_field(self.interner.resolve(m.name)) == cand
            });
        if collides {
            format!("law_{lidx}_{raw}")
        } else {
            cand
        }
    }

    pub(super) fn format_generic_header(
        &self,
        type_params: &[TypeParamDef],
        const_params: &[ConstParamDef],
        named_inhabited: bool,
    ) -> String {
        let mut out = String::new();
        for i in 0..type_params.len() {
            if named_inhabited {
                let _ = write!(out, " (T_{i} : Type) [inh_T_{i} : Inhabited T_{i}]");
            } else {
                let _ = write!(out, " (T_{i} : Type) [Inhabited T_{i}]");
            }
        }
        for j in 0..const_params.len() {
            let _ = write!(out, " (c_{j} : Int)");
        }
        for (i, tp) in type_params.iter().enumerate() {
            for &tid in &tp.bounds {
                if self.emitted_traits.contains(&tid)
                    && let Some(trait_lean) = self.trait_lean_names.get(tid.0 as usize)
                {
                    let _ = write!(out, " [inst_T_{i}_{} : {trait_lean} T_{i}]", tid.0);
                }
            }
        }
        out
    }

    pub(super) fn format_generic_arg_names(
        &self,
        type_params: &[TypeParamDef],
        const_params: &[ConstParamDef],
    ) -> Vec<String> {
        let mut args = Vec::new();
        for i in 0..type_params.len() {
            args.push(format!("T_{i}"));
            args.push(format!("inh_T_{i}"));
        }
        for j in 0..const_params.len() {
            args.push(format!("c_{j}"));
        }
        for (i, tp) in type_params.iter().enumerate() {
            for &tid in &tp.bounds {
                if self.emitted_traits.contains(&tid) {
                    args.push(format!("inst_T_{i}_{}", tid.0));
                }
            }
        }
        args
    }

    /// Resolve a Lean dictionary term for `ty : tid` in the current ambient generic context
    /// (`self.current_type_params`), returning `None` if no emitted impl or param bound exists.
    pub(super) fn lean_trait_dict_term(
        &self,
        ty: &Ty,
        tid: TraitId,
        const_subst: &[ConstVal],
    ) -> Option<String> {
        self.lean_trait_dict_term_rec(ty, tid, const_subst, 0)
    }

    fn lean_trait_dict_term_rec(
        &self,
        ty: &Ty,
        tid: TraitId,
        const_subst: &[ConstVal],
        depth: usize,
    ) -> Option<String> {
        if depth > 32 {
            return None;
        }
        let resolved =
            self.sema
                .symbols
                .resolve_trait_impl_in_bounds(ty, tid, &self.current_type_params)?;
        match resolved {
            ResolvedTraitImpl::Param {
                param_index,
                trait_id,
            } => {
                if !self.emitted_traits.contains(&trait_id) {
                    return None;
                }
                if self.in_trait_class_def == Some(trait_id) && param_index == 0 {
                    return None;
                }
                if self.in_trait_law_helper == Some(trait_id) && param_index == 0 {
                    return Some("inst".into());
                }
                Some(format!("inst_T_{param_index}_{}", trait_id.0))
            }
            ResolvedTraitImpl::Concrete {
                impl_id,
                type_args,
                const_args,
            } => {
                if !self.emitted_trait_impls.contains(&impl_id) {
                    return None;
                }
                let imp = self.sema.symbols.trait_impls.get(impl_id.0 as usize)?;
                let inst_name = self.trait_impl_lean_names.get(impl_id.0 as usize)?;
                if imp.type_params.is_empty() && imp.const_params.is_empty() {
                    return Some(inst_name.clone());
                }
                let mut parts = Vec::new();
                for targ in &type_args {
                    let lt = self.lean_type_for(targ)?;
                    if lt == "Prop" {
                        return None;
                    }
                    parts.push(lt);
                    parts.push("inferInstance".into());
                }
                for carg in &const_args {
                    let ct = self.const_val_lean_term(carg, const_subst)?;
                    parts.push(format!("({ct})"));
                }
                for (tp, targ) in imp.type_params.iter().zip(type_args.iter()) {
                    for &req_tid in &tp.bounds {
                        let sub_dict =
                            self.lean_trait_dict_term_rec(targ, req_tid, const_subst, depth + 1)?;
                        parts.push(sub_dict);
                    }
                }
                Some(format!("(@{inst_name} {})", parts.join(" ")))
            }
        }
    }

    // ========================================================================
    // Shared law parameter hypothesis collector (exact definitional match
    // between `class trait_<T>` law fields, `law_helper`, and impl law VCs)
    // ========================================================================

    fn collect_law_param_hyps(
        &self,
        raw_ty: &Ty,
        self_ty: &Ty,
        term: &str,
        self_wf: &dyn Fn(&str) -> Result<String, String>,
        depth: usize,
        out: &mut Vec<String>,
    ) -> Result<(), String> {
        match raw_ty {
            Ty::Param { index: 0, .. } => {
                out.push(self_wf(term)?);
                Ok(())
            }
            Ty::Int(_, _) => {
                if let Some(b) = self.int_bounds_prop(raw_ty, term) {
                    out.push(b);
                }
                Ok(())
            }
            Ty::MathNat => {
                out.push(format!("(0 <= ({term}))"));
                Ok(())
            }
            Ty::Ref { inner, .. } => {
                self.collect_law_param_hyps(inner, self_ty, term, self_wf, depth, out)
            }
            Ty::Slice(elem) => {
                let max_usize =
                    int_range_strings(Signedness::Unsigned, IntWidth::Ptr, self.ptr_width).1;
                out.push(format!("(0 <= ({term}).len ∧ ({term}).len <= {max_usize})"));
                self.collect_law_seq_elem_hyps(elem, self_ty, term, self_wf, depth, out)
            }
            Ty::Array(elem, cv) => {
                if let Some(n_term) = self.const_val_lean_term(cv, &[]) {
                    out.push(format!("(({term}).len = ({n_term}))"));
                }
                self.collect_law_seq_elem_hyps(elem, self_ty, term, self_wf, depth, out)
            }
            Ty::Seq(elem) => {
                out.push(format!("(0 <= ({term}).len)"));
                self.collect_law_seq_elem_hyps(elem, self_ty, term, self_wf, depth, out)
            }
            Ty::Tuple(elems) => {
                let arity = elems.len();
                if arity == 1 {
                    self.collect_law_param_hyps(&elems[0], self_ty, term, self_wf, depth, out)?;
                } else if arity >= 2 {
                    for (idx, elem_ty) in elems.iter().enumerate() {
                        let proj = tuple_proj_lean(term, idx, arity);
                        self.collect_law_param_hyps(elem_ty, self_ty, &proj, self_wf, depth, out)?;
                    }
                }
                Ok(())
            }
            Ty::Struct(sid, args, cargs) | Ty::StructView(sid, args, cargs) => {
                if !self.emitted_structs.contains(sid) {
                    return Ok(());
                }
                let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize) else {
                    return Ok(());
                };
                for f in &sdef.fields {
                    let fname = lean_field_name(self.interner.resolve(f.name));
                    let proj = format!("({term}).{fname}");
                    let fty = f.ty.subst(args, cargs);
                    self.collect_law_param_hyps(&fty, self_ty, &proj, self_wf, depth + 1, out)?;
                }
                Ok(())
            }
            Ty::Enum(eid, args, cargs) | Ty::EnumView(eid, args, cargs) => {
                if !self.emitted_enums.contains(eid) {
                    return Ok(());
                }
                let Some(edef) = self.sema.symbols.enums.get(eid.0 as usize) else {
                    return Ok(());
                };
                if edef.variants.is_empty() {
                    return Ok(());
                }
                let Some(lean_enum) = self.enum_lean_names.get(eid.0 as usize) else {
                    return Ok(());
                };
                let mut any_nontrivial = false;
                let mut arms = Vec::with_capacity(edef.variants.len());
                for v in &edef.variants {
                    let vname = lean_variant_name(self.interner.resolve(v.name));
                    let ctor = format!("{lean_enum}.{vname}");
                    if v.fields.is_empty() {
                        arms.push(format!("| {ctor} => (True)"));
                    } else {
                        let mut field_names = Vec::with_capacity(v.fields.len());
                        let mut field_bounds = Vec::new();
                        for (j, fty) in v.fields.iter().enumerate() {
                            let fname = format!("_lf{depth}_{j}");
                            let sub_fty = fty.subst(args, cargs);
                            self.collect_law_param_hyps(
                                &sub_fty,
                                self_ty,
                                &fname,
                                self_wf,
                                depth + 1,
                                &mut field_bounds,
                            )?;
                            field_names.push(fname);
                        }
                        if !field_bounds.is_empty() {
                            any_nontrivial = true;
                        }
                        let body = conjoin_props(&field_bounds);
                        arms.push(format!("| {ctor} {} => ({body})", field_names.join(" ")));
                    }
                }
                if any_nontrivial {
                    out.push(format!(
                        "(match (generalizing := false) ({term}) with {})",
                        arms.join(" ")
                    ));
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn collect_law_seq_elem_hyps(
        &self,
        raw_elem: &Ty,
        self_ty: &Ty,
        seq_term: &str,
        self_wf: &dyn Fn(&str) -> Result<String, String>,
        depth: usize,
        out: &mut Vec<String>,
    ) -> Result<(), String> {
        if let Ty::Int(sign, width) = raw_elem {
            let (min_s, max_s) = int_range_strings(*sign, *width, self.ptr_width);
            out.push(format!(
                "(Seq.elemsInRange ({seq_term}) ({min_s}) ({max_s}))"
            ));
            return Ok(());
        }
        let subst_elem = raw_elem.subst(std::slice::from_ref(self_ty), &[]);
        let Some(elem_lean) = self.lean_type_for(&subst_elem) else {
            return Ok(());
        };
        if elem_lean == "Prop" {
            return Ok(());
        }
        let elem_var = format!("_lel_{depth}");
        let mut elem_hyps = Vec::new();
        self.collect_law_param_hyps(
            raw_elem,
            self_ty,
            &elem_var,
            self_wf,
            depth + 1,
            &mut elem_hyps,
        )?;
        if !elem_hyps.is_empty() {
            let body = conjoin_props(&elem_hyps);
            out.push(format!(
                "(Seq.allElems ({seq_term}) (fun ({elem_var} : {elem_lean}) => ({body})))"
            ));
        }
        Ok(())
    }

    // ========================================================================
    // Pass 1b: Emit Trait `class` Declarations + `law_helper` + `grind_pattern`
    // ========================================================================

    pub(super) fn emit_all_trait_classes(&mut self) {
        let num_traits = self.trait_decls.len();
        for t_idx in 0..num_traits {
            self.emit_trait_class(t_idx);
        }
    }

    fn emit_trait_class(&mut self, t_idx: usize) {
        let tr = self.trait_decls[t_idx];
        let tdef = self.sema.symbols.traits[t_idx].clone();
        let tid = tdef.id;
        let trait_lean = self.trait_lean_names[t_idx].clone();
        let trait_disp = self.sema.symbols.trait_display_name(tid, self.interner);

        let self_sym = self
            .interner
            .lookup("Self")
            .or_else(|| self.interner.lookup("self"))
            .unwrap_or(tr.name);
        let self_ty = Ty::Param {
            index: 0,
            name: self_sym,
        };
        let self_tp = vec![TypeParamDef {
            name: self_sym,
            is_copy: false,
            bounds: vec![tid],
            span: tr.span,
        }];

        self.current_type_params = self_tp.clone();
        self.current_const_params.clear();
        self.in_trait_class_def = Some(tid);

        let mut class_code = format!("class {trait_lean} (T_0 : Type) where\n  wf : T_0 → Prop");
        let mut ok = true;

        // 1. Associated `spec fn` fields.
        for m_sig in &tdef.methods {
            if m_sig.kind != FnKind::Spec {
                continue;
            }
            let mfield = lean_trait_method_field(self.interner.resolve(m_sig.name));
            let Some(ret_lt) = self.lean_type_for(&m_sig.ret) else {
                ok = false;
                break;
            };
            let mut param_lts = Vec::with_capacity(m_sig.params.len());
            for p in &m_sig.params {
                let Some(lt) = self.lean_type_for(&p.ty) else {
                    ok = false;
                    break;
                };
                param_lts.push(lt);
            }
            if !ok {
                break;
            }
            if param_lts.is_empty() {
                let _ = write!(class_code, "\n  {mfield} : {ret_lt}");
            } else {
                let _ = write!(
                    class_code,
                    "\n  {mfield} : {} → {ret_lt}",
                    param_lts.join(" → ")
                );
            }
        }

        // 2. Law fields (quantifying all law params + `wf`/bounds + `requires` -> `ensures`).
        if ok {
            for (lidx, law_sig) in tdef.laws.iter().enumerate() {
                let Some(law_decl) = tr.laws.iter().find(|l| l.span == law_sig.span) else {
                    ok = false;
                    break;
                };
                let lfield = self.trait_law_field_name(tid, lidx);
                let mut param_vars: HashMap<Symbol, String> = HashMap::new();
                let mut param_decls: Vec<(String, String)> =
                    Vec::with_capacity(law_sig.params.len());
                let mut hyps: Vec<String> = Vec::new();
                for p in &law_sig.params {
                    let Some(lt) = self.lean_type_for(&p.ty) else {
                        ok = false;
                        break;
                    };
                    if lt == "Prop" {
                        ok = false;
                        break;
                    }
                    let pname = sanitize_lean_ident(self.interner.resolve(p.name));
                    if self
                        .collect_law_param_hyps(
                            &p.ty,
                            &self_ty,
                            &pname,
                            &|t| Ok(format!("(wf ({t}))")),
                            0,
                            &mut hyps,
                        )
                        .is_err()
                    {
                        ok = false;
                        break;
                    }
                    param_vars.insert(p.name, pname.clone());
                    param_decls.push((pname, lt));
                }
                if !ok {
                    break;
                }

                let env = TranslateEnv {
                    var_expr: &param_vars,
                    old_expr: &param_vars,
                    result_term: None,
                    type_subst: &[],
                    const_subst: &[],
                    active_type_params: &self_tp,
                    active_const_params: &[],
                };

                let mut ens_props = Vec::new();
                for clause in &law_decl.contracts {
                    match clause {
                        ContractClause::Requires { expr, .. } => {
                            if let Some(p) = self.translate_prop_in(expr, &env) {
                                hyps.push(p);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        ContractClause::Ensures { expr, .. } => {
                            if let Some(p) = self.translate_prop_in(expr, &env) {
                                ens_props.push(p);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                if !ok {
                    break;
                }

                let goal = conjoin_props(&ens_props);
                let mut field_ty = format!("({goal})");
                for h in hyps.iter().rev() {
                    field_ty = format!("({h}) → {field_ty}");
                }
                if !param_decls.is_empty() {
                    let binders_str: String = param_decls
                        .iter()
                        .map(|(n, t)| format!(" ({n} : {t})"))
                        .collect();
                    field_ty = format!("∀{binders_str}, {field_ty}");
                }
                let _ = write!(class_code, "\n  {lfield} : {field_ty}");
            }
        }

        self.in_trait_class_def = None;

        if !ok {
            self.fn_name = trait_disp.clone();
            self.binders.clear();
            self.hyps.clear();
            self.push_unsupported(
                VcKind::TraitLaw,
                format!("trait `{trait_disp}`"),
                tr.span,
                format!("trait `{trait_disp}` uses types or law expressions outside the supported Lean 4 fragment"),
            );
            self.current_type_params.clear();
            return;
        }

        self.emitted_traits.insert(tid);
        self.module_decls.push(LeanDecl {
            code: class_code,
            unfold_in_goal: None,
            is_recursive_spec: false,
            error_anchor: None,
        });

        // 3. Emit top-level `law_helper_<Trait>_<law>` + `grind_pattern` for each law!
        self.in_trait_law_helper = Some(tid);
        for (lidx, law_sig) in tdef.laws.iter().enumerate() {
            let Some(law_decl) = tr.laws.iter().find(|l| l.span == law_sig.span) else {
                continue;
            };
            let lfield = self.trait_law_field_name(tid, lidx);
            let helper_name = format!("law_helper_{trait_lean}_{lfield}");

            let mut param_vars: HashMap<Symbol, String> = HashMap::new();
            let mut param_decls: Vec<(String, String)> = Vec::with_capacity(law_sig.params.len());
            let mut param_syms: HashSet<Symbol> = HashSet::new();
            let mut hyps: Vec<String> = Vec::new();
            for p in &law_sig.params {
                let Some(lt) = self.lean_type_for(&p.ty) else {
                    continue;
                };
                let pname = sanitize_lean_ident(self.interner.resolve(p.name));
                let _ = self.collect_law_param_hyps(
                    &p.ty,
                    &self_ty,
                    &pname,
                    &|t| Ok(format!("(@{trait_lean}.wf T_0 inst ({t}))")),
                    0,
                    &mut hyps,
                );
                param_vars.insert(p.name, pname.clone());
                param_decls.push((pname, lt));
                param_syms.insert(p.name);
            }

            let env = TranslateEnv {
                var_expr: &param_vars,
                old_expr: &param_vars,
                result_term: None,
                type_subst: &[],
                const_subst: &[],
                active_type_params: &self_tp,
                active_const_params: &[],
            };

            let mut req_exprs = Vec::new();
            let mut ens_exprs = Vec::new();
            let mut ens_props = Vec::new();
            let mut law_ok = true;
            for clause in &law_decl.contracts {
                match clause {
                    ContractClause::Requires { expr, .. } => {
                        if let Some(p) = self.translate_prop_in(expr, &env) {
                            hyps.push(p);
                            req_exprs.push(expr);
                        } else {
                            law_ok = false;
                            break;
                        }
                    }
                    ContractClause::Ensures { expr, .. } => {
                        if let Some(p) = self.translate_prop_in(expr, &env) {
                            ens_props.push(p);
                            ens_exprs.push(expr);
                        } else {
                            law_ok = false;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if !law_ok {
                continue;
            }

            let goal = conjoin_props(&ens_props);
            let mut sig_str = format!(" {{T_0 : Type}} [inst : {trait_lean} T_0]");
            let mut app_args: Vec<String> = Vec::new();
            for (n, t) in &param_decls {
                let _ = write!(sig_str, " ({n} : {t})");
                app_args.push(n.clone());
            }
            for (hi, h) in hyps.iter().enumerate() {
                let _ = write!(sig_str, " (h_{hi} : {h})");
                app_args.push(format!("h_{hi}"));
            }

            let proof_term = if app_args.is_empty() {
                format!("inst.{lfield}")
            } else {
                format!("inst.{lfield} {}", app_args.join(" "))
            };
            let mut code = format!("theorem {helper_name}{sig_str} : ({goal}) :=\n  {proof_term}");

            // Extract `grind_pattern` triggers covering all law parameters:
            // 1. All clean `inst.<spec_fn>` triggers from `requires`
            // 2. Greedily add clean `inst.<spec_fn>` triggers from `ensures` until all params covered
            // 3. Fallback `wf` for any remaining uncovered `Self`-typed params.
            if !param_syms.is_empty() {
                let mut req_cands: Vec<(String, HashSet<Symbol>)> = Vec::new();
                let mut ens_cands: Vec<(String, HashSet<Symbol>)> = Vec::new();
                for re in &req_exprs {
                    self.collect_law_triggers(re, tid, &env, &param_syms, &mut req_cands);
                }
                for ee in &ens_exprs {
                    self.collect_law_triggers(ee, tid, &env, &param_syms, &mut ens_cands);
                }

                let mut covered: HashSet<Symbol> = HashSet::new();
                let mut chosen: Vec<String> = Vec::new();

                // Take all clean triggers from `requires` (e.g., both `le a b` and `le b a` for antisym,
                // both `le a b` and `le b c` for trans!).
                for (term, syms) in req_cands {
                    if !chosen.contains(&term) {
                        covered.extend(syms);
                        chosen.push(term);
                    }
                }
                // If not yet covering all law parameters, greedily pick from `ensures`.
                if covered.len() < param_syms.len() {
                    for (term, syms) in ens_cands {
                        if syms.iter().any(|s| !covered.contains(s)) {
                            covered.extend(syms);
                            if !chosen.contains(&term) {
                                chosen.push(term);
                            }
                            if covered.len() == param_syms.len() {
                                break;
                            }
                        }
                    }
                }
                // Fallback: cover any remaining `Self` param via `wf`.
                if covered.len() < param_syms.len() {
                    for p in &law_sig.params {
                        if !covered.contains(&p.name)
                            && matches!(p.ty, Ty::Param { index: 0, .. })
                            && let Some(pname) = param_vars.get(&p.name)
                        {
                            let wf_pat = format!("(@{trait_lean}.wf T_0 inst ({pname}))");
                            if !chosen.contains(&wf_pat) {
                                chosen.push(wf_pat);
                            }
                            covered.insert(p.name);
                        }
                    }
                }

                if covered.len() == param_syms.len() && !chosen.is_empty() {
                    let _ = write!(
                        code,
                        "\n\ngrind_pattern {helper_name} => {}",
                        chosen.join(", ")
                    );
                }
            }

            self.module_decls.push(LeanDecl {
                code,
                unfold_in_goal: None,
                is_recursive_spec: false,
                error_anchor: None,
            });
        }

        self.in_trait_law_helper = None;
        self.current_type_params.clear();
    }

    fn collect_law_triggers(
        &self,
        expr: &Expr,
        tid: TraitId,
        env: &TranslateEnv<'_>,
        law_params: &HashSet<Symbol>,
        out: &mut Vec<(String, HashSet<Symbol>)>,
    ) {
        let mut inner_bound = HashSet::new();
        self.collect_law_triggers_rec(expr, tid, env, law_params, &mut inner_bound, out);
    }

    fn collect_law_triggers_rec(
        &self,
        expr: &Expr,
        tid: TraitId,
        env: &TranslateEnv<'_>,
        law_params: &HashSet<Symbol>,
        inner_bound: &mut HashSet<Symbol>,
        out: &mut Vec<(String, HashSet<Symbol>)>,
    ) {
        match expr {
            Expr::Call { callee, args, .. } => {
                if let Some(&DefId::TraitMethod(call_tid, midx)) =
                    self.sema.expr_defs.get(&callee.id())
                    && call_tid == tid
                {
                    let tm_sig = &self.sema.symbols.traits[tid.0 as usize].methods[midx as usize];
                    if tm_sig.kind == FnKind::Spec {
                        let mut syms = HashSet::new();
                        let all_clean = args.iter().all(|a| {
                            self.trigger_arg_is_clean(a, law_params, inner_bound, &mut syms)
                        });
                        if all_clean && !syms.is_empty() {
                            let term = if tm_sig.ret == Ty::Prop {
                                self.translate_prop_in(expr, env)
                            } else {
                                self.translate_term_in(expr, env, false)
                            };
                            if let Some(t) = term {
                                out.push((t, syms));
                            }
                        }
                    }
                }
                for a in args {
                    self.collect_law_triggers_rec(a, tid, env, law_params, inner_bound, out);
                }
            }
            Expr::MethodCall {
                id, receiver, args, ..
            } => {
                if let Some(&DefId::TraitMethod(call_tid, midx)) = self.sema.expr_defs.get(id)
                    && call_tid == tid
                {
                    let tm_sig = &self.sema.symbols.traits[tid.0 as usize].methods[midx as usize];
                    if tm_sig.kind == FnKind::Spec {
                        let mut syms = HashSet::new();
                        let all_clean =
                            self.trigger_arg_is_clean(receiver, law_params, inner_bound, &mut syms)
                                && args.iter().all(|a| {
                                    self.trigger_arg_is_clean(a, law_params, inner_bound, &mut syms)
                                });
                        if all_clean && !syms.is_empty() {
                            let term = if tm_sig.ret == Ty::Prop {
                                self.translate_prop_in(expr, env)
                            } else {
                                self.translate_term_in(expr, env, false)
                            };
                            if let Some(t) = term {
                                out.push((t, syms));
                            }
                        }
                    }
                }
                self.collect_law_triggers_rec(receiver, tid, env, law_params, inner_bound, out);
                for a in args {
                    self.collect_law_triggers_rec(a, tid, env, law_params, inner_bound, out);
                }
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.collect_law_triggers_rec(lhs, tid, env, law_params, inner_bound, out);
                self.collect_law_triggers_rec(rhs, tid, env, law_params, inner_bound, out);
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
                self.collect_law_triggers_rec(operand, tid, env, law_params, inner_bound, out);
            }
            Expr::Index { target, index, .. } => {
                self.collect_law_triggers_rec(target, tid, env, law_params, inner_bound, out);
                self.collect_law_triggers_rec(index, tid, env, law_params, inner_bound, out);
            }
            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                self.collect_law_triggers_rec(cond, tid, env, law_params, inner_bound, out);
                if let Some(tail) = &then_block.tail {
                    self.collect_law_triggers_rec(tail, tid, env, law_params, inner_bound, out);
                }
                match else_branch {
                    Some(ElseBranch::Block(b)) => {
                        if let Some(tail) = &b.tail {
                            self.collect_law_triggers_rec(
                                tail,
                                tid,
                                env,
                                law_params,
                                inner_bound,
                                out,
                            );
                        }
                    }
                    Some(ElseBranch::If(e)) => {
                        self.collect_law_triggers_rec(e, tid, env, law_params, inner_bound, out);
                    }
                    None => {}
                }
            }
            _ => {}
        }
    }

    // ========================================================================
    // Pass 2b: Emit Trait `impl` Law VCs + Zero-Axiom `@[instance_reducible]` Dicts
    // ========================================================================

    pub(super) fn emit_all_trait_impls(&mut self) {
        let num_impls = self.sema.symbols.trait_impls.len();
        if num_impls == 0 {
            return;
        }

        // Compute topological order over trait impls (so impl B referenced by impl A comes first).
        let nodes: Vec<usize> = (0..num_impls).collect();
        let mut deps: HashMap<usize, Vec<usize>> = HashMap::new();
        for imp_idx in 0..num_impls {
            let imp = &self.sema.symbols.trait_impls[imp_idx];
            let mut dep_list = Vec::new();
            for fid in imp.methods.iter().flatten() {
                let fdecl = self.fn_decls[fid.0 as usize];
                if fdecl.kind == FnKind::Spec {
                    self.collect_impl_deps_in_block(
                        &fdecl.body,
                        &imp.type_params,
                        imp.id,
                        &mut dep_list,
                    );
                }
            }
            for thid in imp.law_proofs.iter().flatten() {
                let tdecl = self.theorem_decls[thid.0 as usize];
                self.collect_impl_deps_in_block(
                    &tdecl.body,
                    &imp.type_params,
                    imp.id,
                    &mut dep_list,
                );
            }
            deps.insert(imp_idx, dep_list);
        }

        let sccs = tarjan_scc(&nodes, &deps);
        for comp in sccs {
            for imp_idx in comp {
                self.emit_trait_impl(imp_idx);
            }
        }
    }

    fn collect_impl_deps_in_block(
        &self,
        block: &Block,
        active_tps: &[TypeParamDef],
        self_impl: TraitImplId,
        out: &mut Vec<usize>,
    ) {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let { value, .. } => {
                    self.collect_impl_deps_in_expr(value, active_tps, self_impl, out);
                }
                Stmt::Expr { expr, .. } | Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } => {
                    self.collect_impl_deps_in_expr(expr, active_tps, self_impl, out);
                }
                Stmt::Return { value: Some(v), .. } => {
                    self.collect_impl_deps_in_expr(v, active_tps, self_impl, out);
                }
                _ => {}
            }
        }
        if let Some(tail) = &block.tail {
            self.collect_impl_deps_in_expr(tail, active_tps, self_impl, out);
        }
    }

    fn collect_impl_deps_in_expr(
        &self,
        expr: &Expr,
        active_tps: &[TypeParamDef],
        self_impl: TraitImplId,
        out: &mut Vec<usize>,
    ) {
        let mut record_resolved = |ty: &Ty, tid: TraitId| {
            if let Some(ResolvedTraitImpl::Concrete { impl_id, .. }) = self
                .sema
                .symbols
                .resolve_trait_impl_in_bounds(ty, tid, active_tps)
                && impl_id != self_impl
                && !out.contains(&(impl_id.0 as usize))
            {
                out.push(impl_id.0 as usize);
            }
        };

        match expr {
            Expr::Call { callee, args, .. } => {
                match self.sema.expr_defs.get(&callee.id()) {
                    Some(&DefId::TraitMethod(tid, _)) => {
                        if let Some(self_ty) = self
                            .sema
                            .expr_type_args
                            .get(&expr.id())
                            .or_else(|| self.sema.expr_type_args.get(&callee.id()))
                            .and_then(|v| v.first())
                        {
                            record_resolved(self_ty, tid);
                        }
                    }
                    Some(&DefId::Fn(fid)) => {
                        if let Some(targs) = self
                            .sema
                            .expr_type_args
                            .get(&expr.id())
                            .or_else(|| self.sema.expr_type_args.get(&callee.id()))
                        {
                            let fsig = &self.sema.symbols.fns[fid.0 as usize];
                            for (tp, targ) in fsig.type_params.iter().zip(targs.iter()) {
                                for &tid in &tp.bounds {
                                    record_resolved(targ, tid);
                                }
                            }
                        }
                    }
                    _ => {}
                }
                self.collect_impl_deps_in_expr(callee, active_tps, self_impl, out);
                for a in args {
                    self.collect_impl_deps_in_expr(a, active_tps, self_impl, out);
                }
            }
            Expr::MethodCall {
                id, receiver, args, ..
            } => {
                if let Some(&DefId::TraitMethod(tid, _)) = self.sema.expr_defs.get(id)
                    && let Some(self_ty) = self.sema.expr_type_args.get(id).and_then(|v| v.first())
                {
                    record_resolved(self_ty, tid);
                }
                self.collect_impl_deps_in_expr(receiver, active_tps, self_impl, out);
                for a in args {
                    self.collect_impl_deps_in_expr(a, active_tps, self_impl, out);
                }
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.collect_impl_deps_in_expr(lhs, active_tps, self_impl, out);
                self.collect_impl_deps_in_expr(rhs, active_tps, self_impl, out);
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
            } => self.collect_impl_deps_in_expr(operand, active_tps, self_impl, out),
            Expr::Index { target, index, .. } => {
                self.collect_impl_deps_in_expr(target, active_tps, self_impl, out);
                self.collect_impl_deps_in_expr(index, active_tps, self_impl, out);
            }
            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                self.collect_impl_deps_in_expr(cond, active_tps, self_impl, out);
                self.collect_impl_deps_in_block(then_block, active_tps, self_impl, out);
                match else_branch {
                    Some(ElseBranch::Block(b)) => {
                        self.collect_impl_deps_in_block(b, active_tps, self_impl, out);
                    }
                    Some(ElseBranch::If(e)) => {
                        self.collect_impl_deps_in_expr(e, active_tps, self_impl, out);
                    }
                    None => {}
                }
            }
            Expr::Block { block, .. }
            | Expr::ProofBlock { block, .. }
            | Expr::UnsafeBlock { block, .. } => {
                self.collect_impl_deps_in_block(block, active_tps, self_impl, out);
            }
            Expr::Quantifier { body, .. } => {
                self.collect_impl_deps_in_expr(body, active_tps, self_impl, out);
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.collect_impl_deps_in_expr(scrutinee, active_tps, self_impl, out);
                for arm in arms {
                    self.collect_impl_deps_in_expr(&arm.body, active_tps, self_impl, out);
                }
            }
            _ => {}
        }
    }

    fn emit_trait_impl(&mut self, imp_idx: usize) {
        let imp = self.sema.symbols.trait_impls[imp_idx].clone();
        let tid = imp.trait_id;
        let tdef = self.sema.symbols.traits[tid.0 as usize].clone();
        let tr = self.trait_decls[tid.0 as usize];
        let trait_lean = self.trait_lean_names[tid.0 as usize].clone();
        let inst_name = self.trait_impl_lean_names[imp_idx].clone();
        let trait_disp = self.sema.symbols.trait_display_name(tid, self.interner);
        let target_disp = imp.target_ty.display_with(
            &|sid| self.sema.symbols.struct_display_name(sid, self.interner),
            &|eid| self.sema.symbols.enum_display_name(eid, self.interner),
            &|sym| self.interner.resolve(sym).to_string(),
        );
        let impl_disp = format!("impl {trait_disp} for {target_disp}");

        if !self.emitted_traits.contains(&tid) {
            return;
        }

        self.current_type_params = imp.type_params.clone();
        self.current_const_params = imp.const_params.clone();

        let Some(lean_target_ty) = self.lean_type_for(&imp.target_ty) else {
            self.fn_name = impl_disp.clone();
            self.binders.clear();
            self.hyps.clear();
            self.push_unsupported(
                VcKind::TraitLaw,
                impl_disp,
                imp.span,
                "trait impl target type is outside the supported Lean 4 fragment",
            );
            self.current_type_params.clear();
            self.current_const_params.clear();
            return;
        };

        // Ensure every associated `spec fn` of this impl was translated.
        let mut spec_method_entries: Vec<(usize, String, sema::FnId)> = Vec::new();
        for (midx, m_sig) in tdef.methods.iter().enumerate() {
            if m_sig.kind != FnKind::Spec {
                continue;
            }
            let Some(impl_fid) = imp.methods.get(midx).copied().flatten() else {
                self.fn_name = impl_disp.clone();
                self.binders.clear();
                self.hyps.clear();
                self.push_unsupported(
                    VcKind::TraitLaw,
                    impl_disp,
                    imp.span,
                    format!(
                        "missing associated `spec fn` `{}` in trait impl",
                        self.interner.resolve(m_sig.name)
                    ),
                );
                self.current_type_params.clear();
                self.current_const_params.clear();
                return;
            };
            if !self.translated_spec_fns.contains(&impl_fid) {
                self.fn_name = impl_disp.clone();
                self.binders.clear();
                self.hyps.clear();
                self.push_unsupported(
                    VcKind::TraitLaw,
                    impl_disp,
                    imp.span,
                    format!(
                        "associated `spec fn` `{}` could not be translated into Lean 4",
                        self.interner.resolve(m_sig.name)
                    ),
                );
                self.current_type_params.clear();
                self.current_const_params.clear();
                return;
            }
            let mfield = lean_trait_method_field(self.interner.resolve(m_sig.name));
            spec_method_entries.push((midx, mfield, impl_fid));
        }

        // Compute `wf_body` for `v_self` (bounds + struct invariants; strict E0501 on untranslatable invariant!).
        let wf_body_for = |this: &Self, term: &str| -> Result<String, String> {
            let mut props = Vec::new();
            this.collect_type_bounds(&imp.target_ty, term, &mut props);
            this.collect_type_invariants(&imp.target_ty, term, &[], &mut props)?;
            Ok(conjoin_props(&props))
        };
        let wf_body_self = match wf_body_for(self, "v_self") {
            Ok(b) => b,
            Err(reason) => {
                self.fn_name = impl_disp.clone();
                self.binders.clear();
                self.hyps.clear();
                self.push_unsupported(VcKind::TypeInvariant, impl_disp, imp.span, reason);
                self.current_type_params.clear();
                self.current_const_params.clear();
                return;
            }
        };

        let self_sym = self
            .interner
            .lookup("Self")
            .or_else(|| self.interner.lookup("self"))
            .unwrap_or(tr.name);
        let trait_self_tp = vec![TypeParamDef {
            name: self_sym,
            is_copy: false,
            bounds: vec![tid],
            span: tr.span,
        }];
        let self_subst = [imp.target_ty.clone()];

        let impl_header = self.format_generic_header(&imp.type_params, &imp.const_params, true);
        let impl_arg_names = self.format_generic_arg_names(&imp.type_params, &imp.const_params);

        // Emit law VCs for every law in the trait!
        let mut law_field_values: Vec<(String, String)> = Vec::with_capacity(tdef.laws.len());
        let mut last_law_vc_idx: Option<usize> = None;
        let mut all_laws_ok = true;

        for (lidx, law_sig) in tdef.laws.iter().enumerate() {
            let Some(law_decl) = tr.laws.iter().find(|l| l.span == law_sig.span) else {
                all_laws_ok = false;
                break;
            };
            let law_raw_name = self.interner.resolve(law_sig.name).to_string();
            let lfield = self.trait_law_field_name(tid, lidx);

            self.fn_name = format!("<{target_disp} as {trait_disp}>::{law_raw_name}");
            self.binders.clear();
            self.hyps.clear();
            self.var_expr.clear();
            self.var_types.clear();
            self.old_expr.clear();
            self.reborrow_scopes.clear();
            self.loop_modified_stack.clear();
            self.fresh_counter = 0;

            // Exact binders matching `impl` generics + law parameters.
            // NOTE: do NOT add extra `const_params` usize bounds as outer hypotheses so the
            // VC's curried type matches `class`'s `law_<name>` field 100% definitionally!
            self.push_type_param_binders(&imp.type_params);
            for j in 0..imp.const_params.len() {
                self.binders.push((format!("c_{j}"), "Int".into()));
            }
            self.push_trait_bound_binders(&imp.type_params);

            let mut law_param_vars: HashMap<Symbol, String> = HashMap::new();
            let mut law_param_decls: Vec<(String, String)> =
                Vec::with_capacity(law_sig.params.len());
            let mut law_param_tys: Vec<Ty> = Vec::with_capacity(law_sig.params.len());
            let mut law_hyps: Vec<String> = Vec::new();
            let mut law_ok = true;

            for p in &law_sig.params {
                let inst_pty = p.ty.subst(&self_subst, &[]);
                let Some(lt) = self.lean_type_for(&inst_pty) else {
                    law_ok = false;
                    break;
                };
                if lt == "Prop" {
                    law_ok = false;
                    break;
                }
                let pname = sanitize_lean_ident(self.interner.resolve(p.name));
                self.binders.push((pname.clone(), lt.clone()));
                if let Err(reason) = self.collect_law_param_hyps(
                    &p.ty,
                    &imp.target_ty,
                    &pname,
                    &|t| wf_body_for(self, t),
                    0,
                    &mut law_hyps,
                ) {
                    self.push_unsupported(VcKind::TraitLaw, self.fn_name.clone(), imp.span, reason);
                    law_ok = false;
                    break;
                }
                law_param_vars.insert(p.name, pname.clone());
                law_param_decls.push((pname, lt));
                law_param_tys.push(inst_pty);
            }

            if !law_ok {
                all_laws_ok = false;
                break;
            }

            let law_env = TranslateEnv {
                var_expr: &law_param_vars,
                old_expr: &law_param_vars,
                result_term: None,
                type_subst: &self_subst,
                const_subst: &[],
                active_type_params: &trait_self_tp,
                active_const_params: &[],
            };

            let mut ens_props = Vec::new();
            for clause in &law_decl.contracts {
                match clause {
                    ContractClause::Requires { expr, .. } => {
                        if let Some(p) = self.translate_prop_in(expr, &law_env) {
                            law_hyps.push(p);
                        } else {
                            self.push_unsupported(
                                VcKind::TraitLaw,
                                format!("trait law `{law_raw_name}` of `{impl_disp}`"),
                                imp.span,
                                "cannot translate trait law `requires` clause for impl",
                            );
                            law_ok = false;
                            break;
                        }
                    }
                    ContractClause::Ensures { expr, .. } => {
                        if let Some(p) = self.translate_prop_in(expr, &law_env) {
                            ens_props.push(p);
                        } else {
                            self.push_unsupported(
                                VcKind::TraitLaw,
                                format!("trait law `{law_raw_name}` of `{impl_disp}`"),
                                imp.span,
                                "cannot translate trait law `ensures` clause for impl",
                            );
                            law_ok = false;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if !law_ok {
                all_laws_ok = false;
                break;
            }

            let law_goal = conjoin_props(&ens_props);
            self.hyps = law_hyps.clone();

            if let Some(thid) = imp.law_proofs.get(lidx).copied().flatten() {
                let (vc_idx, proof_expr) = self.gen_explicit_law_proof(
                    thid,
                    &law_raw_name,
                    &impl_disp,
                    &law_param_decls,
                    &law_param_tys,
                    &law_hyps,
                    &law_goal,
                    &impl_arg_names,
                );
                if let Some(idx) = vc_idx {
                    last_law_vc_idx = Some(idx);
                    law_field_values.push((lfield, proof_expr));
                } else {
                    all_laws_ok = false;
                    break;
                }
            } else {
                let vc_idx = self.vcs.len();
                self.push_vc(
                    VcKind::TraitLaw,
                    format!("trait law `{law_raw_name}` of `{impl_disp}`"),
                    imp.span,
                    law_goal,
                );
                last_law_vc_idx = Some(vc_idx);
                let vc_id = self.vcs[vc_idx].id;
                let term = if impl_arg_names.is_empty() {
                    format!("@vc_{vc_id}")
                } else {
                    format!("(@vc_{vc_id} {})", impl_arg_names.join(" "))
                };
                law_field_values.push((lfield, term));
            }
        }

        if !all_laws_ok {
            self.current_type_params.clear();
            self.current_const_params.clear();
            return;
        }

        // Build `@[instance_reducible] noncomputable def inst_...` + `@[simp, grind =]` projection unfold theorems.
        let mut dict_fields: Vec<String> = Vec::new();
        dict_fields.push(format!(
            "  wf := fun (v_self : {lean_target_ty}) => {wf_body_self}"
        ));
        let mut unfold_decls: Vec<LeanDecl> = Vec::new();

        let inst_applied = if impl_arg_names.is_empty() {
            inst_name.clone()
        } else {
            format!("(@{inst_name} {})", impl_arg_names.join(" "))
        };

        unfold_decls.push(LeanDecl {
            code: format!(
                "@[simp, grind =] theorem {inst_name}_wf{impl_header} (v_self : {lean_target_ty}) :\n  (@{trait_lean}.wf {lean_target_ty} {inst_applied} v_self) = {wf_body_self} := rfl"
            ),
            unfold_in_goal: None,
            is_recursive_spec: false,
            error_anchor: None,
        });

        for (midx, mfield, impl_fid) in &spec_method_entries {
            let impl_spec_name = &self.spec_fn_lean_names[impl_fid.0 as usize];
            let impl_spec_applied = if impl_arg_names.is_empty() {
                impl_spec_name.clone()
            } else {
                format!("(@{impl_spec_name} {})", impl_arg_names.join(" "))
            };
            dict_fields.push(format!("  {mfield} := {impl_spec_applied}"));

            let tm_sig = &tdef.methods[*midx];
            let mut m_binders = String::new();
            let mut m_args = Vec::with_capacity(tm_sig.params.len());
            for (pi, p) in tm_sig.params.iter().enumerate() {
                let inst_pty = p.ty.subst(&self_subst, &[]);
                let Some(lt) = self.lean_type_for(&inst_pty) else {
                    continue;
                };
                let pn = format!("_a_{pi}");
                let _ = write!(m_binders, " ({pn} : {lt})");
                m_args.push(pn);
            }
            let args_sp = if m_args.is_empty() {
                String::new()
            } else {
                format!(" {}", m_args.join(" "))
            };
            unfold_decls.push(LeanDecl {
                code: format!(
                    "@[simp, grind =] theorem {inst_name}_{mfield}{impl_header}{m_binders} :\n  (@{trait_lean}.{mfield} {lean_target_ty} {inst_applied}{args_sp}) = ({impl_spec_applied}{args_sp}) := rfl"
                ),
                unfold_in_goal: None,
                is_recursive_spec: false,
                error_anchor: None,
            });
        }

        for (lfield, lterm) in &law_field_values {
            dict_fields.push(format!("  {lfield} := {lterm}"));
        }

        let inst_decl = LeanDecl {
            code: format!(
                "@[instance_reducible] noncomputable def {inst_name}{impl_header} : {trait_lean} {lean_target_ty} := {{\n{}\n}}",
                dict_fields.join(",\n")
            ),
            unfold_in_goal: None,
            is_recursive_spec: false,
            error_anchor: None,
        };

        if let Some(vc_idx) = last_law_vc_idx {
            self.vcs[vc_idx].post_decls.push(inst_decl);
            self.vcs[vc_idx].post_decls.extend(unfold_decls);
        } else if let Some(last_vc) = self
            .vcs
            .iter_mut()
            .rev()
            .find(|vc| vc.unsupported_reason.is_none())
        {
            // Zero-law trait impl after earlier law VCs: attach to last valid VC's `post_decls`
            // so it can safely reference earlier trait impls.
            last_vc.post_decls.push(inst_decl);
            last_vc.post_decls.extend(unfold_decls);
        } else {
            // Zero-law trait impl with no prior VCs: emit directly into `module_decls`.
            self.module_decls.push(inst_decl);
            self.module_decls.extend(unfold_decls);
        }

        self.emitted_trait_impls.insert(imp.id);
        self.current_type_params.clear();
        self.current_const_params.clear();
    }

    /// Verify an explicit `theorem law_... { ... }` proof block inside a trait `impl`
    /// and construct a zero-axiom Lean proof term matching the trait law's exact signature.
    #[allow(clippy::too_many_arguments)]
    fn gen_explicit_law_proof(
        &mut self,
        thid: TheoremId,
        law_raw_name: &str,
        impl_disp: &str,
        law_param_decls: &[(String, String)],
        law_param_tys: &[Ty],
        law_hyps: &[String],
        law_goal: &str,
        impl_arg_names: &[String],
    ) -> (Option<usize>, String) {
        let proof_decl = self.theorem_decls[thid.0 as usize];
        let proof_sig = self.sema.symbols.theorems[thid.0 as usize].clone();

        self.current_theorem_id = Some(thid);
        for ((p_sig, (lean_name, _)), p_ty) in proof_sig
            .params
            .iter()
            .zip(law_param_decls.iter())
            .zip(law_param_tys.iter())
        {
            self.var_expr.insert(p_sig.name, lean_name.clone());
            self.old_expr.insert(p_sig.name, lean_name.clone());
            self.var_types.insert(p_sig.name, p_ty.clone());
        }

        // Use direct linear step chaining when the body consists solely of `let` + `assert`
        // statements (100% zero-axiom proof term passing each proved `assert` into `vc_law`).
        let base_binders = self.binders.clone();
        let base_hyps_len = law_hyps.len();
        let mut step_vcs: Vec<usize> = Vec::new();
        let can_chain = proof_decl.body.tail.is_none()
            && proof_decl
                .body
                .stmts
                .iter()
                .all(|s| matches!(s, Stmt::Let { .. } | Stmt::Assert { .. }));

        if can_chain {
            for stmt in &proof_decl.body.stmts {
                match stmt {
                    Stmt::Let {
                        name: Some(sym),
                        value,
                        ..
                    } => {
                        let ty = self
                            .sema
                            .expr_types
                            .get(&value.id())
                            .cloned()
                            .unwrap_or(Ty::Error);
                        self.var_types.insert(*sym, ty);
                        if let Some(term) = self.translate_term(value, None, false) {
                            self.var_expr.insert(*sym, term);
                        }
                    }
                    Stmt::Assert { expr, span } => {
                        if let Some(prop) = self.translate_prop(expr, None) {
                            let step_idx = self.vcs.len();
                            self.push_vc(
                                VcKind::Assert,
                                "law proof assertion",
                                *span,
                                prop.clone(),
                            );
                            step_vcs.push(self.vcs[step_idx].id);
                            self.hyps.push(prop);
                        } else {
                            self.push_unsupported(
                                VcKind::Assert,
                                "law proof assertion",
                                *span,
                                "law proof assertion uses constructs outside the supported Lean 4 fragment",
                            );
                            self.current_theorem_id = None;
                            return (None, String::new());
                        }
                    }
                    _ => {}
                }
            }
        } else {
            // General proof block (e.g. `if`, `match`, lemma calls): verify every assertion
            // and lemma precondition in the body, then prove the trait law cleanly from
            // `law_hyps` (zero axioms!).
            self.gen_proof_block(&proof_decl.body);
            self.binders = base_binders;
            self.hyps = law_hyps.to_vec();
        }

        let vc_idx = self.vcs.len();
        self.push_vc(
            VcKind::TraitLaw,
            format!("trait law `{law_raw_name}` of `{impl_disp}`"),
            proof_decl.span,
            law_goal.to_string(),
        );
        let final_vc_id = self.vcs[vc_idx].id;
        self.current_theorem_id = None;

        if step_vcs.is_empty() {
            let term = if impl_arg_names.is_empty() {
                format!("@vc_{final_vc_id}")
            } else {
                format!("(@vc_{final_vc_id} {})", impl_arg_names.join(" "))
            };
            return (Some(vc_idx), term);
        }

        // Build exact zero-axiom chained proof lambda:
        // `fun (v_a : ...) (h_0 : ...) => let _s0 := @vc_...; ...; @vc_final ... _s0 ...`
        let mut fun_binders = String::new();
        let mut base_args: Vec<String> = impl_arg_names.to_vec();
        for (pn, pt) in law_param_decls {
            let _ = write!(fun_binders, " ({pn} : {pt})");
            base_args.push(pn.clone());
        }
        for (hi, hyp) in law_hyps.iter().enumerate().take(base_hyps_len) {
            let hn = format!("_lh_{hi}");
            let _ = write!(fun_binders, " ({hn} : {hyp})");
            base_args.push(hn);
        }

        let mut body = String::new();
        let mut step_names: Vec<String> = Vec::with_capacity(step_vcs.len());
        for (si, &svid) in step_vcs.iter().enumerate() {
            let sname = format!("_ls_{si}");
            let mut call_args = base_args.clone();
            call_args.extend(step_names.iter().cloned());
            let app = if call_args.is_empty() {
                format!("@vc_{svid}")
            } else {
                format!("(@vc_{svid} {})", call_args.join(" "))
            };
            let _ = write!(body, "let {sname} := {app}; ");
            step_names.push(sname);
        }
        let mut final_args = base_args;
        final_args.extend(step_names);
        let final_app = if final_args.is_empty() {
            format!("@vc_{final_vc_id}")
        } else {
            format!("(@vc_{final_vc_id} {})", final_args.join(" "))
        };
        let term = format!("(fun{fun_binders} => {body}{final_app})");
        (Some(vc_idx), term)
    }
}
