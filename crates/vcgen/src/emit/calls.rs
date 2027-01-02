use std::collections::HashMap;

use diagnostics::Span;
use lexer::Symbol;
use parser::{ContractClause, Expr, ExprId, UnaryOp};
use sema::{ConstVal, DefId, ExternFnId, FnId, ResolvedTraitImpl, TraitId, Ty, TypeParamDef};

use super::lens::{EvaluatedPlace, extract_mut_arg_root_var};
use super::{TranslateEnv, VcGen, VcKind, is_seq_like};

impl<'a> VcGen<'a> {
    pub(super) fn gen_call(
        &mut self,
        call_id: ExprId,
        callee: &Expr,
        args: &[Expr],
        call_span: Span,
        ensures: &[(&Expr, Span)],
    ) -> Option<String> {
        // Handle `extern "C"` FFI calls.
        if let Some(&DefId::ExternFn(efid)) = self.sema.expr_defs.get(&callee.id()) {
            let arg_refs: Vec<&Expr> = args.iter().collect();
            return self.gen_extern_fn_call(efid, &arg_refs, call_span, ensures);
        }

        // Handle trait method calls (`T::cmp(&a, &b)`, `Ord::cmp(&a, &b)`, `u64::cmp(&a, &b)`).
        if let Some(&DefId::TraitMethod(tid, midx)) = self.sema.expr_defs.get(&callee.id()) {
            let arg_refs: Vec<&Expr> = args.iter().collect();
            return self.gen_trait_call(
                call_id,
                Some(callee.id()),
                tid,
                midx,
                &arg_refs,
                call_span,
                ensures,
            );
        }

        // Resolve the callee function declaration and signature.
        let resolved_fn = match self.sema.expr_defs.get(&callee.id()) {
            Some(&DefId::Fn(fid)) => Some(fid.0 as usize),
            _ => {
                if let Expr::Path { segments, .. } = callee
                    && segments.len() == 1
                {
                    self.fn_decls.iter().position(|f| f.name == segments[0])
                } else {
                    None
                }
            }
        };

        let Some(fn_idx) = resolved_fn else {
            for a in args {
                let _ = self.gen_expr(a, ensures);
            }
            return None;
        };

        let arg_refs: Vec<&Expr> = args.iter().collect();
        self.gen_fn_call(
            call_id,
            Some(callee.id()),
            fn_idx,
            &arg_refs,
            call_span,
            ensures,
        )
    }

    pub(super) fn gen_fn_call(
        &mut self,
        call_id: ExprId,
        callee_id: Option<ExprId>,
        fn_idx: usize,
        args: &[&Expr],
        call_span: Span,
        ensures: &[(&Expr, Span)],
    ) -> Option<String> {
        let callee_decl = self.fn_decls[fn_idx];
        let callee_sig = self.sema.symbols.fns[fn_idx].clone();
        let callee_raw_name = self.interner.resolve(callee_decl.name).to_string();
        let callee_name = self
            .sema
            .symbols
            .fn_display_name(FnId(fn_idx as u32), self.interner);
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

        enum MutArgTarget {
            Lens(EvaluatedPlace),
            Fallback(Option<Symbol>),
        }

        // 1. Evaluate arguments in order and capture pre-call terms.
        let mut pre_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut post_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut mut_arg_info: Vec<(usize, MutArgTarget, Ty)> = Vec::new();
        let mut arg_inv_checks: Vec<(Symbol, Ty, Option<String>)> = Vec::new();
        let mut has_mut_raw_ptr_arg = false;

        for (i, &arg_expr) in args.iter().enumerate() {
            let param_sig = callee_sig.params.get(i);
            let is_ghost = param_sig.is_some_and(|p| p.is_ghost);
            let inst_param_ty = param_sig.map(|p| p.ty.subst(&call_targs, &call_cargs));
            if !is_ghost
                && (matches!(inst_param_ty, Some(Ty::RawPtr { is_mut: true, .. }))
                    || matches!(
                        self.sema.expr_types.get(&arg_expr.id()),
                        Some(Ty::RawPtr { is_mut: true, .. })
                    ))
            {
                has_mut_raw_ptr_arg = true;
            }

            if let Some(p) = param_sig
                && !is_ghost
                && let Some(Ty::Ref {
                    is_mut: true,
                    inner,
                }) = &inst_param_ty
            {
                let place_expr = match arg_expr {
                    Expr::Unary {
                        op: UnaryOp::RefMut,
                        operand,
                        ..
                    } => operand.as_ref(),
                    other => other,
                };
                if let Some(place) = self.eval_place_lens(place_expr, ensures) {
                    if let Some(t) = &place.leaf_term {
                        pre_var_expr.insert(p.name, t.clone());
                        post_var_expr.insert(p.name, t.clone());
                    }
                    arg_inv_checks.push((p.name, (**inner).clone(), place.leaf_term.clone()));
                    mut_arg_info.push((i, MutArgTarget::Lens(place), (**inner).clone()));
                } else {
                    let t_opt = self.gen_expr(arg_expr, ensures);
                    if let Some(t) = &t_opt {
                        pre_var_expr.insert(p.name, t.clone());
                        post_var_expr.insert(p.name, t.clone());
                    }
                    arg_inv_checks.push((p.name, (**inner).clone(), t_opt));
                    mut_arg_info.push((
                        i,
                        MutArgTarget::Fallback(extract_mut_arg_root_var(arg_expr)),
                        (**inner).clone(),
                    ));
                }
                continue;
            }

            let mut arg_term = if is_ghost {
                self.translate_term(arg_expr, None, false)
            } else {
                self.gen_expr(arg_expr, ensures)
            };
            if arg_term.is_none() && inst_param_ty == Some(Ty::Unit) {
                arg_term = Some("()".into());
            }

            if let Some(p) = param_sig {
                if let Some(ref ity) = inst_param_ty {
                    arg_inv_checks.push((p.name, ity.clone(), arg_term.clone()));
                }
                if let Some(t) = arg_term {
                    pre_var_expr.insert(p.name, t.clone());
                    post_var_expr.insert(p.name, t);
                }
            }
        }

        // 2a. Boundary #4 (pre-call): check representation invariants on every call argument.
        for (p_name, ity, term) in &arg_inv_checks {
            let pname = self.interner.resolve(*p_name);
            self.check_type_invariants(
                ity,
                term.as_deref(),
                format!("type invariant of argument `{pname}` for call to `{callee_name}`"),
                call_span,
            );
        }

        // 2b. Check every `requires` clause of the callee (and `decreases` if recursive) at this call site.
        {
            let pre_env = TranslateEnv {
                var_expr: &pre_var_expr,
                old_expr: &pre_var_expr,
                result_term: None,
                type_subst: &call_targs,
                const_subst: &call_cargs,
                active_type_params: &callee_sig.type_params,
                active_const_params: &callee_sig.const_params,
            };
            for clause in &callee_decl.contracts {
                if let ContractClause::Requires { expr, .. } = clause {
                    if let Some(goal) = self.translate_prop_in(expr, &pre_env) {
                        self.push_vc(
                            VcKind::CallPrecondition,
                            format!("precondition of `{callee_name}`"),
                            call_span,
                            goal,
                        );
                    } else {
                        self.push_unsupported(
                            VcKind::CallPrecondition,
                            format!("precondition of `{callee_name}`"),
                            call_span,
                            format!(
                                "cannot translate `requires` clause of `{callee_name}` at call site"
                            ),
                        );
                    }
                }
            }

            let same_scc = self.current_fn_idx.is_some_and(|caller_idx| {
                matches!(
                    (
                        self.runtime_scc_of.get(&caller_idx),
                        self.runtime_scc_of.get(&fn_idx)
                    ),
                    (Some(&c_scc), Some(&t_scc)) if c_scc == t_scc
                )
            });
            if same_scc && let Some(caller_d0_opt) = self.current_fn_decreases.clone() {
                let callee_dec_expr = callee_decl.contracts.iter().find_map(|c| match c {
                    ContractClause::Decreases { expr, .. } => Some(expr),
                    _ => None,
                });
                let callee_d1_opt =
                    callee_dec_expr.and_then(|e| self.translate_term_in(e, &pre_env, false));
                match (caller_d0_opt.as_deref(), callee_d1_opt) {
                    (Some(d0), Some(d1)) => {
                        self.push_vc(
                            VcKind::CallDecreasesNonNeg,
                            format!("termination measure of `{}` is non-negative", self.fn_name),
                            call_span,
                            format!("(0 <= ({d0}))"),
                        );
                        self.push_vc(
                            VcKind::CallDecreasesStrict,
                            format!(
                                "termination measure strictly decreases on call to `{callee_name}`"
                            ),
                            call_span,
                            format!("(({d1}) < ({d0}))"),
                        );
                    }
                    _ => {
                        self.push_unsupported(
                            VcKind::CallDecreasesStrict,
                            format!("termination measure on recursive call to `{callee_name}`"),
                            call_span,
                            format!(
                                "cannot translate `decreases` measure for recursive call to `{callee_name}`"
                            ),
                        );
                    }
                }
            }
        }

        // 3. If any raw `*mut` pointer was passed, havoc all mutable locals & `&mut` params.
        if has_mut_raw_ptr_arg {
            self.havoc_all_mut_vars();
        }

        // Havoc every `&mut` argument to a fresh post-call Lean binder, assume its type invariant,
        //    and write back through its place lens (framing untouched sibling fields, or havocing root).
        for (param_idx, target, inner_ty) in mut_arg_info {
            let param_name = callee_sig.params[param_idx].name;
            let pre_term = pre_var_expr.get(&param_name).cloned();
            let prefix = match &target {
                MutArgTarget::Lens(place) => self.interner.resolve(place.root_sym),
                MutArgTarget::Fallback(Some(sym)) => self.interner.resolve(*sym),
                MutArgTarget::Fallback(None) => self.interner.resolve(param_name),
            };
            if let Some(post_binder) = self.fresh_bounded_binder(prefix, &inner_ty) {
                self.assume_type_invariants(
                    &inner_ty,
                    Some(&post_binder),
                    format!(
                        "post-call type invariant of `{}` from `{callee_name}`",
                        self.interner.resolve(param_name)
                    ),
                    call_span,
                );
                if is_seq_like(&inner_ty)
                    && let Some(pre_t) = &pre_term
                {
                    self.hyps
                        .push(format!("(({post_binder}).len = ({pre_t}).len)"));
                }
                match target {
                    MutArgTarget::Lens(place) => {
                        if place.steps.is_empty()
                            && self.var_types.get(&place.root_sym) == Some(&inner_ty)
                        {
                            self.var_expr.insert(place.root_sym, post_binder.clone());
                        } else {
                            self.commit_place_update(&place, Some(post_binder.clone()));
                        }
                    }
                    MutArgTarget::Fallback(Some(root_sym)) => {
                        self.havoc_var(root_sym);
                    }
                    MutArgTarget::Fallback(None) => {}
                }
                post_var_expr.insert(param_name, post_binder);
            } else {
                self.assume_type_invariants(
                    &inner_ty,
                    None,
                    format!(
                        "post-call type invariant of `{}` from `{callee_name}`",
                        self.interner.resolve(param_name)
                    ),
                    call_span,
                );
                match target {
                    MutArgTarget::Lens(place) => {
                        self.commit_place_update(&place, None);
                    }
                    MutArgTarget::Fallback(Some(root_sym)) => {
                        self.havoc_var(root_sym);
                    }
                    MutArgTarget::Fallback(None) => {}
                }
            }
        }

        // 4. Bind the call return value to a fresh Lean binder (with return type bounds + invariants).
        let inst_ret_ty = callee_sig.ret.subst(&call_targs, &call_cargs);
        let ret_term = if inst_ret_ty == Ty::Unit {
            Some("()".into())
        } else {
            self.fresh_bounded_binder(&format!("{callee_raw_name}_ret"), &inst_ret_ty)
        };
        self.assume_type_invariants(
            &inst_ret_ty,
            ret_term.as_deref(),
            format!("return value type invariant from `{callee_name}`"),
            call_span,
        );

        // 5. Inject callee `ensures` clauses as post-call hypotheses (`old(*param)` -> pre, `*param` -> post, `result` -> ret).
        let mut ensures_hyps = Vec::new();
        {
            let post_env = TranslateEnv {
                var_expr: &post_var_expr,
                old_expr: &pre_var_expr,
                result_term: ret_term.as_deref(),
                type_subst: &call_targs,
                const_subst: &call_cargs,
                active_type_params: &callee_sig.type_params,
                active_const_params: &callee_sig.const_params,
            };
            for clause in &callee_decl.contracts {
                if let ContractClause::Ensures { expr, .. } = clause
                    && let Some(prop) = self.translate_prop_in(expr, &post_env)
                {
                    ensures_hyps.push(prop);
                }
            }
        }
        self.hyps.extend(ensures_hyps);

        ret_term
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn gen_trait_call(
        &mut self,
        call_id: ExprId,
        callee_id: Option<ExprId>,
        tid: TraitId,
        midx: u32,
        args: &[&Expr],
        call_span: Span,
        ensures: &[(&Expr, Span)],
    ) -> Option<String> {
        let tdef = self.sema.symbols.traits[tid.0 as usize].clone();
        let tm_sig = tdef.methods[midx as usize].clone();
        let tr_decl = self.trait_decls[tid.0 as usize];
        let tm_decl = tr_decl
            .methods
            .iter()
            .find(|m| m.span == tm_sig.span)
            .or_else(|| tr_decl.methods.get(midx as usize))?;

        let callee_raw_name = self.interner.resolve(tm_sig.name).to_string();
        let callee_name = format!(
            "{}::{}",
            self.sema.symbols.trait_display_name(tid, self.interner),
            callee_raw_name
        );

        let call_targs: Vec<Ty> = self
            .sema
            .expr_type_args
            .get(&call_id)
            .or_else(|| callee_id.and_then(|cid| self.sema.expr_type_args.get(&cid)))
            .cloned()
            .unwrap_or_default();

        let self_sym = self
            .interner
            .lookup("Self")
            .or_else(|| self.interner.lookup("self"))
            .unwrap_or(tdef.name);
        let trait_type_params = [TypeParamDef {
            name: self_sym,
            is_copy: false,
            bounds: vec![tid],
            span: tdef.span,
        }];

        enum MutArgTarget {
            Lens(EvaluatedPlace),
            Fallback(Option<Symbol>),
        }

        // 1. Evaluate arguments in order and capture pre-call terms.
        let mut pre_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut post_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut mut_arg_info: Vec<(usize, MutArgTarget, Ty)> = Vec::new();
        let mut arg_inv_checks: Vec<(Symbol, Ty, Option<String>)> = Vec::new();
        let mut has_mut_raw_ptr_arg = false;

        for (i, &arg_expr) in args.iter().enumerate() {
            let param_sig = tm_sig.params.get(i);
            let is_ghost = param_sig.is_some_and(|p| p.is_ghost);
            let inst_param_ty = param_sig.map(|p| p.ty.subst(&call_targs, &[]));
            if !is_ghost
                && (matches!(inst_param_ty, Some(Ty::RawPtr { is_mut: true, .. }))
                    || matches!(
                        self.sema.expr_types.get(&arg_expr.id()),
                        Some(Ty::RawPtr { is_mut: true, .. })
                    ))
            {
                has_mut_raw_ptr_arg = true;
            }

            if let Some(p) = param_sig
                && !is_ghost
                && let Some(Ty::Ref {
                    is_mut: true,
                    inner,
                }) = &inst_param_ty
            {
                let place_expr = match arg_expr {
                    Expr::Unary {
                        op: UnaryOp::RefMut,
                        operand,
                        ..
                    } => operand.as_ref(),
                    other => other,
                };
                if let Some(place) = self.eval_place_lens(place_expr, ensures) {
                    if let Some(t) = &place.leaf_term {
                        pre_var_expr.insert(p.name, t.clone());
                        post_var_expr.insert(p.name, t.clone());
                    }
                    arg_inv_checks.push((p.name, (**inner).clone(), place.leaf_term.clone()));
                    mut_arg_info.push((i, MutArgTarget::Lens(place), (**inner).clone()));
                } else {
                    let t_opt = self.gen_expr(arg_expr, ensures);
                    if let Some(t) = &t_opt {
                        pre_var_expr.insert(p.name, t.clone());
                        post_var_expr.insert(p.name, t.clone());
                    }
                    arg_inv_checks.push((p.name, (**inner).clone(), t_opt));
                    mut_arg_info.push((
                        i,
                        MutArgTarget::Fallback(extract_mut_arg_root_var(arg_expr)),
                        (**inner).clone(),
                    ));
                }
                continue;
            }

            let mut arg_term = if is_ghost {
                self.translate_term(arg_expr, None, false)
            } else {
                self.gen_expr(arg_expr, ensures)
            };
            if arg_term.is_none() && inst_param_ty == Some(Ty::Unit) {
                arg_term = Some("()".into());
            }

            if let Some(p) = param_sig {
                if let Some(ref ity) = inst_param_ty {
                    arg_inv_checks.push((p.name, ity.clone(), arg_term.clone()));
                }
                if let Some(t) = arg_term {
                    pre_var_expr.insert(p.name, t.clone());
                    post_var_expr.insert(p.name, t);
                }
            }
        }

        // 2a. Pre-call representation invariant checks on every argument.
        for (p_name, ity, term) in &arg_inv_checks {
            let pname = self.interner.resolve(*p_name);
            self.check_type_invariants(
                ity,
                term.as_deref(),
                format!("type invariant of argument `{pname}` for call to `{callee_name}`"),
                call_span,
            );
        }

        // 2b. Check every `requires` clause of the trait method (and `decreases` if concrete same-SCC).
        {
            let pre_env = TranslateEnv {
                var_expr: &pre_var_expr,
                old_expr: &pre_var_expr,
                result_term: None,
                type_subst: &call_targs,
                const_subst: &[],
                active_type_params: &trait_type_params,
                active_const_params: &[],
            };
            for clause in &tm_decl.contracts {
                if let ContractClause::Requires { expr, .. } = clause {
                    if let Some(goal) = self.translate_prop_in(expr, &pre_env) {
                        self.push_vc(
                            VcKind::CallPrecondition,
                            format!("precondition of `{callee_name}`"),
                            call_span,
                            goal,
                        );
                    } else {
                        self.push_unsupported(
                            VcKind::CallPrecondition,
                            format!("precondition of `{callee_name}`"),
                            call_span,
                            format!(
                                "cannot translate `requires` clause of `{callee_name}` at call site"
                            ),
                        );
                    }
                }
            }

            if let Some(self_ty) = call_targs.first()
                && let Some(ResolvedTraitImpl::Concrete { impl_id, .. }) = self
                    .sema
                    .symbols
                    .resolve_trait_impl_in_bounds(self_ty, tid, &self.current_type_params)
                && let Some(target_fid) = self.sema.symbols.trait_impls[impl_id.0 as usize]
                    .methods
                    .get(midx as usize)
                    .copied()
                    .flatten()
            {
                let target_idx = target_fid.0 as usize;
                let same_scc = self.current_fn_idx.is_some_and(|caller_idx| {
                    matches!(
                        (
                            self.runtime_scc_of.get(&caller_idx),
                            self.runtime_scc_of.get(&target_idx)
                        ),
                        (Some(&c_scc), Some(&t_scc)) if c_scc == t_scc
                    )
                });
                if same_scc && let Some(caller_d0_opt) = self.current_fn_decreases.clone() {
                    let callee_dec_expr = tm_decl.contracts.iter().find_map(|c| match c {
                        ContractClause::Decreases { expr, .. } => Some(expr),
                        _ => None,
                    });
                    let callee_d1_opt =
                        callee_dec_expr.and_then(|e| self.translate_term_in(e, &pre_env, false));
                    match (caller_d0_opt.as_deref(), callee_d1_opt) {
                        (Some(d0), Some(d1)) => {
                            self.push_vc(
                                VcKind::CallDecreasesNonNeg,
                                format!(
                                    "termination measure of `{}` is non-negative",
                                    self.fn_name
                                ),
                                call_span,
                                format!("(0 <= ({d0}))"),
                            );
                            self.push_vc(
                                VcKind::CallDecreasesStrict,
                                format!(
                                    "termination measure strictly decreases on call to `{callee_name}`"
                                ),
                                call_span,
                                format!("(({d1}) < ({d0}))"),
                            );
                        }
                        _ => {
                            self.push_unsupported(
                                VcKind::CallDecreasesStrict,
                                format!("termination measure on recursive call to `{callee_name}`"),
                                call_span,
                                format!(
                                    "cannot translate `decreases` measure for recursive call to `{callee_name}`"
                                ),
                            );
                        }
                    }
                }
            }
        }

        // 3. If any raw `*mut` pointer was passed, havoc all mutable locals & `&mut` params.
        if has_mut_raw_ptr_arg {
            self.havoc_all_mut_vars();
        }

        // Havoc every `&mut` argument to a fresh post-call Lean binder, assume its type invariant,
        //    and write back through its place lens.
        for (param_idx, target, inner_ty) in mut_arg_info {
            let param_name = tm_sig.params[param_idx].name;
            let pre_term = pre_var_expr.get(&param_name).cloned();
            let prefix = match &target {
                MutArgTarget::Lens(place) => self.interner.resolve(place.root_sym),
                MutArgTarget::Fallback(Some(sym)) => self.interner.resolve(*sym),
                MutArgTarget::Fallback(None) => self.interner.resolve(param_name),
            };
            if let Some(post_binder) = self.fresh_bounded_binder(prefix, &inner_ty) {
                self.assume_type_invariants(
                    &inner_ty,
                    Some(&post_binder),
                    format!(
                        "post-call type invariant of `{}` from `{callee_name}`",
                        self.interner.resolve(param_name)
                    ),
                    call_span,
                );
                if is_seq_like(&inner_ty)
                    && let Some(pre_t) = &pre_term
                {
                    self.hyps
                        .push(format!("(({post_binder}).len = ({pre_t}).len)"));
                }
                match target {
                    MutArgTarget::Lens(place) => {
                        if place.steps.is_empty()
                            && self.var_types.get(&place.root_sym) == Some(&inner_ty)
                        {
                            self.var_expr.insert(place.root_sym, post_binder.clone());
                        } else {
                            self.commit_place_update(&place, Some(post_binder.clone()));
                        }
                    }
                    MutArgTarget::Fallback(Some(root_sym)) => {
                        self.havoc_var(root_sym);
                    }
                    MutArgTarget::Fallback(None) => {}
                }
                post_var_expr.insert(param_name, post_binder);
            } else {
                self.assume_type_invariants(
                    &inner_ty,
                    None,
                    format!(
                        "post-call type invariant of `{}` from `{callee_name}`",
                        self.interner.resolve(param_name)
                    ),
                    call_span,
                );
                match target {
                    MutArgTarget::Lens(place) => {
                        self.commit_place_update(&place, None);
                    }
                    MutArgTarget::Fallback(Some(root_sym)) => {
                        self.havoc_var(root_sym);
                    }
                    MutArgTarget::Fallback(None) => {}
                }
            }
        }

        // 4. Bind the call return value to a fresh Lean binder (with return type bounds + invariants).
        let inst_ret_ty = tm_sig.ret.subst(&call_targs, &[]);
        let ret_term = if inst_ret_ty == Ty::Unit {
            Some("()".into())
        } else {
            self.fresh_bounded_binder(&format!("{callee_raw_name}_ret"), &inst_ret_ty)
        };
        self.assume_type_invariants(
            &inst_ret_ty,
            ret_term.as_deref(),
            format!("return value type invariant from `{callee_name}`"),
            call_span,
        );

        // 5. Inject trait method `ensures` clauses as post-call hypotheses.
        let mut ensures_hyps = Vec::new();
        {
            let post_env = TranslateEnv {
                var_expr: &post_var_expr,
                old_expr: &pre_var_expr,
                result_term: ret_term.as_deref(),
                type_subst: &call_targs,
                const_subst: &[],
                active_type_params: &trait_type_params,
                active_const_params: &[],
            };
            for clause in &tm_decl.contracts {
                if let ContractClause::Ensures { expr, .. } = clause
                    && let Some(prop) = self.translate_prop_in(expr, &post_env)
                {
                    ensures_hyps.push(prop);
                }
            }
        }
        self.hyps.extend(ensures_hyps);

        ret_term
    }

    pub(super) fn gen_extern_fn_call(
        &mut self,
        efid: ExternFnId,
        args: &[&Expr],
        call_span: Span,
        ensures: &[(&Expr, Span)],
    ) -> Option<String> {
        let callee_decl = self.extern_fn_decls[efid.0 as usize];
        let callee_sig = self.sema.symbols.extern_fns[efid.0 as usize].clone();
        let callee_raw_name = self.interner.resolve(callee_decl.name).to_string();
        let callee_name = self
            .sema
            .symbols
            .extern_fn_display_name(efid, self.interner);

        enum MutArgTarget {
            Lens(EvaluatedPlace),
            Fallback(Option<Symbol>),
        }

        // 1. Evaluate arguments left-to-right and capture pre-call terms.
        let mut pre_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut post_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut mut_arg_info: Vec<(usize, MutArgTarget, Ty)> = Vec::new();
        let mut arg_inv_checks: Vec<(Symbol, Ty, Option<String>)> = Vec::new();
        let mut has_mut_raw_ptr_arg = false;

        for (i, &arg_expr) in args.iter().enumerate() {
            let param_sig = callee_sig.params.get(i);
            let is_ghost = param_sig.is_some_and(|p| p.is_ghost);
            let param_ty = param_sig.map(|p| p.ty.clone());

            if !is_ghost
                && (matches!(param_ty, Some(Ty::RawPtr { is_mut: true, .. }))
                    || matches!(
                        self.sema.expr_types.get(&arg_expr.id()),
                        Some(Ty::RawPtr { is_mut: true, .. })
                    ))
            {
                has_mut_raw_ptr_arg = true;
            }

            if let Some(p) = param_sig
                && !is_ghost
                && let Some(Ty::Ref {
                    is_mut: true,
                    inner,
                }) = &param_ty
            {
                let place_expr = match arg_expr {
                    Expr::Unary {
                        op: UnaryOp::RefMut,
                        operand,
                        ..
                    } => operand.as_ref(),
                    other => other,
                };
                if let Some(place) = self.eval_place_lens(place_expr, ensures) {
                    if let Some(t) = &place.leaf_term {
                        pre_var_expr.insert(p.name, t.clone());
                        post_var_expr.insert(p.name, t.clone());
                    }
                    arg_inv_checks.push((p.name, (**inner).clone(), place.leaf_term.clone()));
                    mut_arg_info.push((i, MutArgTarget::Lens(place), (**inner).clone()));
                } else {
                    let t_opt = self.gen_expr(arg_expr, ensures);
                    if let Some(t) = &t_opt {
                        pre_var_expr.insert(p.name, t.clone());
                        post_var_expr.insert(p.name, t.clone());
                    }
                    arg_inv_checks.push((p.name, (**inner).clone(), t_opt));
                    mut_arg_info.push((
                        i,
                        MutArgTarget::Fallback(extract_mut_arg_root_var(arg_expr)),
                        (**inner).clone(),
                    ));
                }
                continue;
            }

            if matches!(param_ty, Some(Ty::RawPtr { .. })) {
                // Evaluate inner expressions (emitting any inner VCs) and intentionally omit
                // `pre_var_expr` / `post_var_expr` so no E0501 is emitted unless a contract
                // actually references this raw-pointer parameter.
                if !is_ghost {
                    let _ = self.gen_expr(arg_expr, ensures);
                }
                continue;
            }

            let mut arg_term = if is_ghost {
                self.translate_term(arg_expr, None, false)
            } else {
                self.gen_expr(arg_expr, ensures)
            };
            if arg_term.is_none() && param_ty == Some(Ty::Unit) {
                arg_term = Some("()".into());
            }

            if let Some(p) = param_sig {
                if let Some(ref pty) = param_ty {
                    arg_inv_checks.push((p.name, pty.clone(), arg_term.clone()));
                }
                if let Some(t) = arg_term {
                    pre_var_expr.insert(p.name, t.clone());
                    post_var_expr.insert(p.name, t);
                }
            }
        }

        // 2a. Pre-call representation invariant checks on arguments.
        for (p_name, ity, term) in &arg_inv_checks {
            let pname = self.interner.resolve(*p_name);
            self.check_type_invariants(
                ity,
                term.as_deref(),
                format!("type invariant of argument `{pname}` for call to extern `{callee_name}`"),
                call_span,
            );
        }

        // 2b. Check every `requires` clause on `ExternFnDecl` in the pre-call state.
        {
            let pre_env = TranslateEnv {
                var_expr: &pre_var_expr,
                old_expr: &pre_var_expr,
                result_term: None,
                type_subst: &[],
                const_subst: &[],
                active_type_params: &[],
                active_const_params: &[],
            };
            for clause in &callee_decl.contracts {
                if let ContractClause::Requires { expr, .. } = clause {
                    if let Some(goal) = self.translate_prop_in(expr, &pre_env) {
                        self.push_vc(
                            VcKind::CallPrecondition,
                            format!("precondition of extern `{callee_name}`"),
                            call_span,
                            goal,
                        );
                    } else {
                        self.push_unsupported(
                            VcKind::CallPrecondition,
                            format!("precondition of extern `{callee_name}`"),
                            call_span,
                            format!(
                                "cannot translate `requires` clause of extern `{callee_name}` at call site"
                            ),
                        );
                    }
                }
            }
        }

        // 3a. If ANY argument is a mutable raw pointer (`*mut T`), soundly havoc all mutable locals
        //     and `&mut` parameters of the current function.
        if has_mut_raw_ptr_arg {
            self.havoc_all_mut_vars();
        }

        // 3b. Havoc every `&mut` argument to a fresh post-call Lean binder, assume its type invariant,
        //     and write back through its place lens.
        for (param_idx, target, inner_ty) in mut_arg_info {
            let param_name = callee_sig.params[param_idx].name;
            let pre_term = pre_var_expr.get(&param_name).cloned();
            let prefix = match &target {
                MutArgTarget::Lens(place) => self.interner.resolve(place.root_sym),
                MutArgTarget::Fallback(Some(sym)) => self.interner.resolve(*sym),
                MutArgTarget::Fallback(None) => self.interner.resolve(param_name),
            };
            if let Some(post_binder) = self.fresh_bounded_binder(prefix, &inner_ty) {
                self.assume_type_invariants(
                    &inner_ty,
                    Some(&post_binder),
                    format!(
                        "post-call type invariant of `{}` from extern `{callee_name}`",
                        self.interner.resolve(param_name)
                    ),
                    call_span,
                );
                if is_seq_like(&inner_ty)
                    && let Some(pre_t) = &pre_term
                {
                    self.hyps
                        .push(format!("(({post_binder}).len = ({pre_t}).len)"));
                }
                match target {
                    MutArgTarget::Lens(place) => {
                        if place.steps.is_empty()
                            && self.var_types.get(&place.root_sym) == Some(&inner_ty)
                        {
                            self.var_expr.insert(place.root_sym, post_binder.clone());
                        } else {
                            self.commit_place_update(&place, Some(post_binder.clone()));
                        }
                    }
                    MutArgTarget::Fallback(Some(root_sym)) => {
                        self.havoc_var(root_sym);
                    }
                    MutArgTarget::Fallback(None) => {}
                }
                post_var_expr.insert(param_name, post_binder);
            } else {
                self.assume_type_invariants(
                    &inner_ty,
                    None,
                    format!(
                        "post-call type invariant of `{}` from extern `{callee_name}`",
                        self.interner.resolve(param_name)
                    ),
                    call_span,
                );
                match target {
                    MutArgTarget::Lens(place) => {
                        self.commit_place_update(&place, None);
                    }
                    MutArgTarget::Fallback(Some(root_sym)) => {
                        self.havoc_var(root_sym);
                    }
                    MutArgTarget::Fallback(None) => {}
                }
            }
        }

        // 4. Bind the return value via `fresh_bounded_binder` + `assume_type_invariants`.
        let ret_term = if callee_sig.ret == Ty::Unit {
            Some("()".into())
        } else {
            self.fresh_bounded_binder(&format!("{callee_raw_name}_ret"), &callee_sig.ret)
        };
        self.assume_type_invariants(
            &callee_sig.ret,
            ret_term.as_deref(),
            format!("return value type invariant from extern `{callee_name}`"),
            call_span,
        );

        // 5. Translate every `ensures` clause on `ExternFnDecl` (never silently skipping untranslatable clauses).
        let mut ensures_hyps = Vec::new();
        let mut unsupported_ensures_count = 0usize;
        {
            let post_env = TranslateEnv {
                var_expr: &post_var_expr,
                old_expr: &pre_var_expr,
                result_term: ret_term.as_deref(),
                type_subst: &[],
                const_subst: &[],
                active_type_params: &[],
                active_const_params: &[],
            };
            for clause in &callee_decl.contracts {
                if let ContractClause::Ensures { expr, .. } = clause {
                    if let Some(prop) = self.translate_prop_in(expr, &post_env) {
                        ensures_hyps.push(prop);
                    } else {
                        unsupported_ensures_count += 1;
                    }
                }
            }
        }
        self.hyps.extend(ensures_hyps);
        for _ in 0..unsupported_ensures_count {
            self.push_unsupported(
                VcKind::Postcondition,
                format!("postcondition of extern `{callee_name}`"),
                call_span,
                format!("cannot translate `ensures` clause of extern `{callee_name}` at call site"),
            );
        }

        ret_term
    }
}
