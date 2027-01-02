use std::collections::HashMap;

use diagnostics::Span;
use lexer::Symbol;
use parser::{ContractClause, Expr, ExprId, UnaryOp};
use sema::{DefId, Ty};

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

        let callee_decl = self.fn_decls[fn_idx];
        let callee_sig = self.sema.symbols.fns[fn_idx].clone();
        let callee_name = self.interner.resolve(callee_decl.name).to_string();
        let call_targs: Vec<Ty> = self
            .sema
            .expr_type_args
            .get(&call_id)
            .or_else(|| self.sema.expr_type_args.get(&callee.id()))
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

        for (i, arg_expr) in args.iter().enumerate() {
            let param_sig = callee_sig.params.get(i);
            let is_ghost = param_sig.is_some_and(|p| p.is_ghost);
            let inst_param_ty = param_sig.map(|p| p.ty.subst(&call_targs, &[]));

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
                    mut_arg_info.push((i, MutArgTarget::Lens(place), (**inner).clone()));
                } else {
                    if let Some(t) = self.gen_expr(arg_expr, ensures) {
                        pre_var_expr.insert(p.name, t.clone());
                        post_var_expr.insert(p.name, t);
                    }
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

            if let Some(p) = param_sig
                && let Some(t) = arg_term
            {
                pre_var_expr.insert(p.name, t.clone());
                post_var_expr.insert(p.name, t);
            }
        }

        // 2. Check every `requires` clause of the callee (and `decreases` if recursive) at this call site.
        {
            let pre_env = TranslateEnv {
                var_expr: &pre_var_expr,
                old_expr: &pre_var_expr,
                result_term: None,
                type_subst: &call_targs,
                active_type_params: &callee_sig.type_params,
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

        // 3. Havoc every `&mut` argument to a fresh post-call Lean binder and write back
        //    through its place lens (framing untouched sibling fields, or havocing root for subslices).
        for (param_idx, target, inner_ty) in mut_arg_info {
            let param_name = callee_sig.params[param_idx].name;
            let pre_term = pre_var_expr.get(&param_name).cloned();
            let prefix = match &target {
                MutArgTarget::Lens(place) => self.interner.resolve(place.root_sym),
                MutArgTarget::Fallback(Some(sym)) => self.interner.resolve(*sym),
                MutArgTarget::Fallback(None) => self.interner.resolve(param_name),
            };
            if let Some(post_binder) = self.fresh_bounded_binder(prefix, &inner_ty) {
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

        // 4. Bind the call return value to a fresh Lean binder (with return type bounds).
        let inst_ret_ty = callee_sig.ret.subst(&call_targs, &[]);
        let ret_term = if inst_ret_ty == Ty::Unit {
            Some("()".into())
        } else {
            self.fresh_bounded_binder(&format!("{callee_name}_ret"), &inst_ret_ty)
        };

        // 5. Inject callee `ensures` clauses as post-call hypotheses (`old(*param)` -> pre, `*param` -> post, `result` -> ret).
        let mut ensures_hyps = Vec::new();
        {
            let post_env = TranslateEnv {
                var_expr: &post_var_expr,
                old_expr: &pre_var_expr,
                result_term: ret_term.as_deref(),
                type_subst: &call_targs,
                active_type_params: &callee_sig.type_params,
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
}
