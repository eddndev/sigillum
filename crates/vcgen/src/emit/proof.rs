use std::collections::{HashMap, HashSet};

use diagnostics::Span;
use parser::{Block, ContractClause, ElseBranch, Expr, ExprId, Stmt};
use sema::{ConstVal, DefId, SemaResult, TheoremId, Ty};

use super::adts::sanitize_lean_ident;
use super::match_vc::collect_pattern_bound_syms;
use super::{TranslateEnv, VcGen, VcKind, conjoin_props, unwrap_ref_ty};

impl<'a> VcGen<'a> {
    fn theorem_reaches(&self, start: TheoremId, target: TheoremId) -> bool {
        let mut visited = HashSet::new();
        let mut stack = vec![start];
        while let Some(cur) = stack.pop() {
            if cur == target {
                return true;
            }
            if !visited.insert(cur) {
                continue;
            }
            if let Some(callees) = self.theorem_deps.get(cur.0 as usize) {
                for &next in callees {
                    if !visited.contains(&next) {
                        stack.push(next);
                    }
                }
            }
        }
        false
    }

    // ========================================================================
    // Pass 3: `theorem` Proof Verification
    // ========================================================================

    pub(super) fn gen_theorem(&mut self, thm_idx: usize) {
        let decl = self.theorem_decls[thm_idx];
        let sig = self.sema.symbols.theorems[thm_idx].clone();

        self.fn_name = self.interner.resolve(decl.name).to_string();
        self.current_theorem_id = Some(TheoremId(thm_idx as u32));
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

        let mut param_unsupported = false;
        let mut param_inv_unsupported = false;
        for p in &sig.params {
            let pname = self.interner.resolve(p.name);
            let lean_var = sanitize_lean_ident(pname);
            self.var_types.insert(p.name, p.ty.clone());
            if let Some(lean_ty) = self.lean_type_for(&p.ty) {
                self.binders.push((lean_var.clone(), lean_ty));
                self.push_type_bounds(&p.ty, &lean_var);
                if !self.assume_type_invariants(
                    &p.ty,
                    Some(&lean_var),
                    format!("theorem `{}`", self.fn_name),
                    decl.span,
                ) {
                    param_inv_unsupported = true;
                }
                self.var_expr.insert(p.name, lean_var.clone());
                self.old_expr.insert(p.name, lean_var);
            } else {
                param_unsupported = true;
            }
        }

        if param_inv_unsupported {
            self.current_theorem_id = None;
            self.current_type_params.clear();
            self.current_const_params.clear();
            return;
        }

        if param_unsupported {
            self.push_unsupported(
                VcKind::Postcondition,
                format!("theorem `{}`", self.fn_name),
                decl.span,
                "theorem parameter uses a type outside the supported Lean 4 translation fragment",
            );
            self.current_theorem_id = None;
            self.current_type_params.clear();
            self.current_const_params.clear();
            return;
        }

        let mut ensures_clauses = Vec::new();
        for clause in &decl.contracts {
            match clause {
                ContractClause::Requires { expr, span } => {
                    if let Some(prop) = self.translate_prop(expr, None) {
                        self.hyps.push(prop);
                    } else {
                        self.push_unsupported(
                            VcKind::Postcondition,
                            format!("precondition of theorem `{}`", self.fn_name),
                            *span,
                            "theorem `requires` clause uses constructs outside the supported Lean 4 translation fragment",
                        );
                        self.current_theorem_id = None;
                        self.current_type_params.clear();
                        self.current_const_params.clear();
                        return;
                    }
                }
                ContractClause::Ensures { expr, span } => {
                    ensures_clauses.push((expr, *span));
                }
                _ => {}
            }
        }

        // Execute any proof steps in the theorem body.
        self.gen_proof_block(&decl.body);

        // Prove every `ensures` clause of the theorem.
        for &(expr, span) in &ensures_clauses {
            if let Some(goal) = self.translate_prop(expr, None) {
                self.push_vc(
                    VcKind::Postcondition,
                    format!("postcondition of theorem `{}`", self.fn_name),
                    span,
                    goal,
                );
            } else {
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("postcondition of theorem `{}`", self.fn_name),
                    span,
                    "theorem `ensures` clause uses constructs outside the supported Lean 4 translation fragment",
                );
            }
        }

        self.current_theorem_id = None;
        self.current_type_params.clear();
        self.current_const_params.clear();
    }

    pub(super) fn gen_proof_block(&mut self, block: &Block) {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Assert { expr, span } => {
                    if let Some(prop) = self.translate_prop(expr, None) {
                        self.push_vc(VcKind::Assert, "proof block assertion", *span, prop.clone());
                        self.hyps.push(prop);
                    } else {
                        self.push_unsupported(
                            VcKind::Assert,
                            "proof block assertion",
                            *span,
                            "proof assertion uses constructs outside the supported Lean 4 translation fragment",
                        );
                    }
                }
                Stmt::Assume { expr, .. } => {
                    if let Some(prop) = self.translate_prop(expr, None) {
                        self.hyps.push(prop);
                    }
                }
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
                Stmt::Expr { expr, .. } => {
                    self.gen_proof_expr(expr);
                }
                _ => {}
            }
        }
        if let Some(tail) = &block.tail {
            self.gen_proof_expr(tail);
        }
    }

    fn gen_proof_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Call {
                callee, args, span, ..
            } => {
                self.gen_proof_lemma_call(expr.id(), callee, args, *span);
            }
            Expr::Block { block, .. } | Expr::ProofBlock { block, .. } => {
                self.gen_proof_block(block);
            }
            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                let cond_prop = self.translate_prop(cond, None);
                let base_hyps_len = self.hyps.len();
                let saved_vars = self.var_expr.clone();

                if let Some(cp) = &cond_prop {
                    self.hyps.push(cp.clone());
                }
                let then_start = self.hyps.len();
                self.gen_proof_block(then_block);
                let then_new: Vec<String> = self.hyps.drain(then_start..).collect();
                self.hyps.truncate(base_hyps_len);

                self.var_expr = saved_vars.clone();
                if let Some(cp) = &cond_prop {
                    self.hyps.push(format!("(¬({cp}))"));
                }
                let else_start = self.hyps.len();
                match else_branch {
                    Some(ElseBranch::Block(b)) => self.gen_proof_block(b),
                    Some(ElseBranch::If(e)) => self.gen_proof_expr(e),
                    None => {}
                }
                let else_new: Vec<String> = self.hyps.drain(else_start..).collect();
                self.hyps.truncate(base_hyps_len);
                self.var_expr = saved_vars;

                if let Some(cp) = &cond_prop {
                    for h in then_new {
                        self.hyps.push(format!("(({cp}) → ({h}))"));
                    }
                    for h in else_new {
                        self.hyps.push(format!("((¬({cp})) → ({h}))"));
                    }
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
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

                let saved_vars = self.var_expr.clone();
                let saved_var_types = self.var_types.clone();

                let mut prior_neg_conds: Vec<String> = Vec::new();
                let mut lifted_arms: Vec<(String, Vec<String>)> = Vec::new();

                for arm in arms {
                    let arm_binders_len = self.binders.len();
                    let pre_wit_hyps_len = self.hyps.len();

                    self.var_expr = saved_vars.clone();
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
                        }
                    } else {
                        let mut pat_syms = Vec::new();
                        collect_pattern_bound_syms(&arm.pat, &mut pat_syms);
                        for sym in pat_syms {
                            self.var_expr.remove(&sym);
                        }
                    }

                    let arm_start = self.hyps.len();
                    self.gen_proof_expr(&arm.body);
                    let arm_new: Vec<String> = self.hyps.drain(arm_start..).collect();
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
                        lifted_arms.push((eff_cond, arm_new));
                    }
                }

                self.var_expr = saved_vars;
                self.var_types = saved_var_types;

                if scrut_supported {
                    for (eff_cond, arm_new) in lifted_arms {
                        for h in arm_new {
                            self.hyps.push(format!("(({eff_cond}) → ({h}))"));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn gen_proof_lemma_call(
        &mut self,
        call_id: ExprId,
        callee: &Expr,
        args: &[Expr],
        call_span: Span,
    ) {
        let (lemma_name, type_params, const_params, params, contracts) =
            match self.sema.expr_defs.get(&callee.id()) {
                Some(&DefId::Theorem(tid)) => {
                    let decl = self.theorem_decls[tid.0 as usize];
                    let sig = &self.sema.symbols.theorems[tid.0 as usize];
                    let name = self.interner.resolve(decl.name).to_string();
                    // Anti-circularity: same-module theorems must be strictly earlier;
                    // cross-module theorems are allowed unless they form a proof cycle.
                    if let Some(cur_tid) = self.current_theorem_id {
                        let caller_mod = self.sema.symbols.theorems[cur_tid.0 as usize].module;
                        let forbidden = if sig.module == caller_mod {
                            tid.0 >= cur_tid.0
                        } else {
                            tid == cur_tid || self.theorem_reaches(tid, cur_tid)
                        };
                        if forbidden {
                            self.push_unsupported(
                            VcKind::CallPrecondition,
                            format!("lemma call `{name}` in theorem `{}`", self.fn_name),
                            call_span,
                            format!(
                                "circular or forward theorem invocation: `{}` cannot call `{name}`",
                                self.fn_name
                            ),
                        );
                            return;
                        }
                    }
                    let params: Vec<_> =
                        sig.params.iter().map(|p| (p.name, p.ty.clone())).collect();
                    (
                        name,
                        sig.type_params.clone(),
                        sig.const_params.clone(),
                        params,
                        &decl.contracts,
                    )
                }
                Some(&DefId::Axiom(aid)) => {
                    let decl = self.axiom_decls[aid.0 as usize];
                    let sig = &self.sema.symbols.axioms[aid.0 as usize];
                    let name = self.interner.resolve(decl.name).to_string();
                    if !self.translated_axioms.contains(&aid) {
                        self.push_unsupported(
                            VcKind::CallPrecondition,
                            format!("axiom call `{name}`"),
                            call_span,
                            format!("axiom `{name}` could not be translated into Lean 4"),
                        );
                        return;
                    }
                    let params: Vec<_> =
                        sig.params.iter().map(|p| (p.name, p.ty.clone())).collect();
                    (
                        name,
                        sig.type_params.clone(),
                        sig.const_params.clone(),
                        params,
                        &decl.contracts,
                    )
                }
                _ => return,
            };

        let call_targs: Vec<Ty> = self
            .sema
            .expr_type_args
            .get(&call_id)
            .or_else(|| self.sema.expr_type_args.get(&callee.id()))
            .cloned()
            .unwrap_or_default();
        let call_cargs: Vec<ConstVal> = self
            .sema
            .expr_const_args
            .get(&call_id)
            .or_else(|| self.sema.expr_const_args.get(&callee.id()))
            .cloned()
            .unwrap_or_default();

        let mut arg_var_expr = HashMap::new();
        for ((p_name, p_ty), a) in params.iter().zip(args.iter()) {
            let inst_p_ty = p_ty.subst(&call_targs, &call_cargs);
            let mut translated = if inst_p_ty == Ty::Prop {
                self.translate_prop(a, None)
            } else {
                self.translate_term(a, None, false)
            };
            if translated.is_none() && inst_p_ty == Ty::Unit {
                translated = Some("()".into());
            }
            let pname = self.interner.resolve(*p_name);
            self.check_type_invariants(
                &inst_p_ty,
                translated.as_deref(),
                format!("type invariant of argument `{pname}` for lemma `{lemma_name}`"),
                call_span,
            );
            if let Some(t) = translated {
                arg_var_expr.insert(*p_name, t);
            }
        }

        let mut ensures_hyps = Vec::new();
        {
            let env = TranslateEnv {
                var_expr: &arg_var_expr,
                old_expr: &arg_var_expr,
                result_term: None,
                type_subst: &call_targs,
                const_subst: &call_cargs,
                active_type_params: &type_params,
                active_const_params: &const_params,
            };
            for clause in contracts {
                match clause {
                    ContractClause::Requires { expr, .. } => {
                        if let Some(goal) = self.translate_prop_in(expr, &env) {
                            self.push_vc(
                                VcKind::CallPrecondition,
                                format!("precondition of lemma `{lemma_name}`"),
                                call_span,
                                goal,
                            );
                        } else {
                            self.push_unsupported(
                                VcKind::CallPrecondition,
                                format!("precondition of lemma `{lemma_name}`"),
                                call_span,
                                format!(
                                    "cannot translate `requires` clause of lemma `{lemma_name}`"
                                ),
                            );
                        }
                    }
                    ContractClause::Ensures { expr, .. } => {
                        if let Some(prop) = self.translate_prop_in(expr, &env) {
                            ensures_hyps.push(prop);
                        }
                    }
                    _ => {}
                }
            }
        }
        self.hyps.extend(ensures_hyps);
    }
}

pub(super) fn collect_theorem_calls_in_block(
    block: &Block,
    sema: &SemaResult,
    out: &mut Vec<TheoremId>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Expr { expr, .. } => collect_theorem_calls_in_expr(expr, sema, out),
            Stmt::Let { value, .. } => collect_theorem_calls_in_expr(value, sema, out),
            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } => {
                collect_theorem_calls_in_expr(expr, sema, out);
            }
            Stmt::Return { value: Some(v), .. } => collect_theorem_calls_in_expr(v, sema, out),
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_theorem_calls_in_expr(tail, sema, out);
    }
}

fn collect_theorem_calls_in_expr(expr: &Expr, sema: &SemaResult, out: &mut Vec<TheoremId>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Some(&DefId::Theorem(tid)) = sema.expr_defs.get(&callee.id())
                && !out.contains(&tid)
            {
                out.push(tid);
            }
            collect_theorem_calls_in_expr(callee, sema, out);
            for a in args {
                collect_theorem_calls_in_expr(a, sema, out);
            }
        }
        Expr::Block { block, .. }
        | Expr::ProofBlock { block, .. }
        | Expr::UnsafeBlock { block, .. } => collect_theorem_calls_in_block(block, sema, out),
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_theorem_calls_in_expr(cond, sema, out);
            collect_theorem_calls_in_block(then_block, sema, out);
            match else_branch {
                Some(ElseBranch::Block(b)) => collect_theorem_calls_in_block(b, sema, out),
                Some(ElseBranch::If(e)) => collect_theorem_calls_in_expr(e, sema, out),
                None => {}
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_theorem_calls_in_expr(scrutinee, sema, out);
            for arm in arms {
                collect_theorem_calls_in_expr(&arm.body, sema, out);
            }
        }
        _ => {}
    }
}
