use std::collections::HashMap;

use diagnostics::Span;
use lexer::Symbol;
use parser::{BinOp, Block, ContractClause, ElseBranch, Expr, Stmt, UnaryOp};
use sema::{ConstVal, DefId, FnId, IntWidth, SemaResult, Signedness, Ty, TypeParamDef};

use super::adts::{lean_field_name, sanitize_lean_ident, tuple_ctor_lean, tuple_proj_lean};
use super::lens::{
    ReborrowEntry, ReborrowTarget, extract_assigned_root_var, extract_mut_arg_root_var,
};
use super::match_vc::collect_pattern_bound_syms;
use super::{
    InheritedTraitEnsures, TranslateEnv, VcGen, VcKind, byte_string_lean_term, int_range_strings,
    is_seq_like, parse_int_lit_decimal,
};

impl<'a> VcGen<'a> {
    // ========================================================================
    // Pass 4: Runtime Function VC Generation
    // ========================================================================

    pub(super) fn gen_fn(&mut self, fn_idx: usize) {
        let f = self.fn_decls[fn_idx];
        self.fn_name = self
            .sema
            .symbols
            .fn_display_name(FnId(fn_idx as u32), self.interner);
        self.current_fn_idx = Some(fn_idx);
        self.current_fn_decreases = None;
        self.current_inherited_ensures = None;
        self.current_theorem_id = None;
        self.binders.clear();
        self.hyps.clear();
        self.var_expr.clear();
        self.var_types.clear();
        self.old_expr.clear();
        self.mut_vars.clear();
        self.reborrow_scopes.clear();
        self.loop_modified_stack.clear();
        self.fresh_counter = 0;

        let sig = self.sema.symbols.fns.get(fn_idx).cloned();
        self.current_type_params = sig
            .as_ref()
            .map(|s| s.type_params.clone())
            .unwrap_or_default();
        self.current_const_params = sig
            .as_ref()
            .map(|s| s.const_params.clone())
            .unwrap_or_default();

        if let Some(sig) = &sig {
            self.push_type_param_binders(&sig.type_params);
            self.push_const_param_binders(&sig.const_params);
            self.push_trait_bound_binders(&sig.type_params);
            for p in &sig.params {
                let pname = self.interner.resolve(p.name);
                let lean_var = sanitize_lean_ident(pname);
                let stored_ty = match &p.ty {
                    Ty::Ref { inner, .. } => (**inner).clone(),
                    other => other.clone(),
                };
                self.var_types.insert(p.name, stored_ty.clone());
                if !p.is_ghost && (p.is_mut || matches!(p.ty, Ty::Ref { is_mut: true, .. })) {
                    self.mut_vars.insert(p.name);
                }
                if let Some(lean_ty) = self.lean_type_for(&stored_ty)
                    && lean_ty != "Prop"
                    && !matches!(stored_ty, Ty::Unit | Ty::Never)
                {
                    self.binders.push((lean_var.clone(), lean_ty));
                    self.push_type_bounds(&stored_ty, &lean_var);
                    self.assume_type_invariants(
                        &stored_ty,
                        Some(&lean_var),
                        format!(
                            "type invariant of parameter `{pname}` of `{}`",
                            self.fn_name
                        ),
                        p.span,
                    );
                    self.var_expr.insert(p.name, lean_var.clone());
                    self.old_expr.insert(p.name, lean_var);
                } else {
                    self.assume_type_invariants(
                        &stored_ty,
                        None,
                        format!(
                            "type invariant of parameter `{pname}` of `{}`",
                            self.fn_name
                        ),
                        p.span,
                    );
                }
            }
        }

        // Inherit trait method `requires` (as entry assumptions) and `ensures` (as exit postconditions)
        // when this function implements a trait method.
        if let Some(sig) = &sig
            && let Some(&(impl_id, midx)) =
                self.sema.symbols.impl_method_info.get(&FnId(fn_idx as u32))
        {
            let imp = self.sema.symbols.trait_impls[impl_id.0 as usize].clone();
            let tid = imp.trait_id;
            let tdef = &self.sema.symbols.traits[tid.0 as usize];
            let tm_sig = &tdef.methods[midx as usize];
            let tr_decl = self.trait_decls[tid.0 as usize];
            if let Some(tm_decl) = tr_decl
                .methods
                .iter()
                .find(|m| m.span == tm_sig.span)
                .or_else(|| tr_decl.methods.get(midx as usize))
            {
                let param_map: Vec<(Symbol, Symbol)> = tm_sig
                    .params
                    .iter()
                    .zip(sig.params.iter())
                    .map(|(tp, ip)| (tp.name, ip.name))
                    .collect();

                let mut trait_vars = HashMap::new();
                for &(t_sym, i_sym) in &param_map {
                    if let Some(v) = self.var_expr.get(&i_sym) {
                        trait_vars.insert(t_sym, v.clone());
                    }
                }
                let self_sym = self
                    .interner
                    .lookup("Self")
                    .or_else(|| self.interner.lookup("self"))
                    .unwrap_or(tdef.name);
                let trait_self_tp = [TypeParamDef {
                    name: self_sym,
                    is_copy: false,
                    bounds: vec![tid],
                    span: tdef.span,
                }];
                let self_subst = [imp.target_ty.clone()];
                let mut inherited_reqs = Vec::new();
                {
                    let trait_env = TranslateEnv {
                        var_expr: &trait_vars,
                        old_expr: &trait_vars,
                        result_term: None,
                        type_subst: &self_subst,
                        const_subst: &[],
                        active_type_params: &trait_self_tp,
                        active_const_params: &[],
                    };
                    for clause in &tm_decl.contracts {
                        if let ContractClause::Requires { expr, .. } = clause
                            && let Some(prop) = self.translate_prop_in(expr, &trait_env)
                        {
                            inherited_reqs.push(prop);
                        }
                    }
                }
                self.hyps.extend(inherited_reqs);
                self.current_inherited_ensures = Some(InheritedTraitEnsures {
                    trait_id: tid,
                    method_idx: midx,
                    target_ty: imp.target_ty,
                    param_map,
                });
            }
        }

        // Inject `requires` clauses as assumptions and capture `decreases` entry snapshot.
        let mut ensures_clauses = Vec::new();
        let mut dec_clause = None;
        for clause in &f.contracts {
            match clause {
                ContractClause::Requires { expr, .. } => {
                    if let Some(prop) = self.translate_prop(expr, None) {
                        self.hyps.push(prop);
                    }
                }
                ContractClause::Ensures { expr, span } => {
                    ensures_clauses.push((expr, *span));
                }
                ContractClause::Decreases { expr, .. } => {
                    dec_clause = Some(expr);
                }
                _ => {}
            }
        }

        // Snapshot `decreases` measure BEFORE `gen_block` mutates any `mut` parameters.
        self.current_fn_decreases = dec_clause.map(|e| self.translate_term(e, None, false));

        // Walk body and verify every safety obligation and postcondition at return points.
        let ret_term = self.gen_block(&f.body, &ensures_clauses);

        // If function can fall through without returning via an explicit `return`, check invariants + `ensures`.
        if !block_always_returns(&f.body) {
            let exit_span = f.body.tail.as_ref().map(|e| e.span()).unwrap_or(f.span);
            self.emit_postconditions(&ensures_clauses, ret_term.as_deref(), exit_span);
        }

        self.current_fn_idx = None;
        self.current_fn_decreases = None;
        self.current_inherited_ensures = None;
        self.current_type_params.clear();
        self.current_const_params.clear();
        self.mut_vars.clear();
        self.loop_modified_stack.clear();
    }

    fn gen_byte_string_lit(&mut self, span: Span) -> String {
        let bytes = lexer::decode_byte_string_lit(self.sources.slice_span(span));
        let lit_term = byte_string_lean_term(&bytes);
        let bstr_var = self.fresh_name("bstr");
        self.binders.push((bstr_var.clone(), "(Seq Int)".into()));
        self.hyps.push(format!("({bstr_var} = ({lit_term}))"));
        self.hyps
            .push(format!("(Seq.elemsInRange ({bstr_var}) 0 255)"));
        bstr_var
    }

    fn emit_postconditions(
        &mut self,
        ensures: &[(&Expr, Span)],
        result_term: Option<&str>,
        exit_span: Span,
    ) {
        // Boundary #3: check representation invariants on return value AND every `&mut` parameter (including `&mut self`).
        if let Some(fn_idx) = self.current_fn_idx {
            let sig = self.sema.symbols.fns[fn_idx].clone();
            self.check_type_invariants(
                &sig.ret,
                result_term,
                format!(
                    "return value of `{}` satisfies type invariant",
                    self.fn_name
                ),
                exit_span,
            );
            for p in &sig.params {
                if !p.is_ghost
                    && let Ty::Ref {
                        is_mut: true,
                        inner,
                    } = &p.ty
                {
                    let cur_term = self.var_expr.get(&p.name).cloned();
                    let pname = self.interner.resolve(p.name);
                    self.check_type_invariants(
                        inner,
                        cur_term.as_deref(),
                        format!(
                            "mutable parameter `{pname}` of `{}` satisfies type invariant on exit",
                            self.fn_name
                        ),
                        exit_span,
                    );
                }
            }
        }

        for &(expr, span) in ensures {
            if let Some(goal) = self.translate_prop(expr, result_term) {
                self.push_vc(
                    VcKind::Postcondition,
                    format!("postcondition of `{}`", self.fn_name),
                    span,
                    goal,
                );
            } else {
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("postcondition of `{}`", self.fn_name),
                    span,
                    "postcondition expression uses constructs outside the supported Lean 4 translation fragment",
                );
            }
        }

        // Check inherited trait method `ensures` clauses (instantiated with `Self = imp.target_ty`
        // and remapped parameter names).
        if let Some(inherited) = self.current_inherited_ensures.clone() {
            let tid = inherited.trait_id;
            let midx = inherited.method_idx as usize;
            let tdef = &self.sema.symbols.traits[tid.0 as usize];
            let tm_sig = &tdef.methods[midx];
            let tr_decl = self.trait_decls[tid.0 as usize];
            if let Some(tm_decl) = tr_decl
                .methods
                .iter()
                .find(|m| m.span == tm_sig.span)
                .or_else(|| tr_decl.methods.get(midx))
            {
                let mut trait_vars = HashMap::new();
                let mut trait_old = HashMap::new();
                for &(t_sym, i_sym) in &inherited.param_map {
                    if let Some(v) = self.var_expr.get(&i_sym) {
                        trait_vars.insert(t_sym, v.clone());
                    }
                    if let Some(v) = self.old_expr.get(&i_sym) {
                        trait_old.insert(t_sym, v.clone());
                    }
                }
                let self_sym = self
                    .interner
                    .lookup("Self")
                    .or_else(|| self.interner.lookup("self"))
                    .unwrap_or(tdef.name);
                let trait_self_tp = [TypeParamDef {
                    name: self_sym,
                    is_copy: false,
                    bounds: vec![tid],
                    span: tdef.span,
                }];
                let self_subst = [inherited.target_ty.clone()];
                let mut goals: Vec<Option<String>> = Vec::new();
                {
                    let trait_env = TranslateEnv {
                        var_expr: &trait_vars,
                        old_expr: &trait_old,
                        result_term,
                        type_subst: &self_subst,
                        const_subst: &[],
                        active_type_params: &trait_self_tp,
                        active_const_params: &[],
                    };
                    for clause in &tm_decl.contracts {
                        if let ContractClause::Ensures { expr, .. } = clause {
                            goals.push(self.translate_prop_in(expr, &trait_env));
                        }
                    }
                }
                for goal_opt in goals {
                    if let Some(goal) = goal_opt {
                        self.push_vc(
                            VcKind::Postcondition,
                            format!("inherited trait postcondition of `{}`", self.fn_name),
                            exit_span,
                            goal,
                        );
                    } else {
                        self.push_unsupported(
                            VcKind::Postcondition,
                            format!("inherited trait postcondition of `{}`", self.fn_name),
                            exit_span,
                            "inherited trait postcondition uses constructs outside the supported Lean 4 translation fragment",
                        );
                    }
                }
            }
        }
    }

    fn gen_block(&mut self, block: &Block, ensures: &[(&Expr, Span)]) -> Option<String> {
        self.reborrow_scopes.push(Vec::new());
        for stmt in &block.stmts {
            self.gen_stmt(stmt, ensures);
        }
        let res = block
            .tail
            .as_deref()
            .and_then(|e| self.gen_expr(e, ensures));
        let scope = self.reborrow_scopes.pop().unwrap_or_default();
        if !scope.is_empty() && !block_always_returns(block) {
            self.flush_reborrow_entries(&scope);
        }
        res
    }

    fn gen_stmt(&mut self, stmt: &Stmt, ensures: &[(&Expr, Span)]) {
        match stmt {
            Stmt::Let {
                is_ghost,
                is_mut,
                name,
                value,
                span,
                ..
            } => {
                let ty = self
                    .sema
                    .locals
                    .iter()
                    .find(|l| l.name == *name && l.span == *span)
                    .map(|l| l.ty.clone())
                    .or_else(|| self.sema.expr_types.get(&value.id()).cloned())
                    .unwrap_or(Ty::Error);
                if *is_ghost {
                    if let Some(sym) = *name {
                        self.var_types.insert(sym, ty);
                        if let Some(term) = self.translate_term(value, None, false) {
                            self.var_expr.insert(sym, term);
                        }
                    }
                    return;
                }

                let mut pending_reborrow: Option<ReborrowEntry> = None;
                let val_term = if let (Some(sym), Ty::Ref { is_mut: true, .. }) = (*name, &ty) {
                    let place_expr = match value {
                        Expr::Unary {
                            op: UnaryOp::RefMut,
                            operand,
                            ..
                        } => operand.as_ref(),
                        other => other,
                    };
                    if let Some(place) = self.eval_place_lens(place_expr, ensures) {
                        let leaf = place.leaf_term.clone();
                        let entry = if place.exact {
                            ReborrowEntry {
                                local_sym: sym,
                                target: Some(ReborrowTarget {
                                    root_sym: place.root_sym,
                                    steps: place.steps,
                                }),
                                havoc_roots: vec![place.root_sym],
                            }
                        } else {
                            ReborrowEntry {
                                local_sym: sym,
                                target: None,
                                havoc_roots: vec![place.root_sym],
                            }
                        };
                        pending_reborrow = Some(entry);
                        leaf
                    } else {
                        let t = self.gen_expr(value, ensures);
                        if let Some(root) = extract_mut_arg_root_var(value) {
                            pending_reborrow = Some(ReborrowEntry {
                                local_sym: sym,
                                target: None,
                                havoc_roots: vec![root],
                            });
                        }
                        t
                    }
                } else {
                    self.gen_expr(value, ensures)
                };

                if let Some(sym) = *name {
                    let mut stored_ty = match &ty {
                        Ty::Ref { inner, .. } => (**inner).clone(),
                        other => other.clone(),
                    };
                    // `sema` assigns `Ty::Array(elem, 0)` to unannotated `[v; N]` literals;
                    // repair the stored length from the repeat count so we never assert `.len = 0`.
                    if let Expr::ArrayRepeat { count, .. } = value
                        && let Ty::Array(elem, sema::ConstVal::Value(0)) = stored_ty
                    {
                        stored_ty = match self.array_repeat_const_len(count) {
                            Some(n) => Ty::Array(elem, sema::ConstVal::Value(n)),
                            None => Ty::Slice(elem),
                        };
                    }
                    self.var_types.insert(sym, stored_ty.clone());
                    if *is_mut || matches!(ty, Ty::Ref { is_mut: true, .. }) {
                        self.mut_vars.insert(sym);
                    }

                    if let Some(lean_ty) = self.lean_type_for(&stored_ty)
                        && lean_ty != "Prop"
                        && !matches!(stored_ty, Ty::Unit | Ty::Never)
                    {
                        let lean_v = self.fresh_name(self.interner.resolve(sym));
                        self.binders.push((lean_v.clone(), lean_ty));
                        if let Some(t) = val_term {
                            self.hyps.push(format!("({lean_v} = ({t}))"));
                        }
                        self.push_type_bounds(&stored_ty, &lean_v);
                        self.var_expr.insert(sym, lean_v);
                    } else {
                        self.var_expr.remove(&sym);
                    }

                    if let Some(entry) = pending_reborrow
                        && let Some(scope) = self.reborrow_scopes.last_mut()
                    {
                        scope.push(entry);
                    }
                }
            }

            Stmt::Assert { expr, span } => {
                if let Some(prop) = self.translate_prop(expr, None) {
                    self.push_vc(VcKind::Assert, "assertion", *span, prop.clone());
                    self.hyps.push(prop);
                } else {
                    self.push_unsupported(
                        VcKind::Assert,
                        "assertion",
                        *span,
                        "assertion expression uses constructs outside the supported Lean 4 translation fragment",
                    );
                }
            }

            Stmt::Assume { expr, .. } => {
                if let Some(prop) = self.translate_prop(expr, None) {
                    self.hyps.push(prop);
                }
            }

            Stmt::Return { value, span } => {
                let ret_term = value.as_ref().and_then(|e| self.gen_expr(e, ensures));
                if !self.reborrow_scopes.is_empty() {
                    let active_scopes = self.reborrow_scopes.clone();
                    for scope in active_scopes.iter().rev() {
                        self.flush_reborrow_entries(scope);
                    }
                }
                self.emit_postconditions(ensures, ret_term.as_deref(), *span);
            }

            Stmt::Expr { expr, .. } => {
                let _ = self.gen_expr(expr, ensures);
            }

            Stmt::Break { span } | Stmt::Continue { span } => {
                if let Some(inv_syms) = self.loop_modified_stack.last().cloned() {
                    for sym in inv_syms {
                        if let Some(ty) = self.var_types.get(&sym).cloned() {
                            let cur_term = self.var_expr.get(&sym).cloned();
                            let vname = self.interner.resolve(sym);
                            self.check_type_invariants(
                                &ty,
                                cur_term.as_deref(),
                                format!("type invariant of `{vname}` holds on loop exit/continue"),
                                *span,
                            );
                        }
                    }
                }
            }

            Stmt::Error { .. } => {}
        }
    }

    /// Check all safety VCs inside an `Exec` expression and return its symbolic Lean term.
    pub(super) fn gen_expr(&mut self, expr: &Expr, ensures: &[(&Expr, Span)]) -> Option<String> {
        let ty = self
            .sema
            .expr_types
            .get(&expr.id())
            .cloned()
            .unwrap_or(Ty::Error);

        match expr {
            Expr::IntLit { base, span, .. } => {
                Some(parse_int_lit_decimal(self.sources, *span, *base))
            }
            Expr::ByteLit { value, .. } => Some(value.to_string()),
            Expr::ByteStringLit { span, .. } => Some(self.gen_byte_string_lit(*span)),
            Expr::BoolLit { value, .. } => Some(if *value {
                "true".into()
            } else {
                "false".into()
            }),
            Expr::Unit { .. } => Some("()".into()),
            Expr::Path { id, segments, .. } => {
                if let Some(&DefId::ConstParam(idx)) = self.sema.expr_defs.get(id) {
                    let name = segments.first().copied().unwrap_or(Symbol(0));
                    self.const_val_lean_term(&ConstVal::Param { index: idx, name }, &[])
                } else if let Some(&DefId::Const(cid)) = self.sema.expr_defs.get(id) {
                    if let Some(cdecl) = self.const_decls.get(cid.0 as usize)
                        && let Expr::ByteStringLit { span: bspan, .. } = &cdecl.value
                    {
                        Some(self.gen_byte_string_lit(*bspan))
                    } else {
                        self.translate_const_term(cid)
                    }
                } else if let Some((eid, v_idx)) = self.resolve_variant_expr(expr) {
                    let targs = self.expr_type_args_for(expr, &[], &[]);
                    self.lean_variant_ctor_app(eid, v_idx, &targs, &[])
                } else if segments.len() == 1 {
                    if let Some(v) = self.var_expr.get(&segments[0]) {
                        Some(v.clone())
                    } else if ty == Ty::Unit {
                        Some("()".into())
                    } else {
                        None
                    }
                } else {
                    None
                }
            }

            Expr::Unary {
                op, operand, span, ..
            } => {
                let inner = self.gen_expr(operand, ensures);
                match op {
                    UnaryOp::Neg => {
                        if let Ty::Int(Signedness::Signed, _) = &ty {
                            if let Some(t) = &inner {
                                let neg_term = format!("(-({t}))");
                                if let Some(bounds) = self.int_bounds_prop(&ty, &neg_term) {
                                    self.push_vc(
                                        VcKind::ArithOverflow,
                                        "no overflow in signed negation",
                                        *span,
                                        bounds,
                                    );
                                }
                                return Some(neg_term);
                            } else {
                                self.push_unsupported(
                                    VcKind::ArithOverflow,
                                    "no overflow in signed negation",
                                    *span,
                                    "cannot translate negated operand into Lean 4 term",
                                );
                                return self.fresh_bounded_binder("neg", &ty);
                            }
                        }
                        inner.map(|t| format!("(-({t}))"))
                    }
                    UnaryOp::Not => {
                        if ty == Ty::Bool {
                            inner.map(|t| format!("(!({t}))"))
                        } else if ty.is_machine_int() {
                            self.fresh_bounded_binder("bitnot", &ty)
                        } else {
                            None
                        }
                    }
                    UnaryOp::Deref => {
                        let op_ty = self
                            .sema
                            .expr_types
                            .get(&operand.id())
                            .cloned()
                            .unwrap_or(Ty::Error);
                        if matches!(op_ty, Ty::RawPtr { .. }) {
                            let loaded = self.fresh_bounded_binder("raw_load", &ty);
                            self.assume_type_invariants(
                                &ty,
                                loaded.as_deref(),
                                "value loaded through raw pointer satisfies type invariant".into(),
                                *span,
                            );
                            loaded
                        } else {
                            inner
                        }
                    }
                    UnaryOp::Ref | UnaryOp::RefMut => inner,
                }
            }

            Expr::Binary {
                op, lhs, rhs, span, ..
            } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    let lt = self.gen_expr(lhs, ensures);
                    let saved_hyps_len = self.hyps.len();
                    if let Some(lp) = self.translate_prop(lhs, None) {
                        if *op == BinOp::And {
                            self.hyps.push(lp);
                        } else {
                            self.hyps.push(format!("(¬({lp}))"));
                        }
                    }
                    let rt = self.gen_expr(rhs, ensures);
                    self.hyps.truncate(saved_hyps_len);
                    return match (lt, rt) {
                        (Some(l), Some(r)) => {
                            let sym = if *op == BinOp::And { "&&" } else { "||" };
                            Some(format!("(({l}) {sym} ({r}))"))
                        }
                        _ => None,
                    };
                }

                let lt = self.gen_expr(lhs, ensures);
                let rt = self.gen_expr(rhs, ensures);

                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        let (op_sym, op_name) = match op {
                            BinOp::Add => ("+", "addition"),
                            BinOp::Sub => ("-", "subtraction"),
                            BinOp::Mul => ("*", "multiplication"),
                            _ => unreachable!(),
                        };
                        if let (Some(l), Some(r)) = (&lt, &rt) {
                            let res = format!("(({l}) {op_sym} ({r}))");
                            if let Some(bounds) = self.int_bounds_prop(&ty, &res) {
                                self.push_vc(
                                    VcKind::ArithOverflow,
                                    format!("no overflow in {op_name}"),
                                    *span,
                                    bounds,
                                );
                            }
                            Some(res)
                        } else if ty.is_machine_int() {
                            self.push_unsupported(
                                VcKind::ArithOverflow,
                                format!("no overflow in {op_name}"),
                                *span,
                                format!("cannot translate operand of `{op_name}` into Lean 4 term"),
                            );
                            self.fresh_bounded_binder("arith", &ty)
                        } else {
                            None
                        }
                    }
                    BinOp::Div | BinOp::Rem => {
                        if let (Some(l), Some(r)) = (&lt, &rt) {
                            if let Ty::Int(sign, width) = &ty {
                                let goal = match sign {
                                    Signedness::Unsigned => format!("(({r}) ≠ 0)"),
                                    Signedness::Signed => {
                                        let (min_s, _) = int_range_strings(
                                            Signedness::Signed,
                                            *width,
                                            self.ptr_width,
                                        );
                                        format!("(({r}) ≠ 0 ∧ ¬(({l}) = {min_s} ∧ ({r}) = -1))")
                                    }
                                };
                                self.push_vc(
                                    VcKind::DivByZero,
                                    "divisor is non-zero and division does not overflow",
                                    *span,
                                    goal,
                                );
                            }
                            let fn_name = if *op == BinOp::Div {
                                "Int.tdiv"
                            } else {
                                "Int.tmod"
                            };
                            let tdiv_term = format!("({fn_name} ({l}) ({r}))");
                            if matches!(ty, Ty::Int(Signedness::Unsigned, _)) {
                                let ediv_op = if *op == BinOp::Div { "/" } else { "%" };
                                if let Some(fresh) = self.fresh_bounded_binder("udiv", &ty) {
                                    self.hyps.push(format!("({fresh} = ({tdiv_term}))"));
                                    self.hyps
                                        .push(format!("({fresh} = (({l}) {ediv_op} ({r})))"));
                                    return Some(fresh);
                                }
                            }
                            Some(tdiv_term)
                        } else if ty.is_machine_int() {
                            self.push_unsupported(
                                VcKind::DivByZero,
                                "divisor is non-zero and division does not overflow",
                                *span,
                                "cannot translate division/remainder operand into Lean 4 term",
                            );
                            self.fresh_bounded_binder("div", &ty)
                        } else {
                            None
                        }
                    }
                    BinOp::Shl | BinOp::Shr => {
                        if let Ty::Int(_, width) = &ty {
                            let bits = width.bytes(self.ptr_width) * 8;
                            if let Some(r) = &rt {
                                self.push_vc(
                                    VcKind::ShiftBounds,
                                    format!("shift amount within 0..{bits}"),
                                    *span,
                                    format!("(0 <= ({r}) ∧ ({r}) < {bits})"),
                                );
                            } else {
                                self.push_unsupported(
                                    VcKind::ShiftBounds,
                                    format!("shift amount within 0..{bits}"),
                                    *span,
                                    "cannot translate shift amount into Lean 4 term",
                                );
                            }
                            self.fresh_bounded_binder("shift", &ty)
                        } else {
                            None
                        }
                    }
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                        if ty.is_machine_int() {
                            self.fresh_bounded_binder("bitop", &ty)
                        } else {
                            None
                        }
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        if let (Some(l), Some(r)) = (&lt, &rt) {
                            let sym = match op {
                                BinOp::Eq => "=",
                                BinOp::Ne => "≠",
                                BinOp::Lt => "<",
                                BinOp::Le => "<=",
                                BinOp::Gt => ">",
                                BinOp::Ge => ">=",
                                _ => unreachable!(),
                            };
                            Some(format!("(if (({l}) {sym} ({r})) then true else false)"))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }

            Expr::Cast {
                expr: inner, span, ..
            } => {
                let src_term = self.gen_expr(inner, ensures);
                let src_ty = self
                    .sema
                    .expr_types
                    .get(&inner.id())
                    .cloned()
                    .unwrap_or(Ty::Error);
                if matches!(ty, Ty::RawPtr { .. }) {
                    return None;
                }
                if ty.is_machine_int() {
                    if src_ty == Ty::Bool {
                        let fresh = self.fresh_name("bool_cast");
                        self.binders.push((fresh.clone(), "Int".into()));
                        self.hyps.push(format!("(0 <= ({fresh}) ∧ ({fresh}) <= 1)"));
                        if let Some(bt) = src_term {
                            self.hyps
                                .push(format!("({fresh} = (if (({bt}) = true) then 1 else 0))"));
                        }
                        return Some(fresh);
                    }
                    if matches!(src_ty, Ty::RawPtr { .. })
                        && matches!(ty, Ty::Int(_, IntWidth::Ptr))
                    {
                        return self.fresh_bounded_binder("ptr_addr", &ty);
                    }
                    if let Some(t) = &src_term {
                        if let Some(bounds) = self.int_bounds_prop(&ty, t) {
                            self.push_vc(
                                VcKind::CastRange,
                                "checked numeric cast within target range",
                                *span,
                                bounds,
                            );
                        }
                        return src_term;
                    } else {
                        self.push_unsupported(
                            VcKind::CastRange,
                            "checked numeric cast within target range",
                            *span,
                            "cannot translate cast source expression into Lean 4 term",
                        );
                        return self.fresh_bounded_binder("cast", &ty);
                    }
                }
                src_term
            }

            Expr::Index {
                target,
                index,
                span,
                ..
            } => {
                if let Expr::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } = index.as_ref()
                {
                    let seq_term = self.gen_expr(target, ensures);
                    let lo_term = match start {
                        Some(s) => self.gen_expr(s, ensures),
                        None => Some("0".into()),
                    };
                    let hi_term = match end {
                        Some(e) => self.gen_expr(e, ensures).map(|e_t| {
                            if *inclusive {
                                format!("(({e_t}) + 1)")
                            } else {
                                e_t
                            }
                        }),
                        None => seq_term.as_ref().map(|seq_t| format!("({seq_t}).len")),
                    };
                    if let (Some(seq_t), Some(lo_t), Some(hi_t)) = (seq_term, lo_term, hi_term) {
                        self.push_vc(
                            VcKind::SliceBounds,
                            "sub-slice range within slice/array bounds",
                            *span,
                            format!(
                                "(0 <= ({lo_t}) ∧ ({lo_t}) <= ({hi_t}) ∧ ({hi_t}) <= ({seq_t}).len)"
                            ),
                        );
                        if let Some(fresh) = self.fresh_bounded_binder("subslice", &ty) {
                            self.hyps.push(format!(
                                "({fresh} = (Seq.subslice ({seq_t}) ({lo_t}) ({hi_t})))"
                            ));
                            return Some(fresh);
                        }
                        return None;
                    } else {
                        self.push_unsupported(
                            VcKind::SliceBounds,
                            "sub-slice range within slice/array bounds",
                            *span,
                            "cannot translate slice/array or sub-slice bounds into Lean 4 term",
                        );
                        return self.fresh_bounded_binder("subslice", &ty);
                    }
                }
                let seq_term = self.gen_expr(target, ensures);
                let idx_term = self.gen_expr(index, ensures);
                if let (Some(seq_t), Some(idx_t)) = (&seq_term, &idx_term) {
                    self.push_vc(
                        VcKind::SliceBounds,
                        "index within slice/array bounds (erased bounds check)",
                        *span,
                        format!("(0 <= ({idx_t}) ∧ ({idx_t}) < ({seq_t}).len)"),
                    );
                    if let Some(fresh) = self.fresh_bounded_binder("idx_val", &ty) {
                        self.hyps
                            .push(format!("({fresh} = (Seq.get ({seq_t}) ({idx_t})))"));
                        return Some(fresh);
                    }
                    None
                } else {
                    self.push_unsupported(
                        VcKind::SliceBounds,
                        "index within slice/array bounds (erased bounds check)",
                        *span,
                        "cannot translate slice/array or index into Lean 4 term",
                    );
                    self.fresh_bounded_binder("idx_val", &ty)
                }
            }

            Expr::MethodCall {
                id,
                receiver,
                method,
                args,
                span,
                ..
            } => {
                if let Some(&DefId::Fn(fid)) = self.sema.expr_defs.get(id) {
                    let mut arg_refs = Vec::with_capacity(1 + args.len());
                    arg_refs.push(receiver.as_ref());
                    arg_refs.extend(args.iter());
                    return self.gen_fn_call(*id, None, fid.0 as usize, &arg_refs, *span, ensures);
                }
                if let Some(&DefId::TraitMethod(tid, midx)) = self.sema.expr_defs.get(id) {
                    let mut arg_refs = Vec::with_capacity(1 + args.len());
                    arg_refs.push(receiver.as_ref());
                    arg_refs.extend(args.iter());
                    return self.gen_trait_call(*id, None, tid, midx, &arg_refs, *span, ensures);
                }
                let m = self.interner.resolve(*method);
                if m == "len" && args.is_empty() {
                    if let Some(seq_t) = self.gen_expr(receiver, ensures) {
                        return Some(format!("({seq_t}).len"));
                    }
                    return self.target_len_term(receiver);
                }
                let recv_term = self.gen_expr(receiver, ensures);
                for a in args {
                    let _ = self.gen_expr(a, ensures);
                }
                if m == "as_nat" && args.is_empty() {
                    return recv_term;
                }
                if matches!(m, "as_ptr" | "as_mut_ptr" | "add") && matches!(ty, Ty::RawPtr { .. }) {
                    // Raw pointer value — receiver and offset VCs were already emitted above.
                    return None;
                }
                if matches!(
                    m,
                    "wrapping_add"
                        | "wrapping_sub"
                        | "wrapping_mul"
                        | "saturating_add"
                        | "saturating_sub"
                ) && ty.is_machine_int()
                {
                    return self.fresh_bounded_binder(m, &ty);
                }
                None
            }

            Expr::Assign {
                op,
                target,
                value,
                span,
                ..
            } => {
                self.gen_assign(*op, target, value, *span, ensures);
                None
            }

            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => self.gen_if(cond, then_block, else_branch.as_ref(), &ty, ensures),

            Expr::Match {
                scrutinee, arms, ..
            } => self.gen_match(scrutinee, arms, &ty, ensures),

            Expr::While {
                cond,
                contracts,
                body,
                span,
                ..
            } => {
                self.gen_while(cond, contracts, body, *span, ensures);
                None
            }

            Expr::Loop {
                contracts,
                body,
                span,
                ..
            } => {
                self.gen_loop(contracts, body, *span, ensures);
                None
            }

            Expr::ProofBlock { block, .. } => {
                self.gen_proof_block(block);
                None
            }

            Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => {
                self.gen_block(block, ensures)
            }

            Expr::Call {
                callee, args, span, ..
            } => {
                if let Some((eid, v_idx)) = self.resolve_variant_call(expr, callee) {
                    let mut arg_terms = Vec::with_capacity(args.len());
                    let mut all_some = true;
                    for a in args {
                        match self.gen_expr(a, ensures) {
                            Some(t) => arg_terms.push(t),
                            None => all_some = false,
                        }
                    }
                    if !all_some {
                        return None;
                    }
                    let mut targs = self.expr_type_args_for(expr, &[], &[]);
                    if targs.is_empty() {
                        targs = self.expr_type_args_for(callee, &[], &[]);
                    }
                    self.lean_variant_ctor_app(eid, v_idx, &targs, &arg_terms)
                } else {
                    self.gen_call(expr.id(), callee, args, *span, ensures)
                }
            }

            Expr::Tuple { elems, .. } => {
                let mut elem_terms = Vec::with_capacity(elems.len());
                let mut all_some = true;
                for e in elems {
                    match self.gen_expr(e, ensures) {
                        Some(t) => elem_terms.push(t),
                        None => all_some = false,
                    }
                }
                if all_some {
                    Some(tuple_ctor_lean(&elem_terms))
                } else {
                    None
                }
            }

            Expr::TupleIndex { target, index, .. } => {
                let t_term = self.gen_expr(target, ensures)?;
                let arity = self.expr_tuple_arity(target)?;
                if (*index as usize) >= arity {
                    return None;
                }
                Some(tuple_proj_lean(&t_term, *index as usize, arity))
            }

            Expr::Array { elems, .. } => {
                let mut elem_terms = Vec::with_capacity(elems.len());
                for e in elems {
                    elem_terms.push(self.gen_expr(e, ensures));
                }
                let elem_ty = match &ty {
                    Ty::Array(e, _) => e.as_ref().clone(),
                    _ => elems
                        .first()
                        .and_then(|e| self.sema.expr_types.get(&e.id()).cloned())
                        .unwrap_or(Ty::Error),
                };
                let lean_elem = self.lean_type_for(&elem_ty)?;
                if lean_elem == "Prop" {
                    return None;
                }
                let arr_var = self.fresh_name("arr");
                self.binders
                    .push((arr_var.clone(), format!("(Seq {lean_elem})")));
                self.hyps
                    .push(format!("(({arr_var}).len = {})", elems.len()));
                let mut bounds = Vec::new();
                self.collect_seq_elem_bounds(&elem_ty, &arr_var, 0, &mut bounds);
                self.hyps.extend(bounds);
                for (i, et) in elem_terms.into_iter().enumerate() {
                    if let Some(t) = et {
                        self.hyps
                            .push(format!("((Seq.get ({arr_var}) {i}) = ({t}))"));
                    }
                }
                Some(arr_var)
            }

            Expr::ArrayRepeat { value, count, .. } => {
                let val_term = self.gen_expr(value, ensures);
                let cnt_term = self.gen_expr(count, ensures);
                let elem_ty = match &ty {
                    Ty::Array(e, _) => e.as_ref().clone(),
                    _ => self
                        .sema
                        .expr_types
                        .get(&value.id())
                        .cloned()
                        .unwrap_or(Ty::Error),
                };
                let lean_elem = self.lean_type_for(&elem_ty)?;
                if lean_elem == "Prop" {
                    return None;
                }
                let arr_var = self.fresh_name("arr");
                self.binders
                    .push((arr_var.clone(), format!("(Seq {lean_elem})")));
                if let Some(cnt) = cnt_term {
                    self.hyps.push(format!("(({arr_var}).len = ({cnt}))"));
                }
                let mut bounds = Vec::new();
                self.collect_seq_elem_bounds(&elem_ty, &arr_var, 0, &mut bounds);
                self.hyps.extend(bounds);
                if let Some(val) = val_term {
                    self.hyps.push(format!(
                        "(∀ (k : Int), ((Seq.get ({arr_var}) k) = ({val})))"
                    ));
                }
                Some(arr_var)
            }

            Expr::StructLit {
                id, fields, span, ..
            } => {
                // Evaluate ALL field initializers in source order FIRST to preserve side effects & VCs.
                let mut evaled: Vec<(Symbol, Option<String>)> = Vec::with_capacity(fields.len());
                for f in fields {
                    let t = self.gen_expr(&f.value, ensures);
                    evaled.push((f.name, t));
                }
                let &DefId::Struct(sid) = self.sema.expr_defs.get(id)? else {
                    return None;
                };
                let targs = self.expr_type_args_for(expr, &[], &[]);
                let cargs = self.expr_const_args_for(expr, &[]);
                let struct_ty = Ty::Struct(sid, targs.clone(), cargs);
                let struct_display = self.sema.symbols.struct_display_name(sid, self.interner);

                let ctor_term = if self.emitted_structs.contains(&sid)
                    && let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize)
                {
                    let mut ordered_terms = Vec::with_capacity(sdef.fields.len());
                    let mut all_ok = true;
                    for decl_field in &sdef.fields {
                        if let Some(val_term) = evaled
                            .iter()
                            .find(|(name, _)| *name == decl_field.name)
                            .and_then(|(_, t)| t.as_ref())
                        {
                            ordered_terms.push(val_term.clone());
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if all_ok {
                        self.lean_struct_ctor_app(sid, &targs, &ordered_terms)
                    } else {
                        None
                    }
                } else {
                    None
                };

                // Boundary #1: check representation invariants on `StructLit` construction.
                self.check_type_invariants(
                    &struct_ty,
                    ctor_term.as_deref(),
                    format!("type invariant of `{struct_display}` holds on construction"),
                    *span,
                );

                ctor_term
            }

            Expr::FieldAccess { target, field, .. } => {
                let t_term = self.gen_expr(target, ensures)?;
                let sid = self.expr_struct_id(target)?;
                if !self.emitted_structs.contains(&sid) {
                    return None;
                }
                let fname = lean_field_name(self.interner.resolve(*field));
                Some(format!("({t_term}).{fname}"))
            }

            _ => None,
        }
    }

    fn gen_if(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_branch: Option<&ElseBranch>,
        if_ty: &Ty,
        ensures: &[(&Expr, Span)],
    ) -> Option<String> {
        let _ = self.gen_expr(cond, ensures);
        let cond_prop = self.translate_prop(cond, None);

        let base_hyps_len = self.hyps.len();
        let saved_vars = self.var_expr.clone();

        // Then branch
        if let Some(cp) = &cond_prop {
            self.hyps.push(cp.clone());
        }
        let then_hyp_start = self.hyps.len();
        let then_val = self.gen_block(then_block, ensures);
        let then_new_hyps: Vec<String> = self.hyps.drain(then_hyp_start..).collect();
        self.hyps.truncate(base_hyps_len);
        let then_vars = self.var_expr.clone();
        let then_returns = block_always_returns(then_block);

        // Else branch
        self.var_expr = saved_vars.clone();
        if let Some(cp) = &cond_prop {
            self.hyps.push(format!("(¬({cp}))"));
        }
        let else_hyp_start = self.hyps.len();
        let (else_val, else_returns) = match else_branch {
            Some(ElseBranch::Block(b)) => (self.gen_block(b, ensures), block_always_returns(b)),
            Some(ElseBranch::If(e)) => (self.gen_expr(e, ensures), expr_always_returns(e)),
            None => (None, false),
        };
        let else_new_hyps: Vec<String> = self.hyps.drain(else_hyp_start..).collect();
        self.hyps.truncate(base_hyps_len);
        let else_vars = self.var_expr.clone();

        // If both branches return, control never reaches the join point.
        if then_returns && else_returns {
            self.var_expr = saved_vars;
            return None;
        }

        // Guard-clause path sensitivity: if one branch always returns, the other branch's
        // condition and state MUST hold after the `if`.
        if then_returns && !else_returns {
            self.var_expr = saved_vars;
            for (&sym, old_v) in &self.var_expr.clone() {
                if let Some(ev) = else_vars.get(&sym)
                    && ev != old_v
                {
                    self.var_expr.insert(sym, ev.clone());
                }
            }
            if let Some(cp) = &cond_prop {
                self.hyps.push(format!("(¬({cp}))"));
            }
            self.hyps.extend(else_new_hyps);
            return else_val;
        }
        if !then_returns && else_returns {
            self.var_expr = saved_vars;
            for (&sym, old_v) in &self.var_expr.clone() {
                if let Some(tv) = then_vars.get(&sym)
                    && tv != old_v
                {
                    self.var_expr.insert(sym, tv.clone());
                }
            }
            if let Some(cp) = &cond_prop {
                self.hyps.push(cp.clone());
            }
            self.hyps.extend(then_new_hyps);
            return then_val;
        }

        // Lift branch-local facts guarded by `cond_prop` / `¬cond_prop` and join modified vars.
        if let Some(cp) = &cond_prop {
            for h in then_new_hyps {
                self.hyps.push(format!("(({cp}) → ({h}))"));
            }
            for h in else_new_hyps {
                self.hyps.push(format!("((¬({cp})) → ({h}))"));
            }
        }

        self.var_expr = saved_vars;
        let mut join_vars: Vec<(Symbol, String)> = self
            .var_expr
            .iter()
            .map(|(&sym, old_v)| (sym, old_v.clone()))
            .collect();
        join_vars.sort_unstable_by(|(a, _), (b, _)| {
            self.interner.resolve(*a).cmp(self.interner.resolve(*b))
        });
        for (sym, old_v) in join_vars {
            let tv = then_vars.get(&sym).unwrap_or(&old_v);
            let ev = else_vars.get(&sym).unwrap_or(&old_v);
            if tv != &old_v || ev != &old_v {
                let ty = self.var_types.get(&sym).cloned().unwrap_or(Ty::Error);
                if let Some(lean_ty) = self.lean_type_for(&ty)
                    && lean_ty != "Prop"
                    && !matches!(ty, Ty::Unit | Ty::Never)
                {
                    let joined = self.fresh_name(self.interner.resolve(sym));
                    self.binders.push((joined.clone(), lean_ty));
                    self.push_type_bounds(&ty, &joined);
                    if let Some(cp) = &cond_prop {
                        self.hyps.push(format!("(({cp}) → ({joined} = ({tv})))"));
                        self.hyps.push(format!("((¬({cp})) → ({joined} = ({ev})))"));
                    } else if is_seq_like(&ty) {
                        self.hyps.push(format!("(({joined}).len = ({old_v}).len)"));
                    }
                    self.var_expr.insert(sym, joined);
                } else {
                    self.var_expr.remove(&sym);
                }
            }
        }

        if else_branch.is_some()
            && let Some(joined_val) = self.fresh_bounded_binder("if_val", if_ty)
        {
            if let Some(cp) = &cond_prop {
                if let Some(tv) = then_val {
                    self.hyps
                        .push(format!("(({cp}) → ({joined_val} = ({tv})))"));
                }
                if let Some(ev) = else_val {
                    self.hyps
                        .push(format!("((¬({cp})) → ({joined_val} = ({ev})))"));
                }
            }
            return Some(joined_val);
        }

        None
    }

    /// Generate the 4 structured loop VCs mirroring `lean/Sigillum/VCGen.lean`:
    /// 1. `VC-Init`: pre-state implies each `invariant`.
    /// 2. `VC-Guard` & `VC-Preservation`: havoc modified vars, assume `invariant`, verify guard safety,
    ///    assume `cond`, verify body + re-establish `invariant`.
    /// 3. `VC-Decreases`: assume `invariant ∧ cond`, verify `0 <= D` and `D_next < D`.
    /// 4. Post-loop state: havoc modified vars and assume `invariant` (and `¬cond` if no `break`).
    fn gen_while(
        &mut self,
        cond: &Expr,
        contracts: &[ContractClause],
        body: &Block,
        loop_span: Span,
        ensures: &[(&Expr, Span)],
    ) {
        let mut invariants = Vec::new();
        let mut decreases = Vec::new();
        for c in contracts {
            match c {
                ContractClause::Invariant { expr, span } => invariants.push((expr, *span)),
                ContractClause::Decreases { expr, span } => decreases.push((expr, *span)),
                _ => {}
            }
        }

        // Collect variables mutated inside the loop guard or body (automatic framing for unmodified vars).
        let mut modified = Vec::new();
        let mut has_raw_mut_write = false;
        collect_modified_in_expr(cond, self.sema, &mut modified, &mut has_raw_mut_write);
        collect_modified_vars(body, self.sema, &mut modified, &mut has_raw_mut_write);
        if has_raw_mut_write {
            let mut mut_syms: Vec<Symbol> = self.mut_vars.iter().copied().collect();
            mut_syms.sort_unstable_by_key(|s| s.0);
            for sym in mut_syms {
                if !modified.contains(&sym) {
                    modified.push(sym);
                }
            }
        }

        let inv_modified: Vec<(Symbol, Ty)> = modified
            .iter()
            .filter_map(|&sym| {
                let ty = self.var_types.get(&sym)?.clone();
                if self.ty_has_any_invariant(&ty) {
                    Some((sym, ty))
                } else {
                    None
                }
            })
            .collect();

        // 1. VC-Init: pre-loop state satisfies every representation invariant and loop invariant.
        for (sym, ty) in &inv_modified {
            let cur_term = self.var_expr.get(sym).cloned();
            let vname = self.interner.resolve(*sym);
            self.check_type_invariants(
                ty,
                cur_term.as_deref(),
                format!("type invariant of `{vname}` holds on loop entry"),
                loop_span,
            );
        }
        for &(inv_expr, span) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.push_vc(
                    VcKind::LoopInvariantInit,
                    "loop invariant holds on entry",
                    span,
                    prop,
                );
            } else {
                self.push_unsupported(
                    VcKind::LoopInvariantInit,
                    "loop invariant holds on entry",
                    span,
                    "loop invariant uses constructs outside the supported Lean 4 translation fragment",
                );
            }
        }

        let saved_binders = self.binders.clone();
        let saved_hyps = self.hyps.clone();
        let saved_vars = self.var_expr.clone();

        // 2 & 3. Inductive step: havoc modified vars (with type bounds), assume type invariants + loop invariants.
        for &sym in &modified {
            self.havoc_var(sym);
        }
        for (sym, ty) in &inv_modified {
            let cur_term = self.var_expr.get(sym).cloned();
            let vname = self.interner.resolve(*sym);
            self.assume_type_invariants(
                ty,
                cur_term.as_deref(),
                format!("type invariant of `{vname}` at loop head"),
                loop_span,
            );
        }
        for &(inv_expr, _) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.hyps.push(prop);
            }
        }

        // Verify loop guard safety (overflow, div-by-zero, bounds, call preconditions) under
        // the invariant state BEFORE assuming `cond`.
        let _ = self.gen_expr(cond, ensures);

        let cond_prop = self.translate_prop(cond, None);
        if let Some(cp) = &cond_prop {
            self.hyps.push(cp.clone());
        }

        // Snapshot decreases measure at loop head (`D0`) and check `0 <= D0`.
        let mut d0_terms = Vec::new();
        for &(dec_expr, span) in &decreases {
            if let Some(d0) = self.translate_term(dec_expr, None, false) {
                self.push_vc(
                    VcKind::LoopDecreasesNonNeg,
                    "loop termination measure is non-negative",
                    span,
                    format!("(0 <= ({d0}))"),
                );
                d0_terms.push((dec_expr, span, d0));
            } else {
                self.push_unsupported(
                    VcKind::LoopDecreasesNonNeg,
                    "loop termination measure is non-negative",
                    span,
                    "loop `decreases` expression cannot be translated into Lean 4 term",
                );
            }
        }

        // Verify all safety obligations inside loop body (tracking modified invariant vars for `break`/`continue`).
        self.loop_modified_stack
            .push(inv_modified.iter().map(|(s, _)| *s).collect());
        let _ = self.gen_block(body, ensures);
        self.loop_modified_stack.pop();

        if !block_always_returns(body) {
            // Re-establish representation invariants on modified variables at end of body.
            for (sym, ty) in &inv_modified {
                let cur_term = self.var_expr.get(sym).cloned();
                let vname = self.interner.resolve(*sym);
                self.check_type_invariants(
                    ty,
                    cur_term.as_deref(),
                    format!("type invariant of `{vname}` preserved by loop body"),
                    loop_span,
                );
            }
            // Re-establish every invariant at end of body.
            for &(inv_expr, span) in &invariants {
                if let Some(prop) = self.translate_prop(inv_expr, None) {
                    self.push_vc(
                        VcKind::LoopInvariantPreserve,
                        "loop invariant preserved by loop body",
                        span,
                        prop,
                    );
                } else {
                    self.push_unsupported(
                        VcKind::LoopInvariantPreserve,
                        "loop invariant preserved by loop body",
                        span,
                        "loop invariant uses constructs outside the supported Lean 4 translation fragment",
                    );
                }
            }

            // Verify strict decrease `D1 < D0`.
            for (dec_expr, span, d0) in d0_terms {
                if let Some(d1) = self.translate_term(dec_expr, None, false) {
                    self.push_vc(
                        VcKind::LoopDecreasesStrict,
                        "loop termination measure strictly decreases",
                        span,
                        format!("(({d1}) < ({d0}))"),
                    );
                } else {
                    self.push_unsupported(
                        VcKind::LoopDecreasesStrict,
                        "loop termination measure strictly decreases",
                        span,
                        "loop `decreases` expression cannot be translated into Lean 4 term after body",
                    );
                }
            }
        }

        // 4. Post-loop state: restore frame, havoc modified vars (with bounds + type invariants),
        //    assume `invariant` (and `¬cond` only when the loop cannot exit early via `break`).
        self.binders = saved_binders;
        self.hyps = saved_hyps;
        self.var_expr = saved_vars;
        for &sym in &modified {
            self.havoc_var(sym);
        }
        for (sym, ty) in &inv_modified {
            let cur_term = self.var_expr.get(sym).cloned();
            let vname = self.interner.resolve(*sym);
            self.assume_type_invariants(
                ty,
                cur_term.as_deref(),
                format!("type invariant of `{vname}` after loop"),
                loop_span,
            );
        }
        for &(inv_expr, _) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.hyps.push(prop);
            }
        }
        if !block_contains_break(body)
            && let Some(cp) = self.translate_prop(cond, None)
        {
            self.hyps.push(format!("(¬({cp}))"));
        }
    }

    fn gen_loop(
        &mut self,
        contracts: &[ContractClause],
        body: &Block,
        loop_span: Span,
        ensures: &[(&Expr, Span)],
    ) {
        let mut invariants = Vec::new();
        let mut decreases = Vec::new();
        for c in contracts {
            match c {
                ContractClause::Invariant { expr, span } => invariants.push((expr, *span)),
                ContractClause::Decreases { expr, span } => decreases.push((expr, *span)),
                _ => {}
            }
        }

        let mut modified = Vec::new();
        let mut has_raw_mut_write = false;
        collect_modified_vars(body, self.sema, &mut modified, &mut has_raw_mut_write);
        if has_raw_mut_write {
            let mut mut_syms: Vec<Symbol> = self.mut_vars.iter().copied().collect();
            mut_syms.sort_unstable_by_key(|s| s.0);
            for sym in mut_syms {
                if !modified.contains(&sym) {
                    modified.push(sym);
                }
            }
        }

        let inv_modified: Vec<(Symbol, Ty)> = modified
            .iter()
            .filter_map(|&sym| {
                let ty = self.var_types.get(&sym)?.clone();
                if self.ty_has_any_invariant(&ty) {
                    Some((sym, ty))
                } else {
                    None
                }
            })
            .collect();

        for (sym, ty) in &inv_modified {
            let cur_term = self.var_expr.get(sym).cloned();
            let vname = self.interner.resolve(*sym);
            self.check_type_invariants(
                ty,
                cur_term.as_deref(),
                format!("type invariant of `{vname}` holds on loop entry"),
                loop_span,
            );
        }
        for &(inv_expr, span) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.push_vc(
                    VcKind::LoopInvariantInit,
                    "loop invariant holds on entry",
                    span,
                    prop,
                );
            } else {
                self.push_unsupported(
                    VcKind::LoopInvariantInit,
                    "loop invariant holds on entry",
                    span,
                    "loop invariant uses constructs outside the supported Lean 4 translation fragment",
                );
            }
        }

        let saved_binders = self.binders.clone();
        let saved_hyps = self.hyps.clone();
        let saved_vars = self.var_expr.clone();

        for &sym in &modified {
            self.havoc_var(sym);
        }
        for (sym, ty) in &inv_modified {
            let cur_term = self.var_expr.get(sym).cloned();
            let vname = self.interner.resolve(*sym);
            self.assume_type_invariants(
                ty,
                cur_term.as_deref(),
                format!("type invariant of `{vname}` at loop head"),
                loop_span,
            );
        }
        for &(inv_expr, _) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.hyps.push(prop);
            }
        }

        let mut d0_terms = Vec::new();
        for &(dec_expr, span) in &decreases {
            if let Some(d0) = self.translate_term(dec_expr, None, false) {
                self.push_vc(
                    VcKind::LoopDecreasesNonNeg,
                    "loop termination measure is non-negative",
                    span,
                    format!("(0 <= ({d0}))"),
                );
                d0_terms.push((dec_expr, span, d0));
            } else {
                self.push_unsupported(
                    VcKind::LoopDecreasesNonNeg,
                    "loop termination measure is non-negative",
                    span,
                    "loop `decreases` expression cannot be translated into Lean 4 term",
                );
            }
        }

        self.loop_modified_stack
            .push(inv_modified.iter().map(|(s, _)| *s).collect());
        let _ = self.gen_block(body, ensures);
        self.loop_modified_stack.pop();

        if !block_always_returns(body) {
            for (sym, ty) in &inv_modified {
                let cur_term = self.var_expr.get(sym).cloned();
                let vname = self.interner.resolve(*sym);
                self.check_type_invariants(
                    ty,
                    cur_term.as_deref(),
                    format!("type invariant of `{vname}` preserved by loop body"),
                    loop_span,
                );
            }
            for &(inv_expr, span) in &invariants {
                if let Some(prop) = self.translate_prop(inv_expr, None) {
                    self.push_vc(
                        VcKind::LoopInvariantPreserve,
                        "loop invariant preserved by loop body",
                        span,
                        prop,
                    );
                } else {
                    self.push_unsupported(
                        VcKind::LoopInvariantPreserve,
                        "loop invariant preserved by loop body",
                        span,
                        "loop invariant uses constructs outside the supported Lean 4 translation fragment",
                    );
                }
            }
            for (dec_expr, span, d0) in d0_terms {
                if let Some(d1) = self.translate_term(dec_expr, None, false) {
                    self.push_vc(
                        VcKind::LoopDecreasesStrict,
                        "loop termination measure strictly decreases",
                        span,
                        format!("(({d1}) < ({d0}))"),
                    );
                } else {
                    self.push_unsupported(
                        VcKind::LoopDecreasesStrict,
                        "loop termination measure strictly decreases",
                        span,
                        "loop `decreases` expression cannot be translated into Lean 4 term after body",
                    );
                }
            }
        }

        self.binders = saved_binders;
        self.hyps = saved_hyps;
        self.var_expr = saved_vars;
        for &sym in &modified {
            self.havoc_var(sym);
        }
        for (sym, ty) in &inv_modified {
            let cur_term = self.var_expr.get(sym).cloned();
            let vname = self.interner.resolve(*sym);
            self.assume_type_invariants(
                ty,
                cur_term.as_deref(),
                format!("type invariant of `{vname}` after loop"),
                loop_span,
            );
        }
        for &(inv_expr, _) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.hyps.push(prop);
            }
        }
    }
}

fn block_always_returns(block: &Block) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Return { .. } => return true,
            Stmt::Expr { expr, .. } if expr_always_returns(expr) => return true,
            _ => {}
        }
    }
    block.tail.as_deref().is_some_and(expr_always_returns)
}

pub(super) fn expr_always_returns(expr: &Expr) -> bool {
    match expr {
        Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => block_always_returns(block),
        Expr::If {
            then_block,
            else_branch: Some(else_br),
            ..
        } => {
            let else_ret = match else_br {
                ElseBranch::Block(b) => block_always_returns(b),
                ElseBranch::If(e) => expr_always_returns(e),
            };
            block_always_returns(then_block) && else_ret
        }
        Expr::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|arm| expr_always_returns(&arm.body))
        }
        _ => false,
    }
}

fn block_contains_break(block: &Block) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Break { .. } => return true,
            Stmt::Expr { expr, .. } if expr_contains_break(expr) => return true,
            _ => {}
        }
    }
    block.tail.as_deref().is_some_and(expr_contains_break)
}

fn expr_contains_break(expr: &Expr) -> bool {
    match expr {
        Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => block_contains_break(block),
        Expr::If {
            then_block,
            else_branch,
            ..
        } => {
            block_contains_break(then_block)
                || match else_branch {
                    Some(ElseBranch::Block(b)) => block_contains_break(b),
                    Some(ElseBranch::If(e)) => expr_contains_break(e),
                    None => false,
                }
        }
        // Do not recurse into inner `while`/`loop` — their `break` exits the inner loop only.
        Expr::While { .. } | Expr::Loop { .. } => false,
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_contains_break(scrutinee) || arms.iter().any(|arm| expr_contains_break(&arm.body))
        }
        _ => false,
    }
}

fn expr_derefs_raw_ptr(expr: &Expr, sema: &SemaResult) -> bool {
    match expr {
        Expr::Unary {
            op: UnaryOp::Deref,
            operand,
            ..
        } => {
            matches!(sema.expr_types.get(&operand.id()), Some(Ty::RawPtr { .. }))
                || expr_derefs_raw_ptr(operand, sema)
        }
        Expr::FieldAccess { target, .. }
        | Expr::TupleIndex { target, .. }
        | Expr::Index { target, .. } => expr_derefs_raw_ptr(target, sema),
        _ => false,
    }
}

fn collect_modified_vars(
    block: &Block,
    sema: &SemaResult,
    out: &mut Vec<Symbol>,
    has_raw_mut_write: &mut bool,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Expr { expr, .. } => {
                collect_modified_in_expr(expr, sema, out, has_raw_mut_write);
            }
            Stmt::Let { value, .. } => {
                let is_mut_ref = matches!(
                    value,
                    Expr::Unary {
                        op: UnaryOp::RefMut,
                        ..
                    }
                ) || matches!(
                    sema.expr_types.get(&value.id()),
                    Some(Ty::Ref { is_mut: true, .. })
                );
                if is_mut_ref
                    && let Some(sym) = extract_mut_arg_root_var(value)
                    && !out.contains(&sym)
                {
                    out.push(sym);
                }
                collect_modified_in_expr(value, sema, out, has_raw_mut_write);
            }
            Stmt::Return { value: Some(v), .. } => {
                collect_modified_in_expr(v, sema, out, has_raw_mut_write);
            }
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_modified_in_expr(tail, sema, out, has_raw_mut_write);
    }
}

fn collect_modified_in_expr(
    expr: &Expr,
    sema: &SemaResult,
    out: &mut Vec<Symbol>,
    has_raw_mut_write: &mut bool,
) {
    match expr {
        Expr::Assign { target, value, .. } => {
            if expr_derefs_raw_ptr(target, sema) {
                *has_raw_mut_write = true;
            } else if let Some(sym) = extract_assigned_root_var(target)
                && !out.contains(&sym)
            {
                out.push(sym);
            }
            collect_modified_in_expr(target, sema, out, has_raw_mut_write);
            collect_modified_in_expr(value, sema, out, has_raw_mut_write);
        }
        Expr::Call { callee, args, .. } => {
            let params_opt = match sema.expr_defs.get(&callee.id()) {
                Some(&DefId::ExternFn(efid)) => sema
                    .symbols
                    .extern_fns
                    .get(efid.0 as usize)
                    .map(|s| s.params.as_slice()),
                Some(&DefId::Fn(fid)) => sema
                    .symbols
                    .fns
                    .get(fid.0 as usize)
                    .map(|s| s.params.as_slice()),
                Some(&DefId::TraitMethod(tid, midx)) => sema
                    .symbols
                    .traits
                    .get(tid.0 as usize)
                    .and_then(|t| t.methods.get(midx as usize))
                    .map(|m| m.params.as_slice()),
                _ => None,
            };
            for (i, arg) in args.iter().enumerate() {
                let param_is_mut_raw = params_opt
                    .and_then(|ps| ps.get(i))
                    .is_some_and(|p| matches!(p.ty, Ty::RawPtr { is_mut: true, .. }));
                if param_is_mut_raw
                    || matches!(
                        sema.expr_types.get(&arg.id()),
                        Some(Ty::RawPtr { is_mut: true, .. })
                    )
                {
                    *has_raw_mut_write = true;
                }
                let is_mut_ref = matches!(
                    arg,
                    Expr::Unary {
                        op: UnaryOp::RefMut,
                        ..
                    }
                ) || matches!(
                    sema.expr_types.get(&arg.id()),
                    Some(Ty::Ref { is_mut: true, .. })
                );
                if is_mut_ref
                    && let Some(sym) = extract_mut_arg_root_var(arg)
                    && !out.contains(&sym)
                {
                    out.push(sym);
                }
                collect_modified_in_expr(arg, sema, out, has_raw_mut_write);
            }
        }
        Expr::MethodCall {
            id, receiver, args, ..
        } => {
            let params_opt = match sema.expr_defs.get(id) {
                Some(&DefId::Fn(fid)) => sema
                    .symbols
                    .fns
                    .get(fid.0 as usize)
                    .map(|s| s.params.as_slice()),
                Some(&DefId::TraitMethod(tid, midx)) => sema
                    .symbols
                    .traits
                    .get(tid.0 as usize)
                    .and_then(|t| t.methods.get(midx as usize))
                    .map(|m| m.params.as_slice()),
                _ => None,
            };
            if let Some(params) = params_opt {
                if let Some(self_param) = params.first() {
                    if matches!(self_param.ty, Ty::RawPtr { is_mut: true, .. })
                        || matches!(
                            sema.expr_types.get(&receiver.id()),
                            Some(Ty::RawPtr { is_mut: true, .. })
                        )
                    {
                        *has_raw_mut_write = true;
                    }
                    if matches!(self_param.ty, Ty::Ref { is_mut: true, .. })
                        && let Some(sym) = extract_mut_arg_root_var(receiver)
                        && !out.contains(&sym)
                    {
                        out.push(sym);
                    }
                }
                for (i, arg) in args.iter().enumerate() {
                    let param_is_mut_raw = params
                        .get(i + 1)
                        .is_some_and(|p| matches!(p.ty, Ty::RawPtr { is_mut: true, .. }));
                    if param_is_mut_raw
                        || matches!(
                            sema.expr_types.get(&arg.id()),
                            Some(Ty::RawPtr { is_mut: true, .. })
                        )
                    {
                        *has_raw_mut_write = true;
                    }
                    let param_is_mut_ref = params
                        .get(i + 1)
                        .is_some_and(|p| matches!(p.ty, Ty::Ref { is_mut: true, .. }));
                    let arg_is_mut_ref = param_is_mut_ref
                        || matches!(
                            arg,
                            Expr::Unary {
                                op: UnaryOp::RefMut,
                                ..
                            }
                        )
                        || matches!(
                            sema.expr_types.get(&arg.id()),
                            Some(Ty::Ref { is_mut: true, .. })
                        );
                    if arg_is_mut_ref
                        && let Some(sym) = extract_mut_arg_root_var(arg)
                        && !out.contains(&sym)
                    {
                        out.push(sym);
                    }
                }
            }
            collect_modified_in_expr(receiver, sema, out, has_raw_mut_write);
            for arg in args {
                collect_modified_in_expr(arg, sema, out, has_raw_mut_write);
            }
        }
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_modified_in_expr(cond, sema, out, has_raw_mut_write);
            collect_modified_vars(then_block, sema, out, has_raw_mut_write);
            match else_branch {
                Some(ElseBranch::Block(b)) => {
                    collect_modified_vars(b, sema, out, has_raw_mut_write);
                }
                Some(ElseBranch::If(e)) => {
                    collect_modified_in_expr(e, sema, out, has_raw_mut_write);
                }
                None => {}
            }
        }
        Expr::While { cond, body, .. } => {
            collect_modified_in_expr(cond, sema, out, has_raw_mut_write);
            collect_modified_vars(body, sema, out, has_raw_mut_write);
        }
        Expr::Loop { body, .. }
        | Expr::Block { block: body, .. }
        | Expr::UnsafeBlock { block: body, .. } => {
            collect_modified_vars(body, sema, out, has_raw_mut_write);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_modified_in_expr(lhs, sema, out, has_raw_mut_write);
            collect_modified_in_expr(rhs, sema, out, has_raw_mut_write);
        }
        Expr::Unary { operand, .. } => {
            collect_modified_in_expr(operand, sema, out, has_raw_mut_write);
        }
        Expr::Cast { expr: inner, .. } => {
            collect_modified_in_expr(inner, sema, out, has_raw_mut_write);
        }
        Expr::Index { target, index, .. } => {
            collect_modified_in_expr(target, sema, out, has_raw_mut_write);
            collect_modified_in_expr(index, sema, out, has_raw_mut_write);
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_modified_in_expr(s, sema, out, has_raw_mut_write);
            }
            if let Some(e) = end {
                collect_modified_in_expr(e, sema, out, has_raw_mut_write);
            }
        }
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            for e in elems {
                collect_modified_in_expr(e, sema, out, has_raw_mut_write);
            }
        }
        Expr::ArrayRepeat { value, count, .. } => {
            collect_modified_in_expr(value, sema, out, has_raw_mut_write);
            collect_modified_in_expr(count, sema, out, has_raw_mut_write);
        }
        Expr::StructLit { fields, .. } => {
            for f in fields {
                collect_modified_in_expr(&f.value, sema, out, has_raw_mut_write);
            }
        }
        Expr::FieldAccess { target, .. } | Expr::TupleIndex { target, .. } => {
            collect_modified_in_expr(target, sema, out, has_raw_mut_write);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_modified_in_expr(scrutinee, sema, out, has_raw_mut_write);
            for arm in arms {
                let mut pat_syms = Vec::new();
                collect_pattern_bound_syms(&arm.pat, &mut pat_syms);
                let mut arm_mods = Vec::new();
                collect_modified_in_expr(&arm.body, sema, &mut arm_mods, has_raw_mut_write);
                for sym in arm_mods {
                    if !pat_syms.contains(&sym) && !out.contains(&sym) {
                        out.push(sym);
                    }
                }
            }
        }
        _ => {}
    }
}
