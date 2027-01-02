use std::collections::{HashMap, HashSet};

use diagnostics::{Diagnostic, Span};
use parser::{Block, ContractClause, ElseBranch, Expr, ExprId, FnDecl, FnKind, Program, Stmt};

use crate::symbols::{DefId, ResolvedTraitImpl, SymbolTable, TypeParamDef};
use crate::ty::{FnId, Ty};

use super::Checker;

struct CallSiteEdge {
    callee: usize,
    targs: Vec<Ty>,
    span: Span,
    is_type_decreasing: bool,
}

impl<'a> Checker<'a> {
    // ========================================================================
    // Post-Pass-2 Recursion & Termination Analysis (Tarjan SCC)
    // ========================================================================

    pub(super) fn check_recursion_and_termination(&mut self, program: &Program) {
        let fn_decls = program.collect_fn_decls();

        if fn_decls.is_empty() {
            return;
        }

        // --- 1. `spec fn` call graph (contracts `dec_calls` union body `body_calls`) ---
        let mut spec_nodes: Vec<usize> = Vec::new();
        let mut spec_dec_calls: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut spec_adj: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut spec_call_sites: HashMap<usize, Vec<CallSiteEdge>> = HashMap::new();

        for (idx, f) in fn_decls.iter().enumerate() {
            if f.kind != FnKind::Spec {
                continue;
            }
            spec_nodes.push(idx);
            let caller_fid = FnId(idx as u32);
            let caller_tps = &self.symbols.fns[idx].type_params;
            let mut dec_calls = Vec::new();
            let mut dec_sites = Vec::new();
            for clause in &f.contracts {
                if let ContractClause::Decreases { expr, .. } = clause {
                    collect_fn_calls_in_expr(
                        expr,
                        caller_fid,
                        &self.symbols,
                        caller_tps,
                        &self.expr_defs,
                        &self.expr_type_args,
                        &fn_decls,
                        true,
                        &mut dec_calls,
                        &mut dec_sites,
                    );
                }
            }
            let mut all_calls = dec_calls.clone();
            let mut all_sites = dec_sites;
            collect_fn_calls_in_block(
                &f.body,
                caller_fid,
                &self.symbols,
                caller_tps,
                &self.expr_defs,
                &self.expr_type_args,
                &fn_decls,
                true,
                &mut all_calls,
                &mut all_sites,
            );
            spec_dec_calls.insert(idx, dec_calls);
            spec_adj.insert(idx, all_calls);
            spec_call_sites.insert(idx, all_sites);
        }

        if !spec_nodes.is_empty() {
            let sccs = tarjan_scc(&spec_nodes, &spec_adj);
            let mut scc_of: HashMap<usize, usize> = HashMap::new();
            for (scc_id, comp) in sccs.iter().enumerate() {
                for &u in comp {
                    scc_of.insert(u, scc_id);
                }
            }

            for comp in &sccs {
                let comp_scc = scc_of[&comp[0]];
                let is_recursive = comp.iter().any(|&u| {
                    spec_call_sites.get(&u).is_some_and(|sites| {
                        sites.iter().any(|edge| {
                            scc_of.get(&edge.callee) == Some(&comp_scc) && !edge.is_type_decreasing
                        })
                    })
                });

                // Reject non-regular polymorphic recursion on intra-SCC edges (`E0308`).
                for &u in comp {
                    let u_scc = scc_of[&u];
                    if let Some(sites) = spec_call_sites.get(&u) {
                        for edge in sites {
                            if scc_of.get(&edge.callee) == Some(&u_scc) {
                                for arg in &edge.targs {
                                    if arg.has_param() && !matches!(arg, Ty::Param { .. }) {
                                        let name = self.interner.resolve(fn_decls[u].name);
                                        self.diags.push(
                                            Diagnostic::error(
                                                format!(
                                                    "non-regular polymorphic recursion in `{name}` is not supported (recursive call passes `{}`)",
                                                    self.ty_name(arg)
                                                ),
                                                edge.span,
                                            )
                                            .with_code("E0308"),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }

                // Rule S1: if any callee in `dec_calls[u]` is in the same SCC as `u`,
                // emit `E0309` at `u`'s `decreases` span.
                for &u in comp {
                    let u_scc = scc_of[&u];
                    if let Some(dcalls) = spec_dec_calls.get(&u)
                        && dcalls.iter().any(|c| scc_of.get(c) == Some(&u_scc))
                    {
                        let dec_span = fn_decls[u]
                            .contracts
                            .iter()
                            .find_map(|c| match c {
                                ContractClause::Decreases { span, .. } => Some(*span),
                                _ => None,
                            })
                            .unwrap_or(fn_decls[u].span);
                        let name = self.interner.resolve(fn_decls[u].name);
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "`decreases` clause of `spec fn` `{name}` cannot recursively call a function in its own strongly connected component"
                                ),
                                dec_span,
                            )
                            .with_code("E0309"),
                        );
                    }
                }

                // Rule S2: every recursive `spec fn` (direct or mutual) MUST have `decreases`.
                if is_recursive {
                    for &u in comp {
                        let has_dec = fn_decls[u]
                            .contracts
                            .iter()
                            .any(|c| matches!(c, ContractClause::Decreases { .. }));
                        if !has_dec {
                            let name = self.interner.resolve(fn_decls[u].name);
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "recursive `spec fn` `{name}` requires a `decreases` termination measure"
                                    ),
                                    fn_decls[u].span,
                                )
                                .with_code("E0308"),
                            );
                        }
                    }
                }
            }
        }

        // --- 2. Runtime call graph (`FnKind::Exec | FnKind::Sealed`) ---
        let mut rt_nodes: Vec<usize> = Vec::new();
        let mut rt_adj: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut rt_call_sites: HashMap<usize, Vec<CallSiteEdge>> = HashMap::new();

        for (idx, f) in fn_decls.iter().enumerate() {
            if f.kind == FnKind::Spec {
                continue;
            }
            rt_nodes.push(idx);
            let caller_fid = FnId(idx as u32);
            let caller_tps = &self.symbols.fns[idx].type_params;
            let mut body_calls = Vec::new();
            let mut body_sites = Vec::new();
            collect_fn_calls_in_block(
                &f.body,
                caller_fid,
                &self.symbols,
                caller_tps,
                &self.expr_defs,
                &self.expr_type_args,
                &fn_decls,
                false,
                &mut body_calls,
                &mut body_sites,
            );
            rt_adj.insert(idx, body_calls);
            rt_call_sites.insert(idx, body_sites);
        }

        if !rt_nodes.is_empty() {
            let sccs = tarjan_scc(&rt_nodes, &rt_adj);
            let mut scc_of: HashMap<usize, usize> = HashMap::new();
            for (scc_id, comp) in sccs.iter().enumerate() {
                for &u in comp {
                    scc_of.insert(u, scc_id);
                }
            }
            for comp in &sccs {
                let comp_scc = scc_of[&comp[0]];
                let is_recursive = comp.iter().any(|&u| {
                    rt_call_sites.get(&u).is_some_and(|sites| {
                        sites.iter().any(|edge| {
                            scc_of.get(&edge.callee) == Some(&comp_scc) && !edge.is_type_decreasing
                        })
                    })
                });
                if !is_recursive {
                    continue;
                }

                // Reject non-regular polymorphic recursion on intra-SCC edges (`E0308`).
                for &u in comp {
                    let u_scc = scc_of[&u];
                    if let Some(sites) = rt_call_sites.get(&u) {
                        for edge in sites {
                            if scc_of.get(&edge.callee) == Some(&u_scc) {
                                for arg in &edge.targs {
                                    if arg.has_param() && !matches!(arg, Ty::Param { .. }) {
                                        let name = self.interner.resolve(fn_decls[u].name);
                                        self.diags.push(
                                            Diagnostic::error(
                                                format!(
                                                    "non-regular polymorphic recursion in `{name}` is not supported (recursive call passes `{}`)",
                                                    self.ty_name(arg)
                                                ),
                                                edge.span,
                                            )
                                            .with_code("E0308"),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }

                // Rule R1: if ANY member is `Sealed` OR declares `decreases`, EVERY member MUST declare `decreases`.
                // Rule R2: unsealed `fn` SCC with no `Sealed` and no `decreases` members is allowed (partial correctness).
                let requires_decreases = comp.iter().any(|&u| {
                    fn_decls[u].kind == FnKind::Sealed
                        || fn_decls[u]
                            .contracts
                            .iter()
                            .any(|c| matches!(c, ContractClause::Decreases { .. }))
                });
                if requires_decreases {
                    for &u in comp {
                        let has_dec = fn_decls[u]
                            .contracts
                            .iter()
                            .any(|c| matches!(c, ContractClause::Decreases { .. }));
                        if !has_dec {
                            let name = self.interner.resolve(fn_decls[u].name);
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "recursive function `{name}` requires a `decreases` termination measure"
                                    ),
                                    fn_decls[u].span,
                                )
                                .with_code("E0308"),
                            );
                        }
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn record_call_def(
    def: DefId,
    call_id: ExprId,
    span: Span,
    caller_fid: FnId,
    symbols: &SymbolTable,
    caller_tps: &[TypeParamDef],
    expr_type_args: &HashMap<ExprId, Vec<Ty>>,
    fn_decls: &[&FnDecl],
    spec_only: bool,
    out: &mut Vec<usize>,
    call_sites: &mut Vec<CallSiteEdge>,
) {
    let mut push_edge = |idx: usize, targs: Vec<Ty>, is_type_decreasing: bool| {
        if let Some(decl) = fn_decls.get(idx) {
            let matches_kind = if spec_only {
                decl.kind == FnKind::Spec
            } else {
                decl.kind != FnKind::Spec
            };
            if matches_kind {
                if !out.contains(&idx) {
                    out.push(idx);
                }
                call_sites.push(CallSiteEdge {
                    callee: idx,
                    targs,
                    span,
                    is_type_decreasing,
                });
            }
        }
    };

    match def {
        DefId::Fn(fid) => {
            let targs = expr_type_args.get(&call_id).cloned().unwrap_or_default();
            push_edge(fid.0 as usize, targs, false);
        }
        DefId::TraitMethod(tid, midx) => {
            let resolved = expr_type_args
                .get(&call_id)
                .and_then(|v| v.first())
                .and_then(|self_ty| symbols.resolve_trait_impl_in_bounds(self_ty, tid, caller_tps));
            match resolved {
                Some(ResolvedTraitImpl::Concrete {
                    impl_id, type_args, ..
                }) => {
                    if let Some(Some(fid)) = symbols.trait_impls[impl_id.0 as usize]
                        .methods
                        .get(midx as usize)
                    {
                        push_edge(fid.0 as usize, type_args, false);
                    }
                }
                Some(ResolvedTraitImpl::Param { .. }) | None => {
                    // If the caller is itself a trait `impl` method dispatching on one of its
                    // own constrained type parameters `T` (which is strictly smaller than the
                    // non-blanket `target_ty`), the call strictly decreases finite type depth.
                    let is_type_decreasing = symbols.impl_method_info.contains_key(&caller_fid);
                    // Conservative call-graph edges for parametric trait dispatch:
                    // add edges to all impls of `tid` to catch mutual recursion cycles (`E0308`).
                    for imp in &symbols.trait_impls {
                        if imp.trait_id == tid
                            && let Some(Some(fid)) = imp.methods.get(midx as usize)
                        {
                            push_edge(fid.0 as usize, Vec::new(), is_type_decreasing);
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_fn_calls_in_block(
    block: &Block,
    caller_fid: FnId,
    symbols: &SymbolTable,
    caller_tps: &[TypeParamDef],
    expr_defs: &HashMap<ExprId, DefId>,
    expr_type_args: &HashMap<ExprId, Vec<Ty>>,
    fn_decls: &[&FnDecl],
    spec_only: bool,
    out: &mut Vec<usize>,
    call_sites: &mut Vec<CallSiteEdge>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let {
                is_ghost, value, ..
            } => {
                if !spec_only && *is_ghost {
                    continue;
                }
                collect_fn_calls_in_expr(
                    value,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
            Stmt::Expr { expr, .. } => {
                collect_fn_calls_in_expr(
                    expr,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
            Stmt::Return { value: Some(v), .. } => {
                collect_fn_calls_in_expr(
                    v,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } if spec_only => {
                collect_fn_calls_in_expr(
                    expr,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_fn_calls_in_expr(
            tail,
            caller_fid,
            symbols,
            caller_tps,
            expr_defs,
            expr_type_args,
            fn_decls,
            spec_only,
            out,
            call_sites,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_fn_calls_in_expr(
    expr: &Expr,
    caller_fid: FnId,
    symbols: &SymbolTable,
    caller_tps: &[TypeParamDef],
    expr_defs: &HashMap<ExprId, DefId>,
    expr_type_args: &HashMap<ExprId, Vec<Ty>>,
    fn_decls: &[&FnDecl],
    spec_only: bool,
    out: &mut Vec<usize>,
    call_sites: &mut Vec<CallSiteEdge>,
) {
    match expr {
        Expr::Call {
            id,
            callee,
            args,
            span,
        } => {
            if let Some(&def) = expr_defs.get(&callee.id()) {
                record_call_def(
                    def,
                    *id,
                    *span,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
            collect_fn_calls_in_expr(
                callee,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            for a in args {
                collect_fn_calls_in_expr(
                    a,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
        }
        Expr::MethodCall {
            id,
            receiver,
            args,
            span,
            ..
        } => {
            if let Some(&def) = expr_defs.get(id) {
                record_call_def(
                    def,
                    *id,
                    *span,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
            collect_fn_calls_in_expr(
                receiver,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            for a in args {
                collect_fn_calls_in_expr(
                    a,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_fn_calls_in_expr(
                lhs,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            collect_fn_calls_in_expr(
                rhs,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
        }
        Expr::Assign { target, value, .. } => {
            collect_fn_calls_in_expr(
                target,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            collect_fn_calls_in_expr(
                value,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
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
        } => collect_fn_calls_in_expr(
            operand,
            caller_fid,
            symbols,
            caller_tps,
            expr_defs,
            expr_type_args,
            fn_decls,
            spec_only,
            out,
            call_sites,
        ),
        Expr::Index { target, index, .. } => {
            collect_fn_calls_in_expr(
                target,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            collect_fn_calls_in_expr(
                index,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_fn_calls_in_expr(
                    s,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
            if let Some(e) = end {
                collect_fn_calls_in_expr(
                    e,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
        }
        Expr::Quantifier { body, .. } => {
            collect_fn_calls_in_expr(
                body,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
        }
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            for e in elems {
                collect_fn_calls_in_expr(
                    e,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
        }
        Expr::ArrayRepeat { value, count, .. } => {
            collect_fn_calls_in_expr(
                value,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            collect_fn_calls_in_expr(
                count,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
        }
        Expr::StructLit { fields, .. } => {
            for f in fields {
                collect_fn_calls_in_expr(
                    &f.value,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
        }
        Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => {
            collect_fn_calls_in_block(
                block,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
        }
        Expr::ProofBlock { block, .. } => {
            if spec_only {
                collect_fn_calls_in_block(
                    block,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
        }
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_fn_calls_in_expr(
                cond,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            collect_fn_calls_in_block(
                then_block,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            match else_branch {
                Some(ElseBranch::Block(b)) => {
                    collect_fn_calls_in_block(
                        b,
                        caller_fid,
                        symbols,
                        caller_tps,
                        expr_defs,
                        expr_type_args,
                        fn_decls,
                        spec_only,
                        out,
                        call_sites,
                    );
                }
                Some(ElseBranch::If(e)) => {
                    collect_fn_calls_in_expr(
                        e,
                        caller_fid,
                        symbols,
                        caller_tps,
                        expr_defs,
                        expr_type_args,
                        fn_decls,
                        spec_only,
                        out,
                        call_sites,
                    );
                }
                None => {}
            }
        }
        Expr::While { cond, body, .. } => {
            collect_fn_calls_in_expr(
                cond,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            collect_fn_calls_in_block(
                body,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
        }
        Expr::Loop { body, .. } => {
            collect_fn_calls_in_block(
                body,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_fn_calls_in_expr(
                scrutinee,
                caller_fid,
                symbols,
                caller_tps,
                expr_defs,
                expr_type_args,
                fn_decls,
                spec_only,
                out,
                call_sites,
            );
            for arm in arms {
                collect_fn_calls_in_expr(
                    &arm.body,
                    caller_fid,
                    symbols,
                    caller_tps,
                    expr_defs,
                    expr_type_args,
                    fn_decls,
                    spec_only,
                    out,
                    call_sites,
                );
            }
        }
        _ => {}
    }
}

/// Tarjan's strongly connected components algorithm.
/// Returns SCCs in reverse topological order (callees before callers), each sorted deterministically.
fn tarjan_scc(nodes: &[usize], adj: &HashMap<usize, Vec<usize>>) -> Vec<Vec<usize>> {
    struct State<'a> {
        adj: &'a HashMap<usize, Vec<usize>>,
        node_set: HashSet<usize>,
        index_counter: usize,
        indices: HashMap<usize, usize>,
        lowlink: HashMap<usize, usize>,
        on_stack: HashSet<usize>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        let idx = st.index_counter;
        st.index_counter += 1;
        st.indices.insert(v, idx);
        st.lowlink.insert(v, idx);
        st.stack.push(v);
        st.on_stack.insert(v);

        if let Some(neighbors) = st.adj.get(&v) {
            for &w in neighbors {
                if !st.node_set.contains(&w) {
                    continue;
                }
                if !st.indices.contains_key(&w) {
                    strongconnect(w, st);
                    let lw = st.lowlink[&w];
                    let lv = st.lowlink[&v];
                    if lw < lv {
                        st.lowlink.insert(v, lw);
                    }
                } else if st.on_stack.contains(&w) {
                    let iw = st.indices[&w];
                    let lv = st.lowlink[&v];
                    if iw < lv {
                        st.lowlink.insert(v, iw);
                    }
                }
            }
        }

        if st.lowlink[&v] == st.indices[&v] {
            let mut comp = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(&w);
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort_unstable();
            st.sccs.push(comp);
        }
    }

    let mut st = State {
        adj,
        node_set: nodes.iter().copied().collect(),
        index_counter: 0,
        indices: HashMap::new(),
        lowlink: HashMap::new(),
        on_stack: HashSet::new(),
        stack: Vec::new(),
        sccs: Vec::new(),
    };

    for &v in nodes {
        if !st.indices.contains_key(&v) {
            strongconnect(v, &mut st);
        }
    }

    st.sccs
}
