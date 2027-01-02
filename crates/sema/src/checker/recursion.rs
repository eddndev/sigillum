use std::collections::{HashMap, HashSet};

use diagnostics::{Diagnostic, Span};
use parser::{Block, ContractClause, ElseBranch, Expr, ExprId, FnDecl, FnKind, Program, Stmt};

use crate::symbols::DefId;
use crate::ty::Ty;

use super::Checker;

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
        let mut spec_call_sites: HashMap<usize, Vec<(usize, ExprId, Span)>> = HashMap::new();

        for (idx, f) in fn_decls.iter().enumerate() {
            if f.kind != FnKind::Spec {
                continue;
            }
            spec_nodes.push(idx);
            let mut dec_calls = Vec::new();
            let mut dec_sites = Vec::new();
            for clause in &f.contracts {
                if let ContractClause::Decreases { expr, .. } = clause {
                    collect_fn_calls_in_expr(
                        expr,
                        &self.expr_defs,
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
                &self.expr_defs,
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
                let is_recursive = comp.len() > 1
                    || (comp.len() == 1
                        && spec_adj
                            .get(&comp[0])
                            .is_some_and(|edges| edges.contains(&comp[0])));

                // Reject non-regular polymorphic recursion on intra-SCC edges (`E0308`).
                for &u in comp {
                    let u_scc = scc_of[&u];
                    if let Some(sites) = spec_call_sites.get(&u) {
                        for &(callee, call_id, call_span) in sites {
                            if scc_of.get(&callee) == Some(&u_scc)
                                && let Some(targs) = self.expr_type_args.get(&call_id)
                            {
                                for arg in targs {
                                    if arg.has_param() && !matches!(arg, Ty::Param { .. }) {
                                        let name = self.interner.resolve(fn_decls[u].name);
                                        self.diags.push(
                                            Diagnostic::error(
                                                format!(
                                                    "non-regular polymorphic recursion in `{name}` is not supported (recursive call passes `{}`)",
                                                    self.ty_name(arg)
                                                ),
                                                call_span,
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
        let mut rt_call_sites: HashMap<usize, Vec<(usize, ExprId, Span)>> = HashMap::new();

        for (idx, f) in fn_decls.iter().enumerate() {
            if f.kind == FnKind::Spec {
                continue;
            }
            rt_nodes.push(idx);
            let mut body_calls = Vec::new();
            let mut body_sites = Vec::new();
            collect_fn_calls_in_block(
                &f.body,
                &self.expr_defs,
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
                let is_recursive = comp.len() > 1
                    || (comp.len() == 1
                        && rt_adj
                            .get(&comp[0])
                            .is_some_and(|edges| edges.contains(&comp[0])));
                if !is_recursive {
                    continue;
                }

                // Reject non-regular polymorphic recursion on intra-SCC edges (`E0308`).
                for &u in comp {
                    let u_scc = scc_of[&u];
                    if let Some(sites) = rt_call_sites.get(&u) {
                        for &(callee, call_id, call_span) in sites {
                            if scc_of.get(&callee) == Some(&u_scc)
                                && let Some(targs) = self.expr_type_args.get(&call_id)
                            {
                                for arg in targs {
                                    if arg.has_param() && !matches!(arg, Ty::Param { .. }) {
                                        let name = self.interner.resolve(fn_decls[u].name);
                                        self.diags.push(
                                            Diagnostic::error(
                                                format!(
                                                    "non-regular polymorphic recursion in `{name}` is not supported (recursive call passes `{}`)",
                                                    self.ty_name(arg)
                                                ),
                                                call_span,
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

fn collect_fn_calls_in_block(
    block: &Block,
    expr_defs: &HashMap<ExprId, DefId>,
    fn_decls: &[&FnDecl],
    spec_only: bool,
    out: &mut Vec<usize>,
    call_sites: &mut Vec<(usize, ExprId, Span)>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let {
                is_ghost, value, ..
            } => {
                if !spec_only && *is_ghost {
                    continue;
                }
                collect_fn_calls_in_expr(value, expr_defs, fn_decls, spec_only, out, call_sites);
            }
            Stmt::Expr { expr, .. } => {
                collect_fn_calls_in_expr(expr, expr_defs, fn_decls, spec_only, out, call_sites);
            }
            Stmt::Return { value: Some(v), .. } => {
                collect_fn_calls_in_expr(v, expr_defs, fn_decls, spec_only, out, call_sites);
            }
            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } if spec_only => {
                collect_fn_calls_in_expr(expr, expr_defs, fn_decls, spec_only, out, call_sites);
            }
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_fn_calls_in_expr(tail, expr_defs, fn_decls, spec_only, out, call_sites);
    }
}

fn collect_fn_calls_in_expr(
    expr: &Expr,
    expr_defs: &HashMap<ExprId, DefId>,
    fn_decls: &[&FnDecl],
    spec_only: bool,
    out: &mut Vec<usize>,
    call_sites: &mut Vec<(usize, ExprId, Span)>,
) {
    match expr {
        Expr::Call {
            id,
            callee,
            args,
            span,
        } => {
            if let Some(&DefId::Fn(fid)) = expr_defs.get(&callee.id()) {
                let idx = fid.0 as usize;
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
                        call_sites.push((idx, *id, *span));
                    }
                }
            }
            collect_fn_calls_in_expr(callee, expr_defs, fn_decls, spec_only, out, call_sites);
            for a in args {
                collect_fn_calls_in_expr(a, expr_defs, fn_decls, spec_only, out, call_sites);
            }
        }
        Expr::MethodCall {
            id,
            receiver,
            args,
            span,
            ..
        } => {
            if let Some(&DefId::Fn(fid)) = expr_defs.get(id) {
                let idx = fid.0 as usize;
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
                        call_sites.push((idx, *id, *span));
                    }
                }
            }
            collect_fn_calls_in_expr(receiver, expr_defs, fn_decls, spec_only, out, call_sites);
            for a in args {
                collect_fn_calls_in_expr(a, expr_defs, fn_decls, spec_only, out, call_sites);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_fn_calls_in_expr(lhs, expr_defs, fn_decls, spec_only, out, call_sites);
            collect_fn_calls_in_expr(rhs, expr_defs, fn_decls, spec_only, out, call_sites);
        }
        Expr::Assign { target, value, .. } => {
            collect_fn_calls_in_expr(target, expr_defs, fn_decls, spec_only, out, call_sites);
            collect_fn_calls_in_expr(value, expr_defs, fn_decls, spec_only, out, call_sites);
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
        } => collect_fn_calls_in_expr(operand, expr_defs, fn_decls, spec_only, out, call_sites),
        Expr::Index { target, index, .. } => {
            collect_fn_calls_in_expr(target, expr_defs, fn_decls, spec_only, out, call_sites);
            collect_fn_calls_in_expr(index, expr_defs, fn_decls, spec_only, out, call_sites);
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_fn_calls_in_expr(s, expr_defs, fn_decls, spec_only, out, call_sites);
            }
            if let Some(e) = end {
                collect_fn_calls_in_expr(e, expr_defs, fn_decls, spec_only, out, call_sites);
            }
        }
        Expr::Quantifier { body, .. } => {
            collect_fn_calls_in_expr(body, expr_defs, fn_decls, spec_only, out, call_sites);
        }
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            for e in elems {
                collect_fn_calls_in_expr(e, expr_defs, fn_decls, spec_only, out, call_sites);
            }
        }
        Expr::ArrayRepeat { value, count, .. } => {
            collect_fn_calls_in_expr(value, expr_defs, fn_decls, spec_only, out, call_sites);
            collect_fn_calls_in_expr(count, expr_defs, fn_decls, spec_only, out, call_sites);
        }
        Expr::StructLit { fields, .. } => {
            for f in fields {
                collect_fn_calls_in_expr(&f.value, expr_defs, fn_decls, spec_only, out, call_sites);
            }
        }
        Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => {
            collect_fn_calls_in_block(block, expr_defs, fn_decls, spec_only, out, call_sites);
        }
        Expr::ProofBlock { block, .. } => {
            if spec_only {
                collect_fn_calls_in_block(block, expr_defs, fn_decls, spec_only, out, call_sites);
            }
        }
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_fn_calls_in_expr(cond, expr_defs, fn_decls, spec_only, out, call_sites);
            collect_fn_calls_in_block(then_block, expr_defs, fn_decls, spec_only, out, call_sites);
            match else_branch {
                Some(ElseBranch::Block(b)) => {
                    collect_fn_calls_in_block(b, expr_defs, fn_decls, spec_only, out, call_sites);
                }
                Some(ElseBranch::If(e)) => {
                    collect_fn_calls_in_expr(e, expr_defs, fn_decls, spec_only, out, call_sites);
                }
                None => {}
            }
        }
        Expr::While { cond, body, .. } => {
            collect_fn_calls_in_expr(cond, expr_defs, fn_decls, spec_only, out, call_sites);
            collect_fn_calls_in_block(body, expr_defs, fn_decls, spec_only, out, call_sites);
        }
        Expr::Loop { body, .. } => {
            collect_fn_calls_in_block(body, expr_defs, fn_decls, spec_only, out, call_sites);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_fn_calls_in_expr(scrutinee, expr_defs, fn_decls, spec_only, out, call_sites);
            for arm in arms {
                collect_fn_calls_in_expr(
                    &arm.body, expr_defs, fn_decls, spec_only, out, call_sites,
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
