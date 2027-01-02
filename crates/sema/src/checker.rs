//! Pass 2: Modal checker (`Exec`/`Spec`/`Proof`), type checker, and affine
//! borrow checker — mirroring `lean/Sigillum/Typing.lean` 1-to-1.

use std::collections::{HashMap, HashSet};

use diagnostics::{Diagnostic, DiagnosticBag, SourceProvider, Span};
use lexer::{IntBase, IntSuffix, Interner, Symbol};
use parser::{
    AssignOp, BinOp, Block, ContractClause, ElseBranch, Expr, ExprId, FnDecl, FnKind, GenericArg,
    Item, MatchArm, Pattern, Program, Stmt, StructLitField, TheoremDecl, TypeExpr, UnaryOp,
};

use crate::symbols::{
    DefId, LocalInfo, ResolvedPath, SemaResult, SymbolTable, TypeParamDef, eval_array_len,
    resolve_generic_args, resolve_type_expr, strip_int_suffix,
};
use crate::ty::{EnumId, IntWidth, LocalId, Mode, ModuleId, PtrWidth, Signedness, StructId, Ty};

/// Affine ownership and active borrow state for a local variable (`Δ`),
/// mirroring `Sigillum.PermState` in `lean/Sigillum/Syntax.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PermState {
    Owned,
    Moved { moved_at: Span },
    SharedLoan { count: u32, loaned_at: Span },
    MutLoan { loaned_at: Span },
}

#[derive(Clone, Copy, Debug)]
struct ActiveLoan {
    target: LocalId,
    is_mut: bool,
}

#[derive(Default)]
struct ScopeFrame {
    bindings: HashMap<Symbol, LocalId>,
    loans: Vec<ActiveLoan>,
}

pub(crate) fn check_program(
    program: &Program,
    symbols: SymbolTable,
    sources: &dyn SourceProvider,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> SemaResult {
    let mut checker = Checker {
        sources,
        interner,
        diags,
        symbols,
        current_module: ModuleId::ROOT,
        expr_types: HashMap::new(),
        expr_defs: HashMap::new(),
        expr_modes: HashMap::new(),
        expr_type_args: HashMap::new(),
        pat_variants: HashMap::new(),
        quant_binder_types: HashMap::new(),
        locals: Vec::new(),
        perms: Vec::new(),
        scopes: Vec::new(),
        active_type_params: Vec::new(),
        in_unsafe: false,
        in_sealed_fn: false,
        in_loop_depth: 0,
        allow_old: false,
        result_ty: None,
        fn_ret_ty: None,
    };

    let mut next_mod_id = 1u32;
    let mut fn_idx = 0usize;
    let mut thm_idx = 0usize;
    let mut ax_idx = 0usize;
    let mut const_idx = 0usize;

    checker.check_module_items(
        &program.items,
        ModuleId::ROOT,
        &mut next_mod_id,
        &mut fn_idx,
        &mut thm_idx,
        &mut ax_idx,
        &mut const_idx,
    );

    checker.check_recursion_and_termination(program);

    SemaResult {
        symbols: checker.symbols,
        expr_types: checker.expr_types,
        expr_defs: checker.expr_defs,
        expr_modes: checker.expr_modes,
        expr_type_args: checker.expr_type_args,
        pat_variants: checker.pat_variants,
        quant_binder_types: checker.quant_binder_types,
        locals: checker.locals,
    }
}

struct Checker<'a> {
    sources: &'a dyn SourceProvider,
    interner: &'a Interner,
    diags: &'a mut DiagnosticBag,
    symbols: SymbolTable,
    current_module: ModuleId,
    expr_types: HashMap<ExprId, Ty>,
    expr_defs: HashMap<ExprId, DefId>,
    expr_modes: HashMap<ExprId, Mode>,
    expr_type_args: HashMap<ExprId, Vec<Ty>>,
    pat_variants: HashMap<Span, (EnumId, u32)>,
    quant_binder_types: HashMap<Span, Ty>,
    locals: Vec<LocalInfo>,
    perms: Vec<PermState>,
    scopes: Vec<ScopeFrame>,
    active_type_params: Vec<TypeParamDef>,
    in_unsafe: bool,
    in_sealed_fn: bool,
    in_loop_depth: usize,
    allow_old: bool,
    result_ty: Option<Ty>,
    fn_ret_ty: Option<Ty>,
}

impl<'a> Checker<'a> {
    // ========================================================================
    // Scope & Loan Management (`EndBorrow` on scope exit)
    // ========================================================================

    fn push_scope(&mut self) {
        self.scopes.push(ScopeFrame::default());
    }

    fn pop_scope(&mut self) {
        if let Some(frame) = self.scopes.pop() {
            self.release_loans(&frame.loans);
        }
    }

    fn release_loans(&mut self, loans: &[ActiveLoan]) {
        for loan in loans.iter().rev() {
            let idx = loan.target.0 as usize;
            if loan.is_mut {
                if matches!(self.perms[idx], PermState::MutLoan { .. }) {
                    self.perms[idx] = PermState::Owned;
                }
            } else if let PermState::SharedLoan { count, loaned_at } = self.perms[idx] {
                if count <= 1 {
                    self.perms[idx] = PermState::Owned;
                } else {
                    self.perms[idx] = PermState::SharedLoan {
                        count: count - 1,
                        loaned_at,
                    };
                }
            }
        }
    }

    fn bind_local(
        &mut self,
        name: Option<Symbol>,
        ty: Ty,
        is_mut: bool,
        is_ghost: bool,
        span: Span,
    ) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(LocalInfo {
            id,
            name,
            ty,
            is_mut,
            is_ghost,
            span,
        });
        self.perms.push(PermState::Owned);
        if let Some(sym) = name
            && let Some(scope) = self.scopes.last_mut()
        {
            scope.bindings.insert(sym, id);
        }
        id
    }

    fn lookup_local(&self, sym: Symbol) -> Option<LocalId> {
        for scope in self.scopes.iter().rev() {
            if let Some(&id) = scope.bindings.get(&sym) {
                return Some(id);
            }
        }
        None
    }

    fn is_copy(&self, ty: &Ty) -> bool {
        self.symbols.is_ty_copy(ty, &self.active_type_params)
    }

    fn ty_name(&self, ty: &Ty) -> String {
        ty.display_with(
            &|id: StructId| self.symbols.struct_display_name(id, self.interner),
            &|id: EnumId| self.symbols.enum_display_name(id, self.interner),
            &|sym: Symbol| self.interner.resolve(sym).to_string(),
        )
    }

    // ========================================================================
    // Top-Level & Module Items (Pre-Order DFS Matching Pass 1a)
    // ========================================================================

    #[allow(clippy::too_many_arguments)]
    fn check_module_items(
        &mut self,
        items: &[Item],
        mod_id: ModuleId,
        next_mod_id: &mut u32,
        fn_idx: &mut usize,
        thm_idx: &mut usize,
        ax_idx: &mut usize,
        const_idx: &mut usize,
    ) {
        let prev_mod = self.current_module;
        self.current_module = mod_id;

        for item in items {
            match item {
                Item::Mod(m) => {
                    let child_mod = ModuleId(*next_mod_id);
                    *next_mod_id += 1;
                    if let Some(sub) = &m.items {
                        self.check_module_items(
                            sub,
                            child_mod,
                            next_mod_id,
                            fn_idx,
                            thm_idx,
                            ax_idx,
                            const_idx,
                        );
                    }
                }
                Item::Fn(f) => {
                    debug_assert_eq!(self.symbols.fns[*fn_idx].module, mod_id);
                    self.check_fn(f, *fn_idx);
                    *fn_idx += 1;
                }
                Item::Theorem(t) => {
                    debug_assert_eq!(self.symbols.theorems[*thm_idx].module, mod_id);
                    self.check_theorem(t, *thm_idx);
                    *thm_idx += 1;
                }
                Item::Axiom(a) => {
                    debug_assert_eq!(self.symbols.axioms[*ax_idx].module, mod_id);
                    self.check_axiom(a, *ax_idx);
                    *ax_idx += 1;
                }
                Item::Const(c) => {
                    debug_assert_eq!(self.symbols.consts[*const_idx].module, mod_id);
                    let expected = self.symbols.consts[*const_idx].ty.clone();
                    self.scopes.clear();
                    self.push_scope();
                    let val_ty = self.check_expr(&c.value, Mode::Exec, Some(&expected), None);
                    self.expect_compatible(&expected, &val_ty, c.value.span(), Mode::Exec);
                    self.pop_scope();
                    *const_idx += 1;
                }
                Item::Struct(_)
                | Item::Enum(_)
                | Item::TypeAlias(_)
                | Item::Use(_)
                | Item::Error { .. } => {}
            }
        }

        self.current_module = prev_mod;
    }

    fn check_fn(&mut self, f: &FnDecl, fn_idx: usize) {
        let sig = self.symbols.fns[fn_idx].clone();
        if sig.module == ModuleId::ROOT
            && self.interner.resolve(f.name) == "main"
            && !sig.type_params.is_empty()
        {
            self.diags.push(
                Diagnostic::error(
                    "`main` function cannot have generic type parameters",
                    f.span,
                )
                .with_code("E0310"),
            );
        }
        self.active_type_params = sig.type_params.clone();
        self.scopes.clear();
        self.push_scope();

        let body_mode = match f.kind {
            FnKind::Spec => Mode::Spec,
            FnKind::Exec | FnKind::Sealed => Mode::Exec,
        };
        let prev_unsafe = self.in_unsafe;
        let prev_sealed = self.in_sealed_fn;
        self.in_unsafe = f.is_unsafe;
        self.in_sealed_fn = f.kind == FnKind::Sealed;
        self.fn_ret_ty = Some(sig.ret.clone());

        for p in &sig.params {
            self.bind_local(
                Some(p.name),
                p.ty.clone(),
                p.is_mut,
                p.is_ghost || f.kind == FnKind::Spec,
                p.span,
            );
        }

        // Check contracts in `Mode::Spec` (NI-Frame guarantees `perms` are untouched).
        let mut seen_decreases = false;
        for clause in &f.contracts {
            match clause {
                ContractClause::Requires { expr, span } => {
                    if f.kind == FnKind::Spec {
                        self.diags.push(
                            Diagnostic::error("`requires` is not allowed on `spec fn`", *span)
                                .with_code("E0309"),
                        );
                    } else {
                        self.allow_old = false;
                        self.result_ty = None;
                        let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                        self.expect_prop(&ty, expr.span());
                    }
                }
                ContractClause::Ensures { expr, span } => {
                    if f.kind == FnKind::Spec {
                        self.diags.push(
                            Diagnostic::error("`ensures` is not allowed on `spec fn`", *span)
                                .with_code("E0309"),
                        );
                    } else {
                        self.allow_old = true;
                        self.result_ty = Some(sig.ret.clone());
                        let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                        self.expect_prop(&ty, expr.span());
                    }
                }
                ContractClause::Decreases { expr, span } => {
                    if seen_decreases {
                        self.diags.push(
                            Diagnostic::error("duplicate `decreases` clause on function", *span)
                                .with_code("E0309"),
                        );
                    }
                    seen_decreases = true;
                    self.allow_old = false;
                    self.result_ty = None;
                    let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::MathInt), None);
                    if !ty.is_any_int() && ty != Ty::Error {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "`decreases` measure must be an integer expression, found `{}`",
                                    self.ty_name(&ty)
                                ),
                                expr.span(),
                            )
                            .with_code("E0309"),
                        );
                    }
                }
                ContractClause::Invariant { span, .. } => {
                    self.diags.push(
                        Diagnostic::error("`invariant` is only valid on loops", *span)
                            .with_code("E0309"),
                    );
                }
            }
        }

        // Inside the function body: `old(...)` is allowed in `assert`/`proof`/`invariant`,
        // while `result` is only valid in `ensures`.
        self.allow_old = true;
        self.result_ty = None;

        let body_ty = self.check_block(&f.body, body_mode, Some(&sig.ret));
        if body_ty != Ty::Never && body_ty != Ty::Error {
            // If function ends with explicit `return` statement, tail is None and body_ty is Unit/Never.
            let ends_with_return =
                f.body.tail.is_none() && matches!(f.body.stmts.last(), Some(Stmt::Return { .. }));
            if !ends_with_return {
                self.expect_compatible(&sig.ret, &body_ty, f.body.span, body_mode);
            }
        }

        self.pop_scope();
        self.active_type_params.clear();
        self.in_unsafe = prev_unsafe;
        self.in_sealed_fn = prev_sealed;
        self.fn_ret_ty = None;
        self.allow_old = false;
        self.result_ty = None;
    }

    fn check_theorem(&mut self, t: &TheoremDecl, thm_idx: usize) {
        let sig = self.symbols.theorems[thm_idx].clone();
        self.active_type_params = sig.type_params.clone();
        self.scopes.clear();
        self.push_scope();
        self.allow_old = false;
        self.result_ty = None;
        self.fn_ret_ty = Some(Ty::Unit);

        for p in &sig.params {
            self.bind_local(Some(p.name), p.ty.clone(), false, true, p.span);
        }

        for clause in &t.contracts {
            match clause {
                ContractClause::Requires { expr, .. } | ContractClause::Ensures { expr, .. } => {
                    let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                    self.expect_prop(&ty, expr.span());
                }
                ContractClause::Decreases { expr, .. } => {
                    let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::MathInt), None);
                    if !ty.is_any_int() && ty != Ty::Error {
                        self.diags.push(
                            Diagnostic::error(
                                "`decreases` measure must be an integer",
                                expr.span(),
                            )
                            .with_code("E0309"),
                        );
                    }
                }
                ContractClause::Invariant { span, .. } => {
                    self.diags.push(
                        Diagnostic::error("`invariant` is only valid on loops", *span)
                            .with_code("E0309"),
                    );
                }
            }
        }

        let _ = self.check_block(&t.body, Mode::Proof, Some(&Ty::Unit));
        self.pop_scope();
        self.active_type_params.clear();
        self.fn_ret_ty = None;
    }

    fn check_axiom(&mut self, a: &parser::AxiomDecl, ax_idx: usize) {
        let sig = self.symbols.axioms[ax_idx].clone();
        self.active_type_params = sig.type_params.clone();
        self.scopes.clear();
        self.push_scope();
        self.allow_old = false;
        self.result_ty = None;

        for p in &sig.params {
            self.bind_local(Some(p.name), p.ty.clone(), false, true, p.span);
        }
        for clause in &a.contracts {
            match clause {
                ContractClause::Requires { expr, .. } | ContractClause::Ensures { expr, .. } => {
                    let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                    self.expect_prop(&ty, expr.span());
                }
                ContractClause::Decreases { span, .. } => {
                    self.diags.push(
                        Diagnostic::error("`decreases` is not allowed on `axiom`", *span)
                            .with_code("E0309"),
                    );
                }
                ContractClause::Invariant { span, .. } => {
                    self.diags.push(
                        Diagnostic::error("`invariant` is only valid on loops", *span)
                            .with_code("E0309"),
                    );
                }
            }
        }
        self.pop_scope();
        self.active_type_params.clear();
    }

    // ========================================================================
    // Post-Pass-2 Recursion & Termination Analysis (Tarjan SCC)
    // ========================================================================

    fn check_recursion_and_termination(&mut self, program: &Program) {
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

    // ========================================================================
    // Blocks & Statements
    // ========================================================================

    fn check_block(&mut self, block: &Block, mode: Mode, expected: Option<&Ty>) -> Ty {
        self.push_scope();
        let mut diverged = false;

        for stmt in &block.stmts {
            if self.check_stmt(stmt, mode) {
                diverged = true;
            }
        }

        let result_ty = match &block.tail {
            Some(tail) => self.check_expr(tail, mode, expected, None),
            None if diverged => Ty::Never,
            None => Ty::Unit,
        };

        self.pop_scope();
        result_ty
    }

    /// Check a statement. Returns `true` if the statement unconditionally diverges.
    fn check_stmt(&mut self, stmt: &Stmt, mode: Mode) -> bool {
        match stmt {
            Stmt::Let {
                is_ghost,
                is_mut,
                name,
                ty,
                value,
                span,
            } => {
                let effective_ghost = *is_ghost || mode.is_erased();
                let val_mode = if *is_ghost { Mode::Spec } else { mode };

                let declared_ty = ty.as_ref().map(|t| {
                    let resolved = resolve_type_expr(
                        t,
                        &self.symbols,
                        self.current_module,
                        &self.active_type_params,
                        true,
                        self.sources,
                        self.interner,
                        self.diags,
                    );
                    if val_mode == Mode::Exec && resolved.contains_spec_only() {
                        self.diags.push(
                            Diagnostic::error(
                                "erased specification type cannot be bound in runtime `let` (use `ghost let`)",
                                t.span(),
                            )
                            .with_code("E0301"),
                        );
                    }
                    resolved
                });

                // Loans created while initializing `let r = &mut x;` live for this block scope.
                let mut binding_loans = Vec::new();
                let val_ty = self.check_expr(
                    value,
                    val_mode,
                    declared_ty.as_ref(),
                    Some(&mut binding_loans),
                );
                let final_ty = match declared_ty {
                    Some(expected) => {
                        self.expect_compatible(&expected, &val_ty, value.span(), val_mode);
                        expected
                    }
                    None => {
                        if val_ty == Ty::IntVar {
                            if val_mode == Mode::Exec {
                                Ty::Int(Signedness::Signed, IntWidth::B64)
                            } else {
                                Ty::MathInt
                            }
                        } else {
                            val_ty
                        }
                    }
                };

                if let Some(scope) = self.scopes.last_mut() {
                    scope.loans.extend(binding_loans);
                }

                self.bind_local(*name, final_ty, *is_mut, effective_ghost, *span);
                false
            }

            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } => {
                let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                self.expect_prop(&ty, expr.span());
                false
            }

            Stmt::Return { value, span } => {
                if mode != Mode::Exec {
                    self.diags.push(
                        Diagnostic::error("`return` is only valid in `Exec` functions", *span)
                            .with_code("E0303"),
                    );
                    return true;
                }
                let expected = self.fn_ret_ty.clone().unwrap_or(Ty::Unit);
                match value {
                    Some(expr) => {
                        let ty = self.check_expr(expr, Mode::Exec, Some(&expected), None);
                        self.expect_compatible(&expected, &ty, expr.span(), Mode::Exec);
                    }
                    None => {
                        self.expect_compatible(&expected, &Ty::Unit, *span, Mode::Exec);
                    }
                }
                true
            }

            Stmt::Break { span } | Stmt::Continue { span } => {
                if self.in_loop_depth == 0 {
                    self.diags.push(
                        Diagnostic::error("`break`/`continue` outside of a loop", *span)
                            .with_code("E0309"),
                    );
                }
                true
            }

            Stmt::Expr { expr, .. } => {
                let ty = self.check_expr(expr, mode, None, None);
                ty == Ty::Never
            }

            Stmt::Error { .. } => false,
        }
    }

    // ========================================================================
    // Expressions (Modal + Type + Affine Borrow Checking)
    // ========================================================================

    fn check_expr(
        &mut self,
        expr: &Expr,
        mode: Mode,
        expected: Option<&Ty>,
        mut loan_sink: Option<&mut Vec<ActiveLoan>>,
    ) -> Ty {
        let mut local_temp_loans = Vec::new();
        let ty = match &mut loan_sink {
            Some(sink) => self.check_expr_inner(expr, mode, expected, sink),
            None => {
                let ty = self.check_expr_inner(expr, mode, expected, &mut local_temp_loans);
                self.release_loans(&local_temp_loans);
                ty
            }
        };
        self.expr_types.insert(expr.id(), ty.clone());
        self.expr_modes.insert(expr.id(), mode);
        ty
    }

    fn check_expr_inner(
        &mut self,
        expr: &Expr,
        mode: Mode,
        expected: Option<&Ty>,
        loan_sink: &mut Vec<ActiveLoan>,
    ) -> Ty {
        match expr {
            Expr::IntLit { suffix, span, .. } => self.check_int_lit(*suffix, *span, mode, expected),
            Expr::BoolLit { .. } => Ty::Bool,
            Expr::CharLit { .. } => Ty::Char,
            Expr::ByteLit { .. } => Ty::Int(Signedness::Unsigned, IntWidth::B8),
            Expr::StringLit { .. } => Ty::Ref {
                is_mut: false,
                inner: Box::new(Ty::Str),
            },
            Expr::ByteStringLit { .. } => Ty::Ref {
                is_mut: false,
                inner: Box::new(Ty::Slice(Box::new(Ty::Int(
                    Signedness::Unsigned,
                    IntWidth::B8,
                )))),
            },
            Expr::Unit { .. } => Ty::Unit,

            Expr::Result { span, .. } => {
                if mode == Mode::Exec {
                    self.diags.push(
                        Diagnostic::error(
                            "`result` is only available in `ensures` specifications",
                            *span,
                        )
                        .with_code("E0301"),
                    );
                    return Ty::Error;
                }
                match &self.result_ty {
                    Some(ty) => ty.clone(),
                    None => {
                        self.diags.push(
                            Diagnostic::error("`result` can only be used inside `ensures`", *span)
                                .with_code("E0307"),
                        );
                        Ty::Error
                    }
                }
            }

            Expr::Old {
                expr: inner, span, ..
            } => {
                if mode == Mode::Exec {
                    self.diags.push(
                        Diagnostic::error(
                            "`old(...)` is erased and cannot be used in runtime `Exec` code",
                            *span,
                        )
                        .with_code("E0301"),
                    );
                    return Ty::Error;
                }
                if !self.allow_old {
                    self.diags.push(
                        Diagnostic::error(
                            "`old(...)` cannot be used in `requires` or outside a function body",
                            *span,
                        )
                        .with_code("E0306"),
                    );
                    return Ty::Error;
                }
                self.check_expr(inner, Mode::Spec, None, None)
            }

            Expr::Path {
                id,
                segments,
                generics,
                span,
            } => self.check_path(*id, segments, generics, *span, mode, expected),

            Expr::View {
                expr: inner, span, ..
            } => {
                // `(NI-Var)`: `@` is strictly forbidden in `Exec` mode.
                if mode == Mode::Exec {
                    self.diags.push(
                        Diagnostic::error(
                            "logical view operator `@` is only allowed in `Spec` or `Proof` mode",
                            *span,
                        )
                        .with_code("E0301"),
                    );
                    return Ty::Error;
                }
                // `(NI-View-Canonical)`: viewing a variable directly checks it is not Moved or MutLoan.
                if let Some(local_id) = self.direct_local(inner) {
                    match self.perms[local_id.0 as usize] {
                        PermState::Owned | PermState::SharedLoan { .. } => {}
                        PermState::Moved { moved_at } => {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot observe logical view `@` of moved value",
                                    *span,
                                )
                                .with_code("E0304")
                                .with_label(moved_at, "value was moved here"),
                            );
                            return Ty::Error;
                        }
                        PermState::MutLoan { loaned_at } => {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot observe logical view `@` of variable while it is mutably borrowed",
                                    *span,
                                )
                                .with_code("E0304")
                                .with_label(loaned_at, "active exclusive `&mut` borrow here")
                                .with_note("observe the active `&mut` reference instead until the borrow ends"),
                            );
                            return Ty::Error;
                        }
                    }
                }
                let inner_ty = self.check_expr(inner, mode, None, None);
                inner_ty.view_sort()
            }

            Expr::Unary {
                op, operand, span, ..
            } => self.check_unary(*op, operand, *span, mode, expected, loan_sink),

            Expr::Binary {
                op, lhs, rhs, span, ..
            } => self.check_binary(*op, lhs, rhs, *span, mode),

            Expr::Assign {
                op,
                target,
                value,
                span,
                ..
            } => self.check_assign(*op, target, value, *span, mode),

            Expr::Cast {
                expr: inner,
                ty,
                span,
                ..
            } => {
                let src_ty = self.check_expr(inner, mode, None, None);
                let dst_ty = resolve_type_expr(
                    ty,
                    &self.symbols,
                    self.current_module,
                    &self.active_type_params,
                    true,
                    self.sources,
                    self.interner,
                    self.diags,
                );
                if mode == Mode::Exec && dst_ty.contains_spec_only() {
                    self.diags.push(
                        Diagnostic::error(
                            "cannot cast to erased specification sort in runtime `Exec` code",
                            *span,
                        )
                        .with_code("E0301"),
                    );
                    return Ty::Error;
                }
                if src_ty != Ty::Error
                    && dst_ty != Ty::Error
                    && !(src_ty.is_any_int() && dst_ty.is_any_int())
                    && !(src_ty == Ty::Bool && dst_ty.is_any_int())
                    && !matches!((&src_ty, &dst_ty), (Ty::RawPtr { .. }, Ty::RawPtr { .. }))
                {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "invalid cast from `{}` to `{}`",
                                self.ty_name(&src_ty),
                                self.ty_name(&dst_ty)
                            ),
                            *span,
                        )
                        .with_code("E0310"),
                    );
                    return Ty::Error;
                }
                dst_ty
            }

            Expr::Range {
                start, end, span, ..
            } => {
                let bound_expected = if mode == Mode::Exec {
                    Some(Ty::usize())
                } else {
                    Some(Ty::MathInt)
                };
                if let Some(s) = start {
                    let st = self.check_expr(s, mode, bound_expected.as_ref(), None);
                    if let Some(exp) = &bound_expected {
                        self.expect_compatible(exp, &st, s.span(), mode);
                    }
                }
                if let Some(e) = end {
                    let et = self.check_expr(e, mode, bound_expected.as_ref(), None);
                    if let Some(exp) = &bound_expected {
                        self.expect_compatible(exp, &et, e.span(), mode);
                    }
                }
                let _ = span;
                // Ranges are consumed directly by slicing `base[lo..hi]`.
                Ty::Tuple(vec![Ty::usize(), Ty::usize()])
            }

            Expr::Quantifier {
                binders,
                body,
                span,
                ..
            } => {
                if mode == Mode::Exec {
                    self.diags.push(
                        Diagnostic::error(
                            "quantifiers `forall`/`exists` are only allowed in `Spec` or `Proof` mode",
                            *span,
                        )
                        .with_code("E0301"),
                    );
                    return Ty::Error;
                }
                self.push_scope();
                for b in binders {
                    let b_ty = resolve_type_expr(
                        &b.ty,
                        &self.symbols,
                        self.current_module,
                        &self.active_type_params,
                        true,
                        self.sources,
                        self.interner,
                        self.diags,
                    );
                    self.quant_binder_types.insert(b.span, b_ty.clone());
                    self.bind_local(Some(b.name), b_ty, false, true, b.span);
                }
                let body_ty = self.check_expr(body, Mode::Spec, Some(&Ty::Prop), None);
                self.expect_prop(&body_ty, body.span());
                self.pop_scope();
                Ty::Prop
            }

            Expr::Call {
                id,
                callee,
                args,
                span,
            } => self.check_call(*id, callee, args, *span, mode, expected, loan_sink),

            Expr::MethodCall {
                receiver,
                method,
                args,
                span,
                ..
            } => self.check_method_call(receiver, *method, args, *span, mode),

            Expr::FieldAccess {
                target,
                field,
                span,
                ..
            } => self.check_field_access(target, *field, *span, mode),

            Expr::TupleIndex {
                target,
                index,
                span,
                ..
            } => {
                let target_ty = if let Some(local_id) = self.direct_local(target) {
                    let info_ty = self.locals[local_id.0 as usize].ty.clone();
                    if matches!(info_ty, Ty::Ref { .. }) {
                        self.read_ref_without_moving(local_id, target.id(), target.span(), mode)
                    } else {
                        self.check_expr(target, mode, None, None)
                    }
                } else {
                    self.check_expr(target, mode, None, None)
                };
                self.lookup_tuple_elem(&target_ty, *index, *span)
            }

            Expr::Index {
                target,
                index,
                span,
                ..
            } => self.check_index(target, index, *span, mode),

            Expr::Tuple { elems, .. } => {
                let expected_elems = match expected {
                    Some(Ty::Tuple(es)) if es.len() == elems.len() => Some(es.as_slice()),
                    _ => None,
                };
                let mut tys = Vec::with_capacity(elems.len());
                for (i, e) in elems.iter().enumerate() {
                    let exp = expected_elems.and_then(|es| es.get(i));
                    tys.push(self.check_expr(e, mode, exp, Some(loan_sink)));
                }
                Ty::Tuple(tys)
            }

            Expr::Array { elems, span, .. } => {
                let exp_elem = match expected {
                    Some(Ty::Array(e, _) | Ty::Slice(e)) => Some(e.as_ref()),
                    _ => None,
                };
                if elems.is_empty() {
                    return match exp_elem {
                        Some(e) => Ty::Array(Box::new(e.clone()), 0),
                        None => {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot infer element type of empty array literal",
                                    *span,
                                )
                                .with_code("E0310"),
                            );
                            Ty::Error
                        }
                    };
                }
                let first_ty = self.check_expr(&elems[0], mode, exp_elem, Some(loan_sink));
                for elem in &elems[1..] {
                    let et = self.check_expr(elem, mode, Some(&first_ty), Some(loan_sink));
                    self.expect_compatible(&first_ty, &et, elem.span(), mode);
                }
                Ty::Array(Box::new(first_ty), elems.len() as u64)
            }

            Expr::ArrayRepeat {
                value, count, span, ..
            } => {
                let exp_elem = match expected {
                    Some(Ty::Array(e, _) | Ty::Slice(e)) => Some(e.as_ref()),
                    _ => None,
                };
                let val_ty = self.check_expr(value, mode, exp_elem, Some(loan_sink));
                if !self.is_copy(&val_ty) {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "array repeat element type `{}` must be `Copy`",
                                self.ty_name(&val_ty)
                            ),
                            value.span(),
                        )
                        .with_code("E0401"),
                    );
                }
                let count_ty = self.check_expr(count, mode, Some(&Ty::usize()), None);
                self.expect_compatible(&Ty::usize(), &count_ty, count.span(), mode);
                let len = eval_array_len(count, self.sources, self.diags, *span).unwrap_or(0);
                Ty::Array(Box::new(val_ty), len)
            }

            Expr::StructLit {
                id,
                segments,
                generics,
                fields,
                span,
            } => self.check_struct_lit(
                *id, segments, generics, fields, *span, mode, expected, loan_sink,
            ),

            Expr::Block { block, .. } => self.check_block(block, mode, expected),

            Expr::ProofBlock { block, .. } => {
                // `(NI-Frame)`: proof block executes in `Mode::Proof`, never modifying `perms`.
                let _ = self.check_block(block, Mode::Proof, Some(&Ty::Unit));
                Ty::Unit
            }

            Expr::UnsafeBlock { block, span, .. } => {
                if mode != Mode::Exec {
                    self.diags.push(
                        Diagnostic::error("`unsafe` blocks are only allowed in `Exec` mode", *span)
                            .with_code("E0303"),
                    );
                    return Ty::Error;
                }
                let prev = self.in_unsafe;
                self.in_unsafe = true;
                let ty = self.check_block(block, Mode::Exec, expected);
                self.in_unsafe = prev;
                ty
            }

            Expr::If {
                cond,
                then_block,
                else_branch,
                span,
                ..
            } => {
                // `(NI-Ctrl)`: condition checked strictly in `mode` (`Exec` requires `Ty::Bool`).
                let cond_ty = self.check_expr(cond, mode, Some(&Ty::Bool), None);
                if mode == Mode::Exec {
                    if cond_ty != Ty::Bool && cond_ty != Ty::Error {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "`if` condition in runtime code must be `bool`, found `{}`",
                                    self.ty_name(&cond_ty)
                                ),
                                cond.span(),
                            )
                            .with_code("E0302"),
                        );
                    }
                } else {
                    self.expect_prop(&cond_ty, cond.span());
                }

                let perms_before = self.perms.clone();
                let then_ty = self.check_block(then_block, mode, expected);
                let perms_then = self.perms.clone();

                // Restore only pre-branch permissions while preserving `perms.len() == locals.len()`.
                for (slot, &saved) in self.perms.iter_mut().zip(perms_before.iter()) {
                    *slot = saved;
                }
                let else_ty = match else_branch {
                    Some(ElseBranch::Block(b)) => self.check_block(b, mode, expected),
                    Some(ElseBranch::If(e)) => self.check_expr(e, mode, expected, None),
                    None => Ty::Unit,
                };
                let perms_else = self.perms.clone();

                // Merge affine permissions conservatively across branches.
                self.merge_branch_perms(&perms_then, &perms_else);

                if else_branch.is_none() {
                    if then_ty != Ty::Unit && then_ty != Ty::Never && then_ty != Ty::Error {
                        self.expect_compatible(&Ty::Unit, &then_ty, then_block.span, mode);
                    }
                    Ty::Unit
                } else if then_ty == Ty::Never {
                    else_ty
                } else if else_ty == Ty::Never {
                    then_ty
                } else if self.is_compatible(&then_ty, &else_ty, mode) {
                    if then_ty == Ty::IntVar {
                        else_ty
                    } else {
                        then_ty
                    }
                } else if let Some(exp) = expected
                    && self.is_compatible(exp, &then_ty, mode)
                    && self.is_compatible(exp, &else_ty, mode)
                {
                    exp.clone()
                } else {
                    self.expect_compatible(&then_ty, &else_ty, *span, mode);
                    then_ty
                }
            }

            Expr::While {
                cond,
                contracts,
                body,
                span,
                ..
            } => {
                if mode != Mode::Exec {
                    self.diags.push(
                        Diagnostic::error("`while` loops are only allowed in `Exec` mode", *span)
                            .with_code("E0303"),
                    );
                    return Ty::Error;
                }
                let cond_ty = self.check_expr(cond, Mode::Exec, Some(&Ty::Bool), None);
                if cond_ty != Ty::Bool && cond_ty != Ty::Error {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "`while` condition must be `bool`, found `{}`",
                                self.ty_name(&cond_ty)
                            ),
                            cond.span(),
                        )
                        .with_code("E0302"),
                    );
                }
                self.check_loop_contracts_and_body(contracts, body, *span);
                Ty::Unit
            }

            Expr::Loop {
                contracts,
                body,
                span,
                ..
            } => {
                if mode != Mode::Exec {
                    self.diags.push(
                        Diagnostic::error("`loop` is only allowed in `Exec` mode", *span)
                            .with_code("E0303"),
                    );
                    return Ty::Error;
                }
                self.check_loop_contracts_and_body(contracts, body, *span);
                Ty::Unit
            }

            Expr::Match {
                scrutinee,
                arms,
                span,
                ..
            } => self.check_match(scrutinee, arms, *span, mode, expected),

            Expr::Error { .. } => Ty::Error,
        }
    }

    fn check_loop_contracts_and_body(
        &mut self,
        contracts: &[ContractClause],
        body: &Block,
        span: Span,
    ) {
        let mut has_decreases = false;
        for clause in contracts {
            match clause {
                ContractClause::Invariant { expr, .. } => {
                    let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                    self.expect_prop(&ty, expr.span());
                }
                ContractClause::Decreases { expr, .. } => {
                    has_decreases = true;
                    let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::MathInt), None);
                    if !ty.is_any_int() && ty != Ty::Error {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "`decreases` measure must be an integer, found `{}`",
                                    self.ty_name(&ty)
                                ),
                                expr.span(),
                            )
                            .with_code("E0309"),
                        );
                    }
                }
                _ => {}
            }
        }

        if self.in_sealed_fn && !has_decreases {
            self.diags.push(
                Diagnostic::error(
                    "loops inside `sealed fn` require a `decreases` termination measure",
                    span,
                )
                .with_code("E0308"),
            );
        }

        // Loop ownership discipline: outer `Move` variables must not be consumed by loop body.
        let outer_count = self.locals.len();
        let pre_perms = self.perms.clone();

        self.in_loop_depth += 1;
        let _ = self.check_block(body, Mode::Exec, Some(&Ty::Unit));
        self.in_loop_depth -= 1;

        for idx in 0..outer_count {
            if pre_perms[idx] == PermState::Owned
                && let PermState::Moved { moved_at } = self.perms[idx]
            {
                let name = self.locals[idx]
                    .name
                    .map(|s| self.interner.resolve(s))
                    .unwrap_or("_");
                self.diags.push(
                    Diagnostic::error(
                        format!("outer non-Copy variable `{name}` cannot be moved inside a loop"),
                        moved_at,
                    )
                    .with_code("E0405")
                    .with_label(span, "value would be moved again on the next iteration"),
                );
            }
        }
    }

    fn merge_branch_perms(&mut self, a: &[PermState], b: &[PermState]) {
        let len = self.perms.len().min(a.len()).min(b.len());
        for i in 0..len {
            self.perms[i] = match (a[i], b[i]) {
                (PermState::Moved { moved_at }, _) | (_, PermState::Moved { moved_at }) => {
                    PermState::Moved { moved_at }
                }
                (p, _) => p,
            };
        }
    }

    fn check_int_lit(
        &mut self,
        suffix: Option<IntSuffix>,
        span: Span,
        mode: Mode,
        expected: Option<&Ty>,
    ) -> Ty {
        if let Some(suf) = suffix {
            let ty = match suf {
                IntSuffix::U8 => Ty::Int(Signedness::Unsigned, IntWidth::B8),
                IntSuffix::U16 => Ty::Int(Signedness::Unsigned, IntWidth::B16),
                IntSuffix::U32 => Ty::Int(Signedness::Unsigned, IntWidth::B32),
                IntSuffix::U64 => Ty::Int(Signedness::Unsigned, IntWidth::B64),
                IntSuffix::Usize => Ty::Int(Signedness::Unsigned, IntWidth::Ptr),
                IntSuffix::I8 => Ty::Int(Signedness::Signed, IntWidth::B8),
                IntSuffix::I16 => Ty::Int(Signedness::Signed, IntWidth::B16),
                IntSuffix::I32 => Ty::Int(Signedness::Signed, IntWidth::B32),
                IntSuffix::I64 => Ty::Int(Signedness::Signed, IntWidth::B64),
                IntSuffix::Isize => Ty::Int(Signedness::Signed, IntWidth::Ptr),
                IntSuffix::Int => Ty::MathInt,
                IntSuffix::Nat => Ty::MathNat,
            };
            if mode == Mode::Exec && ty.contains_spec_only() {
                self.diags.push(
                    Diagnostic::error(
                        "mathematical integer literal (`int`/`nat`) cannot be used in runtime `Exec` code",
                        span,
                    )
                    .with_code("E0301"),
                );
                return Ty::Error;
            }
            return ty;
        }
        if let Some(exp) = expected
            && (exp.is_machine_int() || exp.is_math_int())
        {
            return exp.clone();
        }
        if mode.is_erased() {
            Ty::MathInt
        } else {
            Ty::IntVar
        }
    }

    fn resolve_variant_path(
        &mut self,
        segments: &[Symbol],
        span: Span,
    ) -> Option<(EnumId, u32, Option<Vec<Ty>>)> {
        let resolved = self.symbols.resolve_path_in_mod(
            segments,
            self.current_module,
            span,
            self.interner,
            self.diags,
        )?;
        match resolved {
            ResolvedPath::Variant {
                enum_id,
                variant_idx,
                preset_args,
            } => Some((enum_id, variant_idx, preset_args)),
            ResolvedPath::Item { .. } => {
                let path_str = segments
                    .iter()
                    .map(|s| self.interner.resolve(*s))
                    .collect::<Vec<_>>()
                    .join("::");
                self.diags.push(
                    Diagnostic::error(format!("`{path_str}` is not an enum variant"), span)
                        .with_code("E0206"),
                );
                None
            }
        }
    }

    fn check_path(
        &mut self,
        expr_id: ExprId,
        segments: &[Symbol],
        generics: &[GenericArg],
        span: Span,
        mode: Mode,
        expected: Option<&Ty>,
    ) -> Ty {
        if segments.len() == 1 {
            let sym = segments[0];
            if let Some(local_id) = self.lookup_local(sym) {
                self.expr_defs.insert(expr_id, DefId::Local(local_id));
                let info = self.locals[local_id.0 as usize].clone();

                // `(NI-Var)`: ghost variables cannot be read in `Exec` mode.
                if mode == Mode::Exec && info.is_ghost {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "cannot read ghost variable `{}` in runtime `Exec` code",
                                self.interner.resolve(sym)
                            ),
                            span,
                        )
                        .with_code("E0301")
                        .with_label(info.span, "ghost variable declared here"),
                    );
                    return Ty::Error;
                }

                if mode == Mode::Exec {
                    // Affine ownership & borrow check on read/move.
                    let copy = self.is_copy(&info.ty);
                    match self.perms[local_id.0 as usize] {
                        PermState::Owned => {
                            if !copy {
                                self.perms[local_id.0 as usize] =
                                    PermState::Moved { moved_at: span };
                            }
                        }
                        PermState::SharedLoan { loaned_at, .. } => {
                            if !copy {
                                self.diags.push(
                                    Diagnostic::error(
                                        format!(
                                            "cannot move `{}` while it is borrowed",
                                            self.interner.resolve(sym)
                                        ),
                                        span,
                                    )
                                    .with_code("E0403")
                                    .with_label(loaned_at, "active borrow here"),
                                );
                                return Ty::Error;
                            }
                        }
                        PermState::MutLoan { loaned_at } => {
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "cannot use `{}` while it is mutably borrowed",
                                        self.interner.resolve(sym)
                                    ),
                                    span,
                                )
                                .with_code("E0404")
                                .with_label(loaned_at, "active exclusive `&mut` borrow here"),
                            );
                            return Ty::Error;
                        }
                        PermState::Moved { moved_at } => {
                            self.diags.push(
                                Diagnostic::error(
                                    format!("use of moved value `{}`", self.interner.resolve(sym)),
                                    span,
                                )
                                .with_code("E0401")
                                .with_label(moved_at, "value moved here"),
                            );
                            return Ty::Error;
                        }
                    }
                }
                return info.ty;
            }
        }

        let Some(resolved) = self.symbols.resolve_path_in_mod(
            segments,
            self.current_module,
            span,
            self.interner,
            self.diags,
        ) else {
            return Ty::Error;
        };

        match resolved {
            ResolvedPath::Variant {
                enum_id: eid,
                variant_idx: v_idx,
                preset_args,
            } => {
                self.expr_defs.insert(expr_id, DefId::Variant(eid, v_idx));
                let edef = self.symbols.enums[eid.0 as usize].clone();
                let vdef = &edef.variants[v_idx as usize];
                if !vdef.fields.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "tuple variant `{}::{}` requires {} argument(s)",
                                self.symbols.enum_display_name(eid, self.interner),
                                self.interner.resolve(vdef.name),
                                vdef.fields.len()
                            ),
                            span,
                        )
                        .with_code("E0312"),
                    );
                    return Ty::Error;
                }
                let type_params = edef.type_params.clone();
                let enum_name = self.symbols.enum_display_name(eid, self.interner);
                let mut slots = self.seed_explicit_type_args(
                    &type_params,
                    generics,
                    preset_args,
                    &enum_name,
                    span,
                );
                // Step B: expected target type seeding.
                if let Some(exp) = expected {
                    let pattern = Ty::Enum(eid, identity_params(&type_params));
                    unify_param_pattern(&pattern, exp, &mut slots, mode);
                }
                let final_args = self.finalize_type_args(
                    &type_params,
                    slots,
                    mode,
                    mode == Mode::Exec,
                    &enum_name,
                    span,
                );
                if !final_args.is_empty() {
                    self.expr_type_args.insert(expr_id, final_args.clone());
                }
                Ty::Enum(eid, final_args)
            }
            ResolvedPath::Item { def, .. } => {
                self.expr_defs.insert(expr_id, def);
                let path_str = segments
                    .iter()
                    .map(|s| self.interner.resolve(*s))
                    .collect::<Vec<_>>()
                    .join("::");
                match def {
                    DefId::Const(cid) => self.symbols.consts[cid.0 as usize].ty.clone(),
                    DefId::Fn(_) | DefId::Theorem(_) | DefId::Axiom(_) => {
                        // Callable items are resolved cleanly inside `check_call`.
                        Ty::Unit
                    }
                    DefId::Module(_) => {
                        self.diags.push(
                            Diagnostic::error(
                                format!("`{path_str}` is a module, not a value"),
                                span,
                            )
                            .with_code("E0206"),
                        );
                        Ty::Error
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(format!("`{path_str}` is a type, not a value"), span)
                                .with_code("E0206"),
                        );
                        Ty::Error
                    }
                }
            }
        }
    }

    fn check_unary(
        &mut self,
        op: UnaryOp,
        operand: &Expr,
        span: Span,
        mode: Mode,
        expected: Option<&Ty>,
        loan_sink: &mut Vec<ActiveLoan>,
    ) -> Ty {
        match op {
            UnaryOp::Neg => {
                let ty = self.check_expr(operand, mode, expected, None);
                if ty == Ty::Error {
                    return Ty::Error;
                }
                if matches!(ty, Ty::Int(Signedness::Unsigned, _)) {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "cannot negate unsigned integer type `{}`",
                                self.ty_name(&ty)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    return Ty::Error;
                }
                if !ty.is_any_int() {
                    self.diags.push(
                        Diagnostic::error(
                            format!("cannot apply unary `-` to `{}`", self.ty_name(&ty)),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    return Ty::Error;
                }
                ty
            }
            UnaryOp::Not => {
                let ty = self.check_expr(operand, mode, expected, None);
                if ty == Ty::Error {
                    return Ty::Error;
                }
                if ty.is_bool_or_prop() || ty.is_machine_int() || ty == Ty::IntVar {
                    ty
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            format!("cannot apply `!` to `{}`", self.ty_name(&ty)),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    Ty::Error
                }
            }
            UnaryOp::Deref => {
                // Dereferencing a local `&mut T` or `&T` does not move the reference itself.
                let ty = if let Some(local_id) = self.direct_local(operand) {
                    self.read_ref_without_moving(local_id, operand.id(), operand.span(), mode)
                } else {
                    self.check_expr(operand, mode, None, None)
                };
                match ty {
                    Ty::Ref { inner, .. } => *inner,
                    Ty::RawPtr { inner, .. } => {
                        if mode == Mode::Exec && !self.in_unsafe {
                            self.diags.push(
                                Diagnostic::error(
                                    "dereferencing raw pointer requires an `unsafe` block or `unsafe fn`",
                                    span,
                                )
                                .with_code("E0406"),
                            );
                        }
                        *inner
                    }
                    Ty::Error => Ty::Error,
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                format!("cannot dereference `{}`", self.ty_name(&ty)),
                                span,
                            )
                            .with_code("E0310"),
                        );
                        Ty::Error
                    }
                }
            }
            UnaryOp::Ref | UnaryOp::RefMut => {
                let is_mut = op == UnaryOp::RefMut;
                if mode != Mode::Exec && is_mut {
                    self.diags.push(
                        Diagnostic::error(
                            "cannot take mutable reference `&mut` in `Spec` or `Proof` mode",
                            span,
                        )
                        .with_code("E0303"),
                    );
                    return Ty::Error;
                }

                // Direct borrow of a local variable `&x` / `&mut x`.
                if let Some(local_id) = self.direct_local(operand) {
                    let info = self.locals[local_id.0 as usize].clone();
                    self.expr_defs.insert(operand.id(), DefId::Local(local_id));
                    self.expr_types.insert(operand.id(), info.ty.clone());
                    self.expr_modes.insert(operand.id(), mode);

                    if mode == Mode::Exec {
                        if info.is_ghost {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot borrow ghost variable in runtime `Exec` code",
                                    span,
                                )
                                .with_code("E0301"),
                            );
                            return Ty::Error;
                        }
                        if is_mut && !info.is_mut {
                            let name = info.name.map(|s| self.interner.resolve(s)).unwrap_or("_");
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "cannot borrow `{name}` as mutable because it is not declared `mut`"
                                    ),
                                    span,
                                )
                                .with_code("E0402")
                                .with_label(info.span, "consider changing this to `let mut`"),
                            );
                            return Ty::Error;
                        }
                        match self.perms[local_id.0 as usize] {
                            PermState::Owned => {
                                if is_mut {
                                    self.perms[local_id.0 as usize] =
                                        PermState::MutLoan { loaned_at: span };
                                } else {
                                    self.perms[local_id.0 as usize] = PermState::SharedLoan {
                                        count: 1,
                                        loaned_at: span,
                                    };
                                }
                                loan_sink.push(ActiveLoan {
                                    target: local_id,
                                    is_mut,
                                });
                            }
                            PermState::SharedLoan { count, loaned_at } => {
                                if is_mut {
                                    self.diags.push(
                                        Diagnostic::error(
                                            "cannot borrow mutably while an immutable borrow is active",
                                            span,
                                        )
                                        .with_code("E0403")
                                        .with_label(loaned_at, "immutable borrow occurs here"),
                                    );
                                    return Ty::Error;
                                }
                                self.perms[local_id.0 as usize] = PermState::SharedLoan {
                                    count: count + 1,
                                    loaned_at,
                                };
                                loan_sink.push(ActiveLoan {
                                    target: local_id,
                                    is_mut: false,
                                });
                            }
                            PermState::MutLoan { loaned_at } => {
                                self.diags.push(
                                    Diagnostic::error(
                                        "cannot borrow variable while an exclusive `&mut` borrow is active",
                                        span,
                                    )
                                    .with_code("E0404")
                                    .with_label(loaned_at, "first exclusive `&mut` borrow occurs here"),
                                );
                                return Ty::Error;
                            }
                            PermState::Moved { moved_at } => {
                                self.diags.push(
                                    Diagnostic::error("cannot borrow moved value", span)
                                        .with_code("E0401")
                                        .with_label(moved_at, "value moved here"),
                                );
                                return Ty::Error;
                            }
                        }
                    }

                    return Ty::Ref {
                        is_mut,
                        inner: Box::new(info.ty),
                    };
                }

                // Borrow of a non-variable place (e.g. `&buf[lo..hi]`, `&s.field`, `&&x`)
                // or a temporary rvalue (`&[1, 2, 3]`, `&[0u8; 8]`).
                let inner_expected = match expected {
                    Some(Ty::Ref { inner, .. }) => Some(inner.as_ref()),
                    _ => None,
                };

                if let Some(root_id) = self.place_root_local(operand)
                    && mode == Mode::Exec
                {
                    let root_info = self.locals[root_id.0 as usize].clone();
                    if root_info.is_ghost {
                        self.diags.push(
                            Diagnostic::error(
                                "cannot borrow ghost variable in runtime `Exec` code",
                                span,
                            )
                            .with_code("E0301"),
                        );
                        return Ty::Error;
                    }
                    match self.perms[root_id.0 as usize] {
                        PermState::Owned => {}
                        PermState::SharedLoan { loaned_at, .. } => {
                            if is_mut {
                                self.diags.push(
                                    Diagnostic::error(
                                        "cannot borrow mutably while an immutable borrow is active",
                                        span,
                                    )
                                    .with_code("E0403")
                                    .with_label(loaned_at, "immutable borrow occurs here"),
                                );
                                return Ty::Error;
                            }
                        }
                        PermState::MutLoan { loaned_at } => {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot borrow variable while an exclusive `&mut` borrow is active",
                                    span,
                                )
                                .with_code("E0404")
                                .with_label(
                                    loaned_at,
                                    "first exclusive `&mut` borrow occurs here",
                                ),
                            );
                            return Ty::Error;
                        }
                        PermState::Moved { moved_at } => {
                            self.diags.push(
                                Diagnostic::error("cannot borrow moved value", span)
                                    .with_code("E0401")
                                    .with_label(moved_at, "value moved here"),
                            );
                            return Ty::Error;
                        }
                    }

                    // Check the place expression without prematurely moving `root_id`
                    // (e.g. `&s.field` on a non-Copy struct `s`).
                    let saved_perm = self.perms[root_id.0 as usize];
                    if matches!(saved_perm, PermState::SharedLoan { .. }) {
                        self.perms[root_id.0 as usize] = PermState::Owned;
                    }
                    let inner_ty = self.check_expr(operand, mode, inner_expected, Some(loan_sink));
                    self.perms[root_id.0 as usize] = saved_perm;

                    if inner_ty == Ty::Error {
                        return Ty::Error;
                    }

                    if is_mut && !self.place_is_mutable(operand, root_id) {
                        let name = root_info
                            .name
                            .map(|s| self.interner.resolve(s))
                            .unwrap_or("_");
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "cannot borrow `{name}` as mutable because it is not mutable"
                                ),
                                span,
                            )
                            .with_code("E0402")
                            .with_label(root_info.span, "consider declaring this `mut`"),
                        );
                        return Ty::Error;
                    }

                    match self.perms[root_id.0 as usize] {
                        PermState::Owned => {
                            if is_mut {
                                self.perms[root_id.0 as usize] =
                                    PermState::MutLoan { loaned_at: span };
                            } else {
                                self.perms[root_id.0 as usize] = PermState::SharedLoan {
                                    count: 1,
                                    loaned_at: span,
                                };
                            }
                            loan_sink.push(ActiveLoan {
                                target: root_id,
                                is_mut,
                            });
                        }
                        PermState::SharedLoan { count, loaned_at } => {
                            self.perms[root_id.0 as usize] = PermState::SharedLoan {
                                count: count + 1,
                                loaned_at,
                            };
                            loan_sink.push(ActiveLoan {
                                target: root_id,
                                is_mut: false,
                            });
                        }
                        _ => {}
                    }

                    return Ty::Ref {
                        is_mut,
                        inner: Box::new(inner_ty),
                    };
                }

                let inner_ty = self.check_expr(operand, mode, inner_expected, Some(loan_sink));
                Ty::Ref {
                    is_mut,
                    inner: Box::new(inner_ty),
                }
            }
        }
    }

    fn read_ref_without_moving(
        &mut self,
        local_id: LocalId,
        expr_id: ExprId,
        span: Span,
        mode: Mode,
    ) -> Ty {
        let info = self.locals[local_id.0 as usize].clone();
        self.expr_defs.insert(expr_id, DefId::Local(local_id));
        self.expr_types.insert(expr_id, info.ty.clone());
        self.expr_modes.insert(expr_id, mode);

        if mode == Mode::Exec {
            if info.is_ghost {
                self.diags.push(
                    Diagnostic::error("cannot access ghost variable in `Exec` mode", span)
                        .with_code("E0301"),
                );
                return Ty::Error;
            }
            match self.perms[local_id.0 as usize] {
                PermState::Owned | PermState::SharedLoan { .. } => {}
                PermState::MutLoan { loaned_at } => {
                    self.diags.push(
                        Diagnostic::error(
                            "cannot access reference while it is mutably borrowed",
                            span,
                        )
                        .with_code("E0404")
                        .with_label(loaned_at, "active `&mut` borrow here"),
                    );
                    return Ty::Error;
                }
                PermState::Moved { moved_at } => {
                    self.diags.push(
                        Diagnostic::error("use of moved reference", span)
                            .with_code("E0401")
                            .with_label(moved_at, "value moved here"),
                    );
                    return Ty::Error;
                }
            }
        }
        info.ty
    }

    fn check_binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span, mode: Mode) -> Ty {
        match op {
            BinOp::Implies | BinOp::Iff => {
                if mode == Mode::Exec {
                    self.diags.push(
                        Diagnostic::error(
                            "logical implication/equivalence (`==>`/`<==>`) is only allowed in `Spec` or `Proof` mode",
                            span,
                        )
                        .with_code("E0301"),
                    );
                    return Ty::Error;
                }
                let lt = self.check_expr(lhs, mode, Some(&Ty::Prop), None);
                let rt = self.check_expr(rhs, mode, Some(&Ty::Prop), None);
                self.expect_prop(&lt, lhs.span());
                self.expect_prop(&rt, rhs.span());
                Ty::Prop
            }

            BinOp::And | BinOp::Or => {
                let expected = if mode == Mode::Exec {
                    Ty::Bool
                } else {
                    Ty::Prop
                };
                let lt = self.check_expr(lhs, mode, Some(&expected), None);
                let rt = self.check_expr(rhs, mode, Some(&expected), None);
                if mode == Mode::Exec {
                    self.expect_compatible(&Ty::Bool, &lt, lhs.span(), mode);
                    self.expect_compatible(&Ty::Bool, &rt, rhs.span(), mode);
                    Ty::Bool
                } else {
                    self.expect_prop(&lt, lhs.span());
                    self.expect_prop(&rt, rhs.span());
                    if lt == Ty::Bool && rt == Ty::Bool {
                        Ty::Bool
                    } else {
                        Ty::Prop
                    }
                }
            }

            BinOp::Eq | BinOp::Ne => {
                let lt = self.check_expr(lhs, mode, None, None);
                let rt = self.check_expr(rhs, mode, Some(&lt), None);
                let unified = self.unify_operands(&lt, &rt, span, mode);
                if mode == Mode::Exec && unified != Ty::Error {
                    let allowed = match &unified {
                        Ty::Int(_, _) | Ty::IntVar | Ty::Bool | Ty::Char | Ty::RawPtr { .. } => {
                            true
                        }
                        Ty::Enum(eid, _) => self.symbols.enums[eid.0 as usize].is_unit_only(),
                        _ => false,
                    };
                    if !allowed {
                        let msg = if let Ty::Enum(eid, _) = unified {
                            format!(
                                "equality (`==`/`!=`) is only supported on unit-only enums in runtime `Exec` code; use `match` for `{}`",
                                self.symbols.enum_name(eid, self.interner)
                            )
                        } else {
                            format!(
                                "equality (`==`/`!=`) is not supported on `{}` in runtime `Exec` code",
                                self.ty_name(&unified)
                            )
                        };
                        self.diags
                            .push(Diagnostic::error(msg, span).with_code("E0310"));
                    }
                }
                if mode == Mode::Exec {
                    Ty::Bool
                } else {
                    Ty::Prop
                }
            }

            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let lt = self.check_expr(lhs, mode, None, None);
                let rt = self.check_expr(rhs, mode, Some(&lt), None);
                let unified = self.unify_operands(&lt, &rt, span, mode);
                if unified != Ty::Error && !unified.is_any_int() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "ordering comparison requires integer operands, found `{}`",
                                self.ty_name(&unified)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                }
                if mode == Mode::Exec {
                    Ty::Bool
                } else {
                    Ty::Prop
                }
            }

            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let lt = self.check_expr(lhs, mode, None, None);
                let rt = self.check_expr(rhs, mode, Some(&lt), None);
                let unified = self.unify_operands(&lt, &rt, span, mode);
                if unified != Ty::Error && !unified.is_any_int() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "arithmetic operator requires integer operands, found `{}`",
                                self.ty_name(&unified)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    return Ty::Error;
                }
                unified
            }

            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let lt = self.check_expr(lhs, mode, None, None);
                let rt = self.check_expr(rhs, mode, Some(&lt), None);
                let unified = self.unify_operands(&lt, &rt, span, mode);
                if unified != Ty::Error && !unified.is_machine_int() && unified != Ty::IntVar {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "bitwise operator requires machine integer operands, found `{}`",
                                self.ty_name(&unified)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    return Ty::Error;
                }
                unified
            }

            BinOp::Shl | BinOp::Shr => {
                let lt = self.check_expr(lhs, mode, None, None);
                let rt = self.check_expr(rhs, mode, Some(&Ty::u32()), None);
                if lt != Ty::Error && !lt.is_machine_int() && lt != Ty::IntVar {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "shift LHS must be a machine integer, found `{}`",
                                self.ty_name(&lt)
                            ),
                            lhs.span(),
                        )
                        .with_code("E0310"),
                    );
                    return Ty::Error;
                }
                self.expect_compatible(&Ty::u32(), &rt, rhs.span(), mode);
                lt
            }
        }
    }

    fn check_assign(
        &mut self,
        op: AssignOp,
        target: &Expr,
        value: &Expr,
        span: Span,
        mode: Mode,
    ) -> Ty {
        // `(NI-Frame)`: mutation is strictly forbidden in `Spec` and `Proof`.
        if mode != Mode::Exec {
            self.diags.push(
                Diagnostic::error(
                    "mutation/assignment is forbidden in `Spec` and `Proof` mode",
                    span,
                )
                .with_code("E0303"),
            );
            return Ty::Error;
        }

        let target_ty = self.check_mutable_place(target, span);
        let val_ty = self.check_expr(value, Mode::Exec, Some(&target_ty), None);

        if matches!(op, AssignOp::ShlAssign | AssignOp::ShrAssign) {
            self.expect_compatible(&Ty::u32(), &val_ty, value.span(), Mode::Exec);
        } else {
            self.expect_compatible(&target_ty, &val_ty, value.span(), Mode::Exec);
        }

        Ty::Unit
    }

    /// Validate that `place` is a mutable lvalue (and not currently borrowed),
    /// always recording `expr_types` and `expr_modes` for `place`.
    fn check_mutable_place(&mut self, place: &Expr, assign_span: Span) -> Ty {
        let ty = self.check_mutable_place_inner(place, assign_span);
        self.expr_types.insert(place.id(), ty.clone());
        self.expr_modes.insert(place.id(), Mode::Exec);
        ty
    }

    fn check_mutable_place_inner(&mut self, place: &Expr, assign_span: Span) -> Ty {
        match place {
            Expr::Path {
                id, segments, span, ..
            } if segments.len() == 1 => {
                let sym = segments[0];
                let Some(local_id) = self.lookup_local(sym) else {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "cannot assign to unresolved `{}`",
                                self.interner.resolve(sym)
                            ),
                            *span,
                        )
                        .with_code("E0206"),
                    );
                    return Ty::Error;
                };
                self.expr_defs.insert(*id, DefId::Local(local_id));
                let info = self.locals[local_id.0 as usize].clone();

                if info.is_ghost {
                    self.diags.push(
                        Diagnostic::error("cannot mutate ghost variable in `Exec` mode", *span)
                            .with_code("E0301"),
                    );
                    return Ty::Error;
                }
                if !info.is_mut {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "cannot assign to immutable variable `{}`",
                                self.interner.resolve(sym)
                            ),
                            assign_span,
                        )
                        .with_code("E0402")
                        .with_label(info.span, "consider declaring this `mut`"),
                    );
                    return Ty::Error;
                }
                match self.perms[local_id.0 as usize] {
                    PermState::Owned => {}
                    PermState::Moved { .. } => {
                        // Reinitializing a moved `mut` variable restores `Owned`.
                        self.perms[local_id.0 as usize] = PermState::Owned;
                    }
                    PermState::SharedLoan { loaned_at, .. } => {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "cannot assign to `{}` while it is borrowed",
                                    self.interner.resolve(sym)
                                ),
                                assign_span,
                            )
                            .with_code("E0403")
                            .with_label(loaned_at, "active borrow here"),
                        );
                        return Ty::Error;
                    }
                    PermState::MutLoan { loaned_at } => {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "cannot assign to `{}` while it is mutably borrowed",
                                    self.interner.resolve(sym)
                                ),
                                assign_span,
                            )
                            .with_code("E0404")
                            .with_label(loaned_at, "active `&mut` borrow here"),
                        );
                        return Ty::Error;
                    }
                }
                info.ty
            }

            // `*acc = expr` (requires `acc: &mut T` or `unsafe` `*mut T`).
            Expr::Unary {
                op: UnaryOp::Deref,
                operand,
                span,
                ..
            } => {
                let ptr_ty = if let Some(local_id) = self.direct_local(operand) {
                    self.read_ref_without_moving(local_id, operand.id(), operand.span(), Mode::Exec)
                } else {
                    self.check_expr(operand, Mode::Exec, None, None)
                };
                match ptr_ty {
                    Ty::Ref {
                        is_mut: true,
                        inner,
                    } => *inner,
                    Ty::Ref { is_mut: false, .. } => {
                        self.diags.push(
                            Diagnostic::error(
                                "cannot assign through immutable `&` reference",
                                *span,
                            )
                            .with_code("E0402"),
                        );
                        Ty::Error
                    }
                    Ty::RawPtr {
                        is_mut: true,
                        inner,
                    } => {
                        if !self.in_unsafe {
                            self.diags.push(
                                Diagnostic::error(
                                    "writing through raw pointer `*mut` requires `unsafe`",
                                    *span,
                                )
                                .with_code("E0406"),
                            );
                        }
                        *inner
                    }
                    Ty::RawPtr { is_mut: false, .. } => {
                        self.diags.push(
                            Diagnostic::error("cannot assign through `*const` pointer", *span)
                                .with_code("E0402"),
                        );
                        Ty::Error
                    }
                    Ty::Error => Ty::Error,
                    _ => {
                        self.diags.push(
                            Diagnostic::error("invalid dereference assignment target", *span)
                                .with_code("E0310"),
                        );
                        Ty::Error
                    }
                }
            }

            // `buf[i] = expr` (valid on `mut` `[T; N]` or `&mut [T]` / `&mut [T; N]`).
            Expr::Index {
                target,
                index,
                span,
                ..
            } => {
                let idx_ty = self.check_expr(index, Mode::Exec, Some(&Ty::usize()), None);
                self.expect_compatible(&Ty::usize(), &idx_ty, index.span(), Mode::Exec);

                // If `target` is a local `&mut [T]` / `&mut [T; N]`, read without moving it!
                if let Some(local_id) = self.direct_local(target) {
                    let info = self.locals[local_id.0 as usize].clone();
                    if let Ty::Ref { is_mut, inner } = &info.ty {
                        let _ = self.read_ref_without_moving(
                            local_id,
                            target.id(),
                            target.span(),
                            Mode::Exec,
                        );
                        if !*is_mut {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot assign into immutable slice reference `&[T]`",
                                    *span,
                                )
                                .with_code("E0402"),
                            );
                            return Ty::Error;
                        }
                        return match inner.as_ref() {
                            Ty::Slice(e) | Ty::Array(e, _) => e.as_ref().clone(),
                            _ => Ty::Error,
                        };
                    }
                }

                let base_ty = self.check_mutable_place(target, assign_span);
                match base_ty {
                    Ty::Array(e, _) | Ty::Slice(e) => *e,
                    Ty::Ref {
                        is_mut: true,
                        inner,
                    } => match *inner {
                        Ty::Slice(e) | Ty::Array(e, _) => *e,
                        Ty::Error => Ty::Error,
                        other => {
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "cannot index-assign into `&mut {}`",
                                        self.ty_name(&other)
                                    ),
                                    *span,
                                )
                                .with_code("E0310"),
                            );
                            Ty::Error
                        }
                    },
                    Ty::Ref { is_mut: false, .. } => {
                        self.diags.push(
                            Diagnostic::error(
                                "cannot assign into immutable slice reference `&[T]`",
                                *span,
                            )
                            .with_code("E0402"),
                        );
                        Ty::Error
                    }
                    Ty::Error => Ty::Error,
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                format!("cannot index-assign into `{}`", self.ty_name(&base_ty)),
                                *span,
                            )
                            .with_code("E0310"),
                        );
                        Ty::Error
                    }
                }
            }

            // `s.field = expr` (supports auto-deref through `s: &mut Struct`).
            Expr::FieldAccess {
                target,
                field,
                span,
                ..
            } => {
                if let Some(local_id) = self.direct_local(target) {
                    let info = self.locals[local_id.0 as usize].clone();
                    if let Ty::Ref { is_mut, inner } = &info.ty {
                        let _ = self.read_ref_without_moving(
                            local_id,
                            target.id(),
                            target.span(),
                            Mode::Exec,
                        );
                        if !*is_mut {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot assign to field through immutable `&` reference",
                                    *span,
                                )
                                .with_code("E0402"),
                            );
                            return Ty::Error;
                        }
                        return self.lookup_struct_field(inner, *field, *span);
                    }
                }

                let base_ty = self.check_mutable_place(target, assign_span);
                match &base_ty {
                    Ty::Ref { is_mut: false, .. } => {
                        self.diags.push(
                            Diagnostic::error(
                                "cannot assign to field through immutable `&` reference",
                                *span,
                            )
                            .with_code("E0402"),
                        );
                        Ty::Error
                    }
                    _ => self.lookup_struct_field(&base_ty, *field, *span),
                }
            }

            // `t.0 = expr` (supports auto-deref through `t: &mut (A, B)`).
            Expr::TupleIndex {
                target,
                index,
                span,
                ..
            } => {
                if let Some(local_id) = self.direct_local(target) {
                    let info = self.locals[local_id.0 as usize].clone();
                    if let Ty::Ref { is_mut, inner } = &info.ty {
                        let _ = self.read_ref_without_moving(
                            local_id,
                            target.id(),
                            target.span(),
                            Mode::Exec,
                        );
                        if !*is_mut {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot assign to tuple element through immutable `&` reference",
                                    *span,
                                )
                                .with_code("E0402"),
                            );
                            return Ty::Error;
                        }
                        return self.lookup_tuple_elem(inner, *index, *span);
                    }
                }

                let base_ty = self.check_mutable_place(target, assign_span);
                match &base_ty {
                    Ty::Ref { is_mut: false, .. } => {
                        self.diags.push(
                            Diagnostic::error(
                                "cannot assign to tuple element through immutable `&` reference",
                                *span,
                            )
                            .with_code("E0402"),
                        );
                        Ty::Error
                    }
                    _ => self.lookup_tuple_elem(&base_ty, *index, *span),
                }
            }

            _ => {
                self.diags.push(
                    Diagnostic::error("invalid assignment target", assign_span).with_code("E0310"),
                );
                Ty::Error
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_struct_lit(
        &mut self,
        expr_id: ExprId,
        segments: &[Symbol],
        generics: &[GenericArg],
        fields: &[StructLitField],
        span: Span,
        mode: Mode,
        expected: Option<&Ty>,
        loan_sink: &mut Vec<ActiveLoan>,
    ) -> Ty {
        let Some(resolved) = self.symbols.resolve_path_in_mod(
            segments,
            self.current_module,
            span,
            self.interner,
            self.diags,
        ) else {
            return Ty::Error;
        };
        let (sid, preset_args) = match resolved {
            ResolvedPath::Item {
                def: DefId::Struct(sid),
                ..
            } => (sid, None),
            ResolvedPath::Item {
                def: DefId::TypeAlias(aid),
                ..
            } => {
                let alias = &self.symbols.type_aliases[aid.0 as usize];
                match &alias.ty {
                    Ty::Struct(sid, args) => {
                        let preset = if alias.type_params.is_empty() && !args.is_empty() {
                            Some(args.clone())
                        } else {
                            None
                        };
                        (*sid, preset)
                    }
                    _ => {
                        let path_str = segments
                            .iter()
                            .map(|s| self.interner.resolve(*s))
                            .collect::<Vec<_>>()
                            .join("::");
                        self.diags.push(
                            Diagnostic::error(format!("`{path_str}` is not a struct"), span)
                                .with_code("E0206"),
                        );
                        return Ty::Error;
                    }
                }
            }
            _ => {
                let path_str = segments
                    .iter()
                    .map(|s| self.interner.resolve(*s))
                    .collect::<Vec<_>>()
                    .join("::");
                self.diags.push(
                    Diagnostic::error(format!("`{path_str}` is not a struct"), span)
                        .with_code("E0206"),
                );
                return Ty::Error;
            }
        };
        self.expr_defs.insert(expr_id, DefId::Struct(sid));
        let sdef = self.symbols.structs[sid.0 as usize].clone();
        let struct_name = self.symbols.struct_display_name(sid, self.interner);
        let type_params = sdef.type_params.clone();

        let mut slots =
            self.seed_explicit_type_args(&type_params, generics, preset_args, &struct_name, span);

        // Step A: read-only peek pre-pass over field value expressions.
        if !type_params.is_empty() {
            for f in fields {
                if let Some(def_f) = sdef.fields.iter().find(|df| df.name == f.name)
                    && let Some(peeked) = self.peek_arg_ty(&f.value, mode)
                {
                    unify_param_pattern(&def_f.ty, &peeked, &mut slots, mode);
                }
            }
        }

        // Step B: expected target type seeding.
        if let Some(exp) = expected
            && !type_params.is_empty()
        {
            let pattern = Ty::Struct(sid, identity_params(&type_params));
            unify_param_pattern(&pattern, exp, &mut slots, mode);
        }

        // Step C: left-to-right field checking with partial substitution.
        let mut seen = vec![false; sdef.fields.len()];
        let mut checked_fields: Vec<(Ty, Ty, Span)> = Vec::with_capacity(fields.len());
        for f in fields {
            if let Some((idx, def_f)) = sdef
                .fields
                .iter()
                .enumerate()
                .find(|(_, df)| df.name == f.name)
            {
                if !self
                    .symbols
                    .is_visible(def_f.vis, sdef.module, self.current_module)
                {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "field `{}` of struct `{struct_name}` is private",
                                self.interner.resolve(f.name)
                            ),
                            f.span,
                        )
                        .with_code("E0210")
                        .with_label(def_f.span, "private field declared here"),
                    );
                }
                if seen[idx] {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "duplicate field `{}` in struct literal",
                                self.interner.resolve(f.name)
                            ),
                            f.span,
                        )
                        .with_code("E0311"),
                    );
                }
                seen[idx] = true;
                let exp_f = partial_subst(&def_f.ty, &slots);
                let val_ty = self.check_expr(&f.value, mode, exp_f.as_ref(), Some(loan_sink));
                if !type_params.is_empty() {
                    unify_param_pattern(&def_f.ty, &val_ty, &mut slots, mode);
                }
                checked_fields.push((def_f.ty.clone(), val_ty, f.value.span()));
            } else {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "struct `{}` has no field `{}`",
                            struct_name,
                            self.interner.resolve(f.name)
                        ),
                        f.span,
                    )
                    .with_code("E0311"),
                );
            }
        }
        for (idx, was_seen) in seen.iter().enumerate() {
            if !was_seen {
                let def_f = &sdef.fields[idx];
                if !self
                    .symbols
                    .is_visible(def_f.vis, sdef.module, self.current_module)
                {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "cannot construct struct `{struct_name}` because field `{}` is private",
                                self.interner.resolve(def_f.name)
                            ),
                            span,
                        )
                        .with_code("E0210")
                        .with_label(def_f.span, "private field declared here"),
                    );
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "missing field `{}` in initializer of `{}`",
                                self.interner.resolve(def_f.name),
                                struct_name
                            ),
                            span,
                        )
                        .with_code("E0311"),
                    );
                }
            }
        }

        // Step D: finalize type args & check compatibility of all fields.
        let final_args = self.finalize_type_args(
            &type_params,
            slots,
            mode,
            mode == Mode::Exec,
            &struct_name,
            span,
        );
        for (def_ty, val_ty, val_span) in checked_fields {
            let expected_ty = def_ty.subst(&final_args);
            self.expect_compatible(&expected_ty, &val_ty, val_span, mode);
        }
        if !final_args.is_empty() {
            self.expr_type_args.insert(expr_id, final_args.clone());
        }
        Ty::Struct(sid, final_args)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_call(
        &mut self,
        call_id: ExprId,
        callee: &Expr,
        args: &[Expr],
        span: Span,
        mode: Mode,
        expected: Option<&Ty>,
        loan_sink: &mut Vec<ActiveLoan>,
    ) -> Ty {
        let Expr::Path {
            id,
            segments,
            generics,
            ..
        } = callee
        else {
            self.diags.push(
                Diagnostic::error(
                    "only direct named function/theorem calls are supported in Sigillum v0",
                    span,
                )
                .with_code("E0310"),
            );
            return Ty::Error;
        };

        let Some(resolved) = self.symbols.resolve_path_in_mod(
            segments,
            self.current_module,
            callee.span(),
            self.interner,
            self.diags,
        ) else {
            return Ty::Error;
        };

        let (def, def_span) = match resolved {
            ResolvedPath::Variant {
                enum_id: eid,
                variant_idx: v_idx,
                preset_args,
            } => {
                self.expr_defs.insert(*id, DefId::Variant(eid, v_idx));
                self.expr_modes.insert(*id, mode);

                let edef = self.symbols.enums[eid.0 as usize].clone();
                let enum_name = self.symbols.enum_display_name(eid, self.interner);
                let vdef = edef.variants[v_idx as usize].clone();
                let var_name = self.interner.resolve(vdef.name).to_string();

                if vdef.fields.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "unit variant `{enum_name}::{var_name}` does not take arguments"
                            ),
                            span,
                        )
                        .with_code("E0312"),
                    );
                    return Ty::Error;
                }
                if vdef.fields.len() != args.len() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "variant `{enum_name}::{var_name}` expects {} argument(s), found {}",
                                vdef.fields.len(),
                                args.len()
                            ),
                            span,
                        )
                        .with_code("E0312"),
                    );
                }

                let type_params = edef.type_params.clone();
                let mut slots = self.seed_explicit_type_args(
                    &type_params,
                    generics,
                    preset_args,
                    &enum_name,
                    span,
                );

                // Step A: read-only peek pre-pass over variant arguments.
                if !type_params.is_empty() {
                    for (field_ty, arg) in vdef.fields.iter().zip(args.iter()) {
                        if let Some(peeked) = self.peek_arg_ty(arg, mode) {
                            unify_param_pattern(field_ty, &peeked, &mut slots, mode);
                        }
                    }
                }

                // Step B: expected target type seeding.
                if let Some(exp) = expected
                    && !type_params.is_empty()
                {
                    let pattern = Ty::Enum(eid, identity_params(&type_params));
                    unify_param_pattern(&pattern, exp, &mut slots, mode);
                }

                // Step C: left-to-right arg checking with partial substitution.
                let mut checked_args: Vec<(Ty, Ty, Span)> = Vec::with_capacity(args.len());
                for (field_ty, arg) in vdef.fields.iter().zip(args.iter()) {
                    let exp_f = partial_subst(field_ty, &slots);
                    let arg_ty = self.check_expr(arg, mode, exp_f.as_ref(), Some(loan_sink));
                    if !type_params.is_empty() {
                        unify_param_pattern(field_ty, &arg_ty, &mut slots, mode);
                    }
                    checked_args.push((field_ty.clone(), arg_ty, arg.span()));
                }
                for extra in args.iter().skip(vdef.fields.len()) {
                    let _ = self.check_expr(extra, mode, None, Some(loan_sink));
                }

                // Step D: finalize type args & check compatibility.
                let final_args = self.finalize_type_args(
                    &type_params,
                    slots,
                    mode,
                    mode == Mode::Exec,
                    &enum_name,
                    span,
                );
                for (field_ty, arg_ty, arg_span) in checked_args {
                    let expected_ty = field_ty.subst(&final_args);
                    self.expect_compatible(&expected_ty, &arg_ty, arg_span, mode);
                }
                let result_ty = Ty::Enum(eid, final_args.clone());
                self.expr_types.insert(*id, result_ty.clone());
                if !final_args.is_empty() {
                    self.expr_type_args.insert(call_id, final_args.clone());
                    self.expr_type_args.insert(*id, final_args);
                }
                return result_ty;
            }
            ResolvedPath::Item { def, def_span } => (def, def_span),
        };
        let sym = *segments.last().expect("non-empty path");
        self.expr_defs.insert(*id, def);

        // Temporary borrow scope spanning the entire call argument list so
        // `foo(&mut x, &x)` and `foo(&mut x, &mut x)` are caught immediately,
        // and released (`EndBorrow`) as soon as the call returns.
        let mut call_loans = Vec::new();

        let ret = match def {
            DefId::Fn(fid) => {
                let sig = self.symbols.fns[fid.0 as usize].clone();
                // `(NI-Call)`: Enforce strict world & seal call segregation.
                match (mode, sig.kind) {
                    (Mode::Exec, FnKind::Spec) => {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "cannot call erased `spec fn {}` from runtime `Exec` code",
                                    self.interner.resolve(sym)
                                ),
                                span,
                            )
                            .with_code("E0305")
                            .with_label(def_span, "declared as `spec fn` here"),
                        );
                    }
                    (Mode::Exec, FnKind::Exec) if self.in_sealed_fn => {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "`sealed fn` cannot call unsealed `fn {}`",
                                    self.interner.resolve(sym)
                                ),
                                span,
                            )
                            .with_code("E0305")
                            .with_label(def_span, "not marked `sealed` here"),
                        );
                    }
                    (Mode::Spec | Mode::Proof, FnKind::Exec | FnKind::Sealed) => {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "cannot call runtime function `{}` inside `Spec`/`Proof` mode",
                                    self.interner.resolve(sym)
                                ),
                                span,
                            )
                            .with_code("E0305")
                            .with_label(def_span, "runtime function declared here"),
                        );
                    }
                    _ => {}
                }
                if mode == Mode::Exec && sig.is_unsafe && !self.in_unsafe {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "call to `unsafe fn {}` requires an `unsafe` block or `unsafe fn`",
                                self.interner.resolve(sym)
                            ),
                            span,
                        )
                        .with_code("E0406"),
                    );
                }

                let fn_name = self.interner.resolve(sym).to_string();
                let is_runtime = sig.kind != FnKind::Spec;
                let final_args = self.check_generic_call_args(
                    &sig.type_params,
                    generics,
                    &sig.params,
                    &sig.ret,
                    args,
                    expected,
                    span,
                    mode,
                    is_runtime,
                    &fn_name,
                    &mut call_loans,
                );
                if !final_args.is_empty() {
                    self.expr_type_args.insert(call_id, final_args.clone());
                    self.expr_type_args.insert(*id, final_args.clone());
                }
                sig.ret.subst(&final_args)
            }

            DefId::Theorem(tid) => {
                if mode != Mode::Proof {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "theorem `{}` can only be invoked inside a `proof {{ ... }}` block or another `theorem`",
                                self.interner.resolve(sym)
                            ),
                            span,
                        )
                        .with_code("E0305")
                        .with_label(def_span, "theorem declared here"),
                    );
                }
                let sig = self.symbols.theorems[tid.0 as usize].clone();
                let thm_name = self.interner.resolve(sym).to_string();
                let final_args = self.check_generic_call_args(
                    &sig.type_params,
                    generics,
                    &sig.params,
                    &Ty::Unit,
                    args,
                    None,
                    span,
                    Mode::Spec,
                    false,
                    &thm_name,
                    &mut call_loans,
                );
                if !final_args.is_empty() {
                    self.expr_type_args.insert(call_id, final_args.clone());
                    self.expr_type_args.insert(*id, final_args);
                }
                Ty::Unit
            }

            DefId::Axiom(aid) => {
                if mode != Mode::Proof {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "axiom `{}` can only be invoked inside a `proof {{ ... }}` block or `theorem`",
                                self.interner.resolve(sym)
                            ),
                            span,
                        )
                        .with_code("E0305")
                        .with_label(def_span, "axiom declared here"),
                    );
                }
                let sig = self.symbols.axioms[aid.0 as usize].clone();
                let ax_name = self.interner.resolve(sym).to_string();
                let final_args = self.check_generic_call_args(
                    &sig.type_params,
                    generics,
                    &sig.params,
                    &Ty::Unit,
                    args,
                    None,
                    span,
                    Mode::Spec,
                    false,
                    &ax_name,
                    &mut call_loans,
                );
                if !final_args.is_empty() {
                    self.expr_type_args.insert(call_id, final_args.clone());
                    self.expr_type_args.insert(*id, final_args);
                }
                Ty::Unit
            }

            _ => {
                self.diags.push(
                    Diagnostic::error(
                        format!("`{}` is not callable", self.interner.resolve(sym)),
                        callee.span(),
                    )
                    .with_code("E0310"),
                );
                Ty::Error
            }
        };

        self.release_loans(&call_loans);
        ret
    }

    #[allow(clippy::too_many_arguments)]
    fn check_generic_call_args(
        &mut self,
        type_params: &[TypeParamDef],
        generics: &[GenericArg],
        params: &[crate::symbols::ParamSig],
        ret_pattern: &Ty,
        args: &[Expr],
        expected: Option<&Ty>,
        call_span: Span,
        call_mode: Mode,
        is_runtime_item: bool,
        item_name: &str,
        call_loans: &mut Vec<ActiveLoan>,
    ) -> Vec<Ty> {
        if params.len() != args.len() {
            self.diags.push(
                Diagnostic::error(
                    format!(
                        "expected {} argument(s), found {}",
                        params.len(),
                        args.len()
                    ),
                    call_span,
                )
                .with_code("E0312"),
            );
        }

        let mut slots =
            self.seed_explicit_type_args(type_params, generics, None, item_name, call_span);

        // Step A: read-only peek pre-pass over arguments.
        if !type_params.is_empty() {
            for (p, a) in params.iter().zip(args.iter()) {
                let arg_mode = if p.is_ghost { Mode::Spec } else { call_mode };
                if let Some(peeked) = self.peek_arg_ty(a, arg_mode) {
                    unify_param_pattern(&p.ty, &peeked, &mut slots, arg_mode);
                }
            }
        }

        // Step B: expected return type seeding.
        if let Some(exp) = expected
            && !type_params.is_empty()
        {
            unify_param_pattern(ret_pattern, exp, &mut slots, call_mode);
        }

        // Step C: left-to-right arg checking with partial substitution.
        let mut checked_args: Vec<(Ty, Ty, Span, Mode)> = Vec::with_capacity(args.len());
        for (p, a) in params.iter().zip(args.iter()) {
            let arg_mode = if p.is_ghost { Mode::Spec } else { call_mode };
            let exp_arg = partial_subst(&p.ty, &slots);
            let arg_ty = self.check_expr(a, arg_mode, exp_arg.as_ref(), Some(call_loans));
            if !type_params.is_empty() {
                unify_param_pattern(&p.ty, &arg_ty, &mut slots, arg_mode);
            }
            checked_args.push((p.ty.clone(), arg_ty, a.span(), arg_mode));
        }
        for extra in args.iter().skip(params.len()) {
            let _ = self.check_expr(extra, call_mode, None, Some(call_loans));
        }

        // Step D: finalize type args & check compatibility for every argument.
        let final_args = self.finalize_type_args(
            type_params,
            slots,
            call_mode,
            is_runtime_item,
            item_name,
            call_span,
        );
        for (p_ty, arg_ty, arg_span, arg_mode) in checked_args {
            let expected_ty = p_ty.subst(&final_args);
            self.expect_compatible(&expected_ty, &arg_ty, arg_span, arg_mode);
        }
        final_args
    }

    fn seed_explicit_type_args(
        &mut self,
        type_params: &[TypeParamDef],
        generics: &[GenericArg],
        preset_args: Option<Vec<Ty>>,
        item_name: &str,
        span: Span,
    ) -> Vec<Option<Ty>> {
        let mut slots: Vec<Option<Ty>> = vec![None; type_params.len()];
        if let Some(preset) = preset_args {
            for (slot, ty) in slots.iter_mut().zip(preset) {
                *slot = Some(ty);
            }
            if !generics.is_empty() {
                let explicit = resolve_generic_args(
                    generics,
                    &self.symbols,
                    self.current_module,
                    &self.active_type_params,
                    true,
                    self.sources,
                    self.interner,
                    self.diags,
                );
                if !explicit.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "`{item_name}` already has fixed type arguments from type alias"
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                }
            }
            return slots;
        }
        if generics.is_empty() {
            return slots;
        }
        let explicit = resolve_generic_args(
            generics,
            &self.symbols,
            self.current_module,
            &self.active_type_params,
            true,
            self.sources,
            self.interner,
            self.diags,
        );
        if explicit.is_empty() {
            return slots;
        }
        if explicit.len() != type_params.len() {
            self.diags.push(
                Diagnostic::error(
                    format!(
                        "`{item_name}` expects {} type argument(s), found {}",
                        type_params.len(),
                        explicit.len()
                    ),
                    span,
                )
                .with_code("E0310"),
            );
        }
        for (slot, ty) in slots.iter_mut().zip(explicit) {
            *slot = Some(ty);
        }
        slots
    }

    fn finalize_type_args(
        &mut self,
        type_params: &[TypeParamDef],
        slots: Vec<Option<Ty>>,
        mode: Mode,
        is_runtime_item: bool,
        item_name: &str,
        span: Span,
    ) -> Vec<Ty> {
        let default_int = if mode == Mode::Exec {
            Ty::Int(Signedness::Signed, IntWidth::B64)
        } else {
            Ty::MathInt
        };
        let mut final_args = Vec::with_capacity(type_params.len());
        for (tp, slot) in type_params.iter().zip(slots) {
            let ty = match slot {
                Some(t) => default_int_vars(&t, &default_int),
                None => {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "cannot infer type argument for `{}` on `{item_name}`; specify it with `::<...>`",
                                self.interner.resolve(tp.name)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    Ty::Error
                }
            };
            if ty != Ty::Error {
                if ty.contains_mut_ref() {
                    self.diags.push(
                        Diagnostic::error(
                            "exclusive `&mut` references cannot be passed as generic type arguments in Sigillum v0",
                            span,
                        )
                        .with_code("E0205"),
                    );
                }
                if is_runtime_item && ty.contains_spec_only() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "erased specification type `{}` cannot be passed as a type argument to runtime item `{item_name}`",
                                self.ty_name(&ty)
                            ),
                            span,
                        )
                        .with_code("E0301"),
                    );
                }
                if mode == Mode::Exec && tp.is_copy && !self.is_copy(&ty) {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "type argument `{}` does not satisfy `: Copy` bound on type parameter `{}` of `{item_name}`",
                                self.ty_name(&ty),
                                self.interner.resolve(tp.name)
                            ),
                            span,
                        )
                        .with_code("E0401"),
                    );
                }
            }
            final_args.push(ty);
        }
        final_args
    }

    /// Read-only best-effort type peek for bidirectional generic inference Step A.
    /// Never emits diagnostics, mutates permissions, or creates locals.
    fn peek_arg_ty(&self, expr: &Expr, mode: Mode) -> Option<Ty> {
        match expr {
            Expr::IntLit { suffix, .. } => match suffix {
                Some(IntSuffix::U8) => Some(Ty::Int(Signedness::Unsigned, IntWidth::B8)),
                Some(IntSuffix::U16) => Some(Ty::Int(Signedness::Unsigned, IntWidth::B16)),
                Some(IntSuffix::U32) => Some(Ty::Int(Signedness::Unsigned, IntWidth::B32)),
                Some(IntSuffix::U64) => Some(Ty::Int(Signedness::Unsigned, IntWidth::B64)),
                Some(IntSuffix::Usize) => Some(Ty::Int(Signedness::Unsigned, IntWidth::Ptr)),
                Some(IntSuffix::I8) => Some(Ty::Int(Signedness::Signed, IntWidth::B8)),
                Some(IntSuffix::I16) => Some(Ty::Int(Signedness::Signed, IntWidth::B16)),
                Some(IntSuffix::I32) => Some(Ty::Int(Signedness::Signed, IntWidth::B32)),
                Some(IntSuffix::I64) => Some(Ty::Int(Signedness::Signed, IntWidth::B64)),
                Some(IntSuffix::Isize) => Some(Ty::Int(Signedness::Signed, IntWidth::Ptr)),
                Some(IntSuffix::Int) => Some(Ty::MathInt),
                Some(IntSuffix::Nat) => Some(Ty::MathNat),
                None => Some(if mode.is_erased() {
                    Ty::MathInt
                } else {
                    Ty::IntVar
                }),
            },
            Expr::BoolLit { .. } => Some(Ty::Bool),
            Expr::CharLit { .. } => Some(Ty::Char),
            Expr::ByteLit { .. } => Some(Ty::Int(Signedness::Unsigned, IntWidth::B8)),
            Expr::StringLit { .. } => Some(Ty::Ref {
                is_mut: false,
                inner: Box::new(Ty::Str),
            }),
            Expr::ByteStringLit { .. } => Some(Ty::Ref {
                is_mut: false,
                inner: Box::new(Ty::Slice(Box::new(Ty::Int(
                    Signedness::Unsigned,
                    IntWidth::B8,
                )))),
            }),
            Expr::Unit { .. } => Some(Ty::Unit),
            Expr::Result { .. } => self.result_ty.clone(),
            Expr::Old { expr: inner, .. } => self.peek_arg_ty(inner, Mode::Spec),
            Expr::View { expr: inner, .. } => self.peek_arg_ty(inner, mode).map(|t| t.view_sort()),
            Expr::Path {
                segments, generics, ..
            } => {
                if segments.len() == 1
                    && let Some(lid) = self.lookup_local(segments[0])
                {
                    return Some(self.locals[lid.0 as usize].ty.clone());
                }
                match self
                    .symbols
                    .peek_path_in_mod(segments, self.current_module)?
                {
                    ResolvedPath::Item {
                        def: DefId::Const(cid),
                        ..
                    } => Some(self.symbols.consts[cid.0 as usize].ty.clone()),
                    ResolvedPath::Variant {
                        enum_id: eid,
                        preset_args: preset,
                        ..
                    } => {
                        let edef = &self.symbols.enums[eid.0 as usize];
                        if let Some(p) = preset {
                            return Some(Ty::Enum(eid, p));
                        }
                        if edef.type_params.is_empty() {
                            return Some(Ty::Enum(eid, Vec::new()));
                        }
                        let explicit = self.peek_generic_args(generics)?;
                        if explicit.len() == edef.type_params.len() {
                            Some(Ty::Enum(eid, explicit))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            Expr::Unary { op, operand, .. } => match op {
                UnaryOp::Neg | UnaryOp::Not => self.peek_arg_ty(operand, mode),
                UnaryOp::Deref => match self.peek_arg_ty(operand, mode)? {
                    Ty::Ref { inner, .. } | Ty::RawPtr { inner, .. } => Some(*inner),
                    _ => None,
                },
                UnaryOp::Ref | UnaryOp::RefMut => Some(Ty::Ref {
                    is_mut: *op == UnaryOp::RefMut,
                    inner: Box::new(self.peek_arg_ty(operand, mode)?),
                }),
            },
            Expr::Binary { op, lhs, rhs, .. } => match op {
                BinOp::Implies | BinOp::Iff => Some(Ty::Prop),
                BinOp::And
                | BinOp::Or
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge => Some(if mode == Mode::Exec {
                    Ty::Bool
                } else {
                    Ty::Prop
                }),
                BinOp::Shl | BinOp::Shr => self.peek_arg_ty(lhs, mode),
                _ => match (self.peek_arg_ty(lhs, mode), self.peek_arg_ty(rhs, mode)) {
                    (Some(Ty::IntVar), Some(rt)) => Some(rt),
                    (Some(lt), _) => Some(lt),
                    (None, Some(rt)) => Some(rt),
                    (None, None) => None,
                },
            },
            Expr::Cast { ty, .. } => self.peek_type_expr(ty),
            Expr::Tuple { elems, .. } => {
                let mut tys = Vec::with_capacity(elems.len());
                for e in elems {
                    tys.push(self.peek_arg_ty(e, mode)?);
                }
                Some(Ty::Tuple(tys))
            }
            Expr::Array { elems, .. } => {
                let mut best: Option<Ty> = None;
                for e in elems {
                    if let Some(t) = self.peek_arg_ty(e, mode) {
                        if t != Ty::IntVar {
                            best = Some(t);
                            break;
                        }
                        if best.is_none() {
                            best = Some(t);
                        }
                    }
                }
                Some(Ty::Array(Box::new(best?), elems.len() as u64))
            }
            Expr::ArrayRepeat { value, count, .. } => {
                let v = self.peek_arg_ty(value, mode)?;
                let len = self.peek_array_len(count)?;
                Some(Ty::Array(Box::new(v), len))
            }
            Expr::StructLit {
                segments,
                generics,
                fields,
                ..
            } => {
                let (sid, preset) = match self
                    .symbols
                    .peek_path_in_mod(segments, self.current_module)?
                {
                    ResolvedPath::Item {
                        def: DefId::Struct(sid),
                        ..
                    } => (sid, None),
                    ResolvedPath::Item {
                        def: DefId::TypeAlias(aid),
                        ..
                    } => {
                        let alias = self.symbols.type_aliases.get(aid.0 as usize)?;
                        match &alias.ty {
                            Ty::Struct(sid, args) => {
                                let p = if alias.type_params.is_empty() && !args.is_empty() {
                                    Some(args.clone())
                                } else {
                                    None
                                };
                                (*sid, p)
                            }
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                let sdef = &self.symbols.structs[sid.0 as usize];
                if let Some(p) = preset {
                    return Some(Ty::Struct(sid, p));
                }
                if sdef.type_params.is_empty() {
                    return Some(Ty::Struct(sid, Vec::new()));
                }
                if !generics.is_empty()
                    && let Some(explicit) = self.peek_generic_args(generics)
                    && explicit.len() == sdef.type_params.len()
                {
                    return Some(Ty::Struct(sid, explicit));
                }
                let mut slots = vec![None; sdef.type_params.len()];
                for f in fields {
                    if let Some(def_f) = sdef.fields.iter().find(|df| df.name == f.name)
                        && let Some(pt) = self.peek_arg_ty(&f.value, mode)
                    {
                        unify_param_pattern(&def_f.ty, &pt, &mut slots, mode);
                    }
                }
                let resolved: Option<Vec<Ty>> = slots.into_iter().collect();
                Some(Ty::Struct(sid, resolved?))
            }
            Expr::Call { callee, args, .. } => {
                let Expr::Path {
                    segments, generics, ..
                } = callee.as_ref()
                else {
                    return None;
                };
                match self
                    .symbols
                    .peek_path_in_mod(segments, self.current_module)?
                {
                    ResolvedPath::Variant {
                        enum_id: eid,
                        variant_idx: v_idx,
                        preset_args: preset,
                    } => {
                        let edef = &self.symbols.enums[eid.0 as usize];
                        if let Some(p) = preset {
                            return Some(Ty::Enum(eid, p));
                        }
                        if edef.type_params.is_empty() {
                            return Some(Ty::Enum(eid, Vec::new()));
                        }
                        if !generics.is_empty()
                            && let Some(explicit) = self.peek_generic_args(generics)
                            && explicit.len() == edef.type_params.len()
                        {
                            return Some(Ty::Enum(eid, explicit));
                        }
                        let vdef = &edef.variants[v_idx as usize];
                        let mut slots = vec![None; edef.type_params.len()];
                        for (fty, a) in vdef.fields.iter().zip(args.iter()) {
                            if let Some(pt) = self.peek_arg_ty(a, mode) {
                                unify_param_pattern(fty, &pt, &mut slots, mode);
                            }
                        }
                        let resolved: Option<Vec<Ty>> = slots.into_iter().collect();
                        Some(Ty::Enum(eid, resolved?))
                    }
                    ResolvedPath::Item {
                        def: DefId::Fn(fid),
                        ..
                    } => {
                        let sig = &self.symbols.fns[fid.0 as usize];
                        if sig.type_params.is_empty() {
                            return Some(sig.ret.clone());
                        }
                        let mut slots = vec![None; sig.type_params.len()];
                        if !generics.is_empty()
                            && let Some(explicit) = self.peek_generic_args(generics)
                            && explicit.len() == sig.type_params.len()
                        {
                            return Some(sig.ret.subst(&explicit));
                        }
                        for (p, a) in sig.params.iter().zip(args.iter()) {
                            let amode = if p.is_ghost { Mode::Spec } else { mode };
                            if let Some(pt) = self.peek_arg_ty(a, amode) {
                                unify_param_pattern(&p.ty, &pt, &mut slots, amode);
                            }
                        }
                        partial_subst(&sig.ret, &slots)
                    }
                    _ => None,
                }
            }
            Expr::FieldAccess { target, field, .. } => {
                let target_ty = self.peek_arg_ty(target, mode)?;
                let (is_view, inner) = match &target_ty {
                    Ty::Ref { inner, .. } => (false, inner.as_ref()),
                    Ty::StructView(_, _) => (true, &target_ty),
                    other => (false, other),
                };
                let (sid, args) = match inner {
                    Ty::Struct(id, args) | Ty::StructView(id, args) => (*id, args.as_slice()),
                    _ => return None,
                };
                let f = self.symbols.structs[sid.0 as usize]
                    .fields
                    .iter()
                    .find(|f| f.name == *field)?;
                let fty = f.ty.subst(args);
                Some(if is_view { fty.view_sort() } else { fty })
            }
            Expr::TupleIndex { target, index, .. } => {
                let target_ty = self.peek_arg_ty(target, mode)?;
                let inner = match &target_ty {
                    Ty::Ref { inner, .. } => inner.as_ref(),
                    other => other,
                };
                match inner {
                    Ty::Tuple(elems) => elems.get(*index as usize).cloned(),
                    _ => None,
                }
            }
            Expr::Index { target, index, .. } => {
                let target_ty = self.peek_arg_ty(target, mode)?;
                let inner = match target_ty {
                    Ty::Ref { inner, .. } => *inner,
                    other => other,
                };
                if matches!(index.as_ref(), Expr::Range { .. }) {
                    match inner {
                        Ty::Array(e, _) | Ty::Slice(e) => Some(Ty::Slice(e)),
                        Ty::Seq(e) => Some(Ty::Seq(e)),
                        _ => None,
                    }
                } else {
                    match inner {
                        Ty::Array(e, _) | Ty::Slice(e) | Ty::Seq(e) => Some(*e),
                        _ => None,
                    }
                }
            }
            Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => {
                if block.stmts.is_empty() {
                    block
                        .tail
                        .as_deref()
                        .and_then(|t| self.peek_arg_ty(t, mode))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn peek_generic_args(&self, generics: &[GenericArg]) -> Option<Vec<Ty>> {
        let mut out = Vec::new();
        for ga in generics {
            match ga {
                GenericArg::Lifetime { .. } => {}
                GenericArg::Type(t) => out.push(self.peek_type_expr(t)?),
                GenericArg::Const(_) => return None,
            }
        }
        Some(out)
    }

    fn peek_array_len(&self, expr: &Expr) -> Option<u64> {
        let Expr::IntLit { base, span, .. } = expr else {
            return None;
        };
        let raw = self.sources.slice_span(*span);
        let stripped = strip_int_suffix(raw);
        let digits: String = stripped
            .trim_start_matches("0x")
            .trim_start_matches("0o")
            .trim_start_matches("0b")
            .chars()
            .filter(|&c| c != '_')
            .collect();
        u64::from_str_radix(&digits, *base as u32).ok()
    }

    fn peek_type_expr(&self, ty_expr: &TypeExpr) -> Option<Ty> {
        match ty_expr {
            TypeExpr::Primitive { prim, .. } => Some(Ty::from_prim(*prim)),
            TypeExpr::Unit { .. } => Some(Ty::Unit),
            TypeExpr::Never { .. } => Some(Ty::Never),
            TypeExpr::Seq { elem, .. } => Some(Ty::Seq(Box::new(self.peek_type_expr(elem)?))),
            TypeExpr::Tuple { elems, .. } => {
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(self.peek_type_expr(e)?);
                }
                Some(Ty::Tuple(out))
            }
            TypeExpr::Slice { elem, .. } => Some(Ty::Slice(Box::new(self.peek_type_expr(elem)?))),
            TypeExpr::Array { elem, len, .. } => Some(Ty::Array(
                Box::new(self.peek_type_expr(elem)?),
                self.peek_array_len(len)?,
            )),
            TypeExpr::Ref { is_mut, inner, .. } => Some(Ty::Ref {
                is_mut: *is_mut,
                inner: Box::new(self.peek_type_expr(inner)?),
            }),
            TypeExpr::RawPtr { is_mut, inner, .. } => Some(Ty::RawPtr {
                is_mut: *is_mut,
                inner: Box::new(self.peek_type_expr(inner)?),
            }),
            TypeExpr::Path {
                segments, generics, ..
            } => {
                if segments.len() == 1 {
                    let sym = segments[0];
                    if let Some((idx, _)) = self
                        .active_type_params
                        .iter()
                        .enumerate()
                        .find(|(_, tp)| tp.name == sym)
                    {
                        return Some(Ty::Param {
                            index: idx as u32,
                            name: sym,
                        });
                    }
                }
                let args = self.peek_generic_args(generics)?;
                match self
                    .symbols
                    .peek_path_in_mod(segments, self.current_module)?
                {
                    ResolvedPath::Item {
                        def: DefId::Struct(id),
                        ..
                    } if args.len() == self.symbols.structs[id.0 as usize].type_params.len() => {
                        Some(Ty::Struct(id, args))
                    }
                    ResolvedPath::Item {
                        def: DefId::Enum(id),
                        ..
                    } if args.len() == self.symbols.enums[id.0 as usize].type_params.len() => {
                        Some(Ty::Enum(id, args))
                    }
                    ResolvedPath::Item {
                        def: DefId::TypeAlias(id),
                        ..
                    } => {
                        let adef = &self.symbols.type_aliases[id.0 as usize];
                        if args.len() == adef.type_params.len() {
                            Some(adef.ty.subst(&args))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn check_method_call(
        &mut self,
        receiver: &Expr,
        method: Symbol,
        args: &[Expr],
        span: Span,
        mode: Mode,
    ) -> Ty {
        // Calling `.len()` on a local `&mut [T]` borrows it immutably without moving it!
        let recv_ty = if let Some(local_id) = self.direct_local(receiver) {
            let info_ty = self.locals[local_id.0 as usize].ty.clone();
            if matches!(info_ty, Ty::Ref { .. }) {
                self.read_ref_without_moving(local_id, receiver.id(), receiver.span(), mode)
            } else {
                self.check_expr(receiver, mode, None, None)
            }
        } else {
            self.check_expr(receiver, mode, None, None)
        };

        let m_name = self.interner.resolve(method);
        match m_name {
            "len" => {
                if !args.is_empty() {
                    self.diags.push(
                        Diagnostic::error("`len()` takes 0 arguments", span).with_code("E0312"),
                    );
                }
                match &recv_ty {
                    Ty::Seq(_) => Ty::MathInt,
                    Ty::Array(_, _) | Ty::Slice(_) => Ty::usize(),
                    Ty::Ref { inner, .. }
                        if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Array(_, _)) =>
                    {
                        Ty::usize()
                    }
                    Ty::Error => Ty::Error,
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                format!("no method `len` on type `{}`", self.ty_name(&recv_ty)),
                                span,
                            )
                            .with_code("E0311"),
                        );
                        Ty::Error
                    }
                }
            }

            "as_nat" => {
                if mode == Mode::Exec {
                    self.diags.push(
                        Diagnostic::error(
                            "`as_nat()` is only allowed in `Spec` or `Proof` mode",
                            span,
                        )
                        .with_code("E0301"),
                    );
                    return Ty::Error;
                }
                if !args.is_empty() {
                    self.diags.push(
                        Diagnostic::error("`as_nat()` takes 0 arguments", span).with_code("E0312"),
                    );
                }
                if matches!(recv_ty, Ty::Int(Signedness::Unsigned, _) | Ty::MathNat) {
                    Ty::MathNat
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "`as_nat()` requires an unsigned integer, found `{}`",
                                self.ty_name(&recv_ty)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    Ty::Error
                }
            }

            "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
            | "saturating_sub" => {
                if !recv_ty.is_machine_int() && recv_ty != Ty::Error {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "`{m_name}` is only defined on machine integers, found `{}`",
                                self.ty_name(&recv_ty)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    return Ty::Error;
                }
                if args.len() != 1 {
                    self.diags.push(
                        Diagnostic::error(format!("`{m_name}` takes 1 argument"), span)
                            .with_code("E0312"),
                    );
                } else {
                    let arg_ty = self.check_expr(&args[0], mode, Some(&recv_ty), None);
                    self.expect_compatible(&recv_ty, &arg_ty, args[0].span(), mode);
                }
                recv_ty
            }

            "overflowing_add" | "overflowing_sub" | "overflowing_mul" => {
                if !recv_ty.is_machine_int() && recv_ty != Ty::Error {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "`{m_name}` is only defined on machine integers, found `{}`",
                                self.ty_name(&recv_ty)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    return Ty::Error;
                }
                if args.len() != 1 {
                    self.diags.push(
                        Diagnostic::error(format!("`{m_name}` takes 1 argument"), span)
                            .with_code("E0312"),
                    );
                } else {
                    let arg_ty = self.check_expr(&args[0], mode, Some(&recv_ty), None);
                    self.expect_compatible(&recv_ty, &arg_ty, args[0].span(), mode);
                }
                Ty::Tuple(vec![recv_ty, Ty::Bool])
            }

            _ => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "unknown method `{m_name}` on type `{}`",
                            self.ty_name(&recv_ty)
                        ),
                        span,
                    )
                    .with_code("E0311"),
                );
                Ty::Error
            }
        }
    }

    fn check_field_access(&mut self, target: &Expr, field: Symbol, span: Span, mode: Mode) -> Ty {
        let target_ty = if let Some(local_id) = self.direct_local(target) {
            let info_ty = self.locals[local_id.0 as usize].ty.clone();
            if matches!(info_ty, Ty::Ref { .. }) {
                self.read_ref_without_moving(local_id, target.id(), target.span(), mode)
            } else {
                self.check_expr(target, mode, None, None)
            }
        } else {
            self.check_expr(target, mode, None, None)
        };
        self.lookup_struct_field(&target_ty, field, span)
    }

    fn lookup_struct_field(&mut self, target_ty: &Ty, field: Symbol, span: Span) -> Ty {
        let (is_view, inner) = match target_ty {
            Ty::Ref { inner, .. } => (false, inner.as_ref()),
            Ty::StructView(_, _) => (true, target_ty),
            other => (false, other),
        };
        let (sid, args) = match inner {
            Ty::Struct(id, args) | Ty::StructView(id, args) => (*id, args.as_slice()),
            Ty::Error => return Ty::Error,
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "no field `{}` on non-struct type `{}`",
                            self.interner.resolve(field),
                            self.ty_name(target_ty)
                        ),
                        span,
                    )
                    .with_code("E0311"),
                );
                return Ty::Error;
            }
        };
        let sdef = &self.symbols.structs[sid.0 as usize];
        match sdef.fields.iter().find(|f| f.name == field) {
            Some(f) => {
                if !self
                    .symbols
                    .is_visible(f.vis, sdef.module, self.current_module)
                {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "field `{}` of struct `{}` is private",
                                self.interner.resolve(field),
                                self.symbols.struct_display_name(sid, self.interner)
                            ),
                            span,
                        )
                        .with_code("E0210")
                        .with_label(f.span, "private field declared here"),
                    );
                }
                let fty = f.ty.subst(args);
                if is_view { fty.view_sort() } else { fty }
            }
            None => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "struct `{}` has no field `{}`",
                            self.symbols.struct_display_name(sid, self.interner),
                            self.interner.resolve(field)
                        ),
                        span,
                    )
                    .with_code("E0311"),
                );
                Ty::Error
            }
        }
    }

    fn check_index(&mut self, target: &Expr, index: &Expr, span: Span, mode: Mode) -> Ty {
        // Indexing a local `&mut [T]` reads the fat pointer without moving the borrow.
        let target_ty = if let Some(local_id) = self.direct_local(target) {
            let info_ty = self.locals[local_id.0 as usize].ty.clone();
            if matches!(info_ty, Ty::Ref { .. }) {
                self.read_ref_without_moving(local_id, target.id(), target.span(), mode)
            } else {
                self.check_expr(target, mode, None, None)
            }
        } else {
            self.check_expr(target, mode, None, None)
        };

        // Sub-slicing `base[lo..hi]`
        if matches!(index, Expr::Range { .. }) {
            let _ = self.check_expr(index, mode, None, None);
            return match target_ty {
                Ty::Array(elem, _) | Ty::Slice(elem) => Ty::Slice(elem),
                Ty::Ref { inner, .. } => match *inner {
                    Ty::Array(elem, _) | Ty::Slice(elem) => Ty::Slice(elem),
                    _ => Ty::Error,
                },
                Ty::Seq(elem) => Ty::Seq(elem),
                Ty::Error => Ty::Error,
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            format!("cannot slice type `{}`", self.ty_name(&target_ty)),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    Ty::Error
                }
            };
        }

        match target_ty {
            Ty::Seq(elem) => {
                let idx_ty = self.check_expr(index, mode, Some(&Ty::MathInt), None);
                if !idx_ty.is_any_int() && idx_ty != Ty::Error {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "sequence index must be an integer, found `{}`",
                                self.ty_name(&idx_ty)
                            ),
                            index.span(),
                        )
                        .with_code("E0310"),
                    );
                }
                *elem
            }
            Ty::Array(elem, _) | Ty::Slice(elem) => {
                let idx_ty = self.check_expr(index, mode, Some(&Ty::usize()), None);
                self.expect_compatible(&Ty::usize(), &idx_ty, index.span(), mode);
                *elem
            }
            Ty::Ref { inner, .. } => match *inner {
                Ty::Array(elem, _) | Ty::Slice(elem) => {
                    let idx_ty = self.check_expr(index, mode, Some(&Ty::usize()), None);
                    self.expect_compatible(&Ty::usize(), &idx_ty, index.span(), mode);
                    *elem
                }
                Ty::Error => Ty::Error,
                other => {
                    self.diags.push(
                        Diagnostic::error(
                            format!("cannot index into `&{}`", self.ty_name(&other)),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    Ty::Error
                }
            },
            Ty::Error => Ty::Error,
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        format!("cannot index into type `{}`", self.ty_name(&target_ty)),
                        span,
                    )
                    .with_code("E0310"),
                );
                Ty::Error
            }
        }
    }

    // ========================================================================
    // Helpers
    // ========================================================================

    fn lookup_tuple_elem(&mut self, target_ty: &Ty, index: u32, span: Span) -> Ty {
        let inner = match target_ty {
            Ty::Ref { inner, .. } => inner.as_ref(),
            other => other,
        };
        match inner {
            Ty::Tuple(elems) => match elems.get(index as usize) {
                Some(ty) => ty.clone(),
                None => {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "tuple index `{index}` out of bounds for tuple of length {}",
                                elems.len()
                            ),
                            span,
                        )
                        .with_code("E0311"),
                    );
                    Ty::Error
                }
            },
            Ty::Error => Ty::Error,
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "cannot index field `.{index}` on non-tuple type `{}`",
                            self.ty_name(target_ty)
                        ),
                        span,
                    )
                    .with_code("E0311"),
                );
                Ty::Error
            }
        }
    }

    fn place_root_local(&self, expr: &Expr) -> Option<LocalId> {
        match expr {
            Expr::Path { segments, .. } if segments.len() == 1 => self.lookup_local(segments[0]),
            Expr::Unary {
                op: UnaryOp::Deref,
                operand,
                ..
            } => self.place_root_local(operand),
            Expr::FieldAccess { target, .. }
            | Expr::TupleIndex { target, .. }
            | Expr::Index { target, .. } => self.place_root_local(target),
            _ => None,
        }
    }

    fn place_is_mutable(&self, expr: &Expr, root_id: LocalId) -> bool {
        let mut cur = expr;
        let mut saw_deref = false;
        loop {
            match cur {
                Expr::Path { .. } => {
                    return if saw_deref {
                        true
                    } else {
                        self.locals[root_id.0 as usize].is_mut
                    };
                }
                Expr::Unary {
                    op: UnaryOp::Deref,
                    operand,
                    ..
                } => {
                    saw_deref = true;
                    match self.expr_types.get(&operand.id()) {
                        Some(Ty::Ref { is_mut: true, .. })
                        | Some(Ty::RawPtr { is_mut: true, .. })
                        | Some(Ty::Error) => {}
                        _ => return false,
                    }
                    cur = operand;
                }
                Expr::FieldAccess { target, .. }
                | Expr::TupleIndex { target, .. }
                | Expr::Index { target, .. } => {
                    if let Some(Ty::Ref { is_mut, .. }) = self.expr_types.get(&target.id()) {
                        saw_deref = true;
                        if !*is_mut {
                            return false;
                        }
                    }
                    cur = target;
                }
                _ => return false,
            }
        }
    }

    fn direct_local(&self, expr: &Expr) -> Option<LocalId> {
        if let Expr::Path { segments, .. } = expr
            && segments.len() == 1
        {
            return self.lookup_local(segments[0]);
        }
        None
    }

    fn expect_prop(&mut self, found: &Ty, span: Span) {
        if matches!(found, Ty::Prop | Ty::Bool | Ty::Error) {
            return;
        }
        self.diags.push(
            Diagnostic::error(
                format!(
                    "expected specification proposition (`prop` or `bool`), found `{}`",
                    self.ty_name(found)
                ),
                span,
            )
            .with_code("E0310"),
        );
    }

    fn expect_compatible(&mut self, expected: &Ty, found: &Ty, span: Span, mode: Mode) {
        if self.is_compatible(expected, found, mode) {
            return;
        }
        self.diags.push(
            Diagnostic::error(
                format!(
                    "type mismatch: expected `{}`, found `{}`",
                    self.ty_name(expected),
                    self.ty_name(found)
                ),
                span,
            )
            .with_code("E0310"),
        );
    }

    fn is_compatible(&self, expected: &Ty, found: &Ty, mode: Mode) -> bool {
        if expected == found
            || matches!(expected, Ty::Error | Ty::Never)
            || matches!(found, Ty::Error | Ty::Never)
        {
            return true;
        }
        match (expected, found) {
            (Ty::Int(_, _) | Ty::MathInt | Ty::MathNat, Ty::IntVar)
            | (Ty::IntVar, Ty::Int(_, _) | Ty::MathInt | Ty::MathNat) => true,
            // In Spec/Proof: `nat` injects losslessly into `int`, `bool` into `prop`,
            // and `Struct`/`Enum` match `StructView`/`EnumView` of the same ADT.
            (Ty::MathInt, Ty::MathNat) if mode.is_erased() => true,
            (Ty::Prop, Ty::Bool) if mode.is_erased() => true,
            (Ty::Struct(a, aa), Ty::Struct(b, ba)) if a == b && aa.len() == ba.len() => aa
                .iter()
                .zip(ba.iter())
                .all(|(x, y)| self.is_compatible(x, y, mode)),
            (Ty::StructView(a, aa), Ty::StructView(b, ba)) if a == b && aa.len() == ba.len() => aa
                .iter()
                .zip(ba.iter())
                .all(|(x, y)| self.is_compatible(x, y, mode)),
            (Ty::Enum(a, aa), Ty::Enum(b, ba)) if a == b && aa.len() == ba.len() => aa
                .iter()
                .zip(ba.iter())
                .all(|(x, y)| self.is_compatible(x, y, mode)),
            (Ty::EnumView(a, aa), Ty::EnumView(b, ba)) if a == b && aa.len() == ba.len() => aa
                .iter()
                .zip(ba.iter())
                .all(|(x, y)| self.is_compatible(x, y, mode)),
            (Ty::Struct(a, aa), Ty::StructView(b, ba))
                if mode.is_erased() && a == b && aa.len() == ba.len() =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(&x.view_sort(), y, mode))
            }
            (Ty::StructView(a, aa), Ty::Struct(b, ba))
                if mode.is_erased() && a == b && aa.len() == ba.len() =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(x, &y.view_sort(), mode))
            }
            (Ty::Enum(a, aa), Ty::EnumView(b, ba))
                if mode.is_erased() && a == b && aa.len() == ba.len() =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(&x.view_sort(), y, mode))
            }
            (Ty::EnumView(a, aa), Ty::Enum(b, ba))
                if mode.is_erased() && a == b && aa.len() == ba.len() =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(x, &y.view_sort(), mode))
            }
            // `&mut T` coerces to `&T`; `&[T; N]` / `&mut [T; N]` unsize to `&[T]` / `&mut [T]`.
            (
                Ty::Ref {
                    is_mut: e_mut,
                    inner: e_in,
                },
                Ty::Ref {
                    is_mut: f_mut,
                    inner: f_in,
                },
            ) if !*e_mut || *f_mut => {
                if let (Ty::Slice(e_elem), Ty::Array(f_elem, _)) = (e_in.as_ref(), f_in.as_ref()) {
                    self.is_compatible(e_elem, f_elem, mode)
                } else {
                    self.is_compatible(e_in, f_in, mode)
                }
            }
            (Ty::Array(e, en), Ty::Array(f, fn_)) if en == fn_ => self.is_compatible(e, f, mode),
            (Ty::Slice(e), Ty::Slice(f)) => self.is_compatible(e, f, mode),
            (Ty::Seq(e), Ty::Seq(f)) => self.is_compatible(e, f, mode),
            (Ty::Tuple(es), Ty::Tuple(fs)) if es.len() == fs.len() => es
                .iter()
                .zip(fs.iter())
                .all(|(e, f)| self.is_compatible(e, f, mode)),
            _ => false,
        }
    }

    fn unify_operands(&mut self, lhs: &Ty, rhs: &Ty, span: Span, mode: Mode) -> Ty {
        if lhs == &Ty::Error || rhs == &Ty::Error {
            return Ty::Error;
        }
        if lhs == rhs {
            return lhs.clone();
        }
        match (lhs, rhs) {
            (Ty::IntVar, other) | (other, Ty::IntVar) if other.is_any_int() => other.clone(),
            (Ty::MathInt, Ty::MathNat) | (Ty::MathNat, Ty::MathInt) if mode.is_erased() => {
                Ty::MathInt
            }
            (Ty::Prop, Ty::Bool) | (Ty::Bool, Ty::Prop) if mode.is_erased() => Ty::Prop,
            (Ty::Struct(a, aa), Ty::Struct(b, ba))
                if a == b
                    && aa.len() == ba.len()
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(x, y, mode) && self.is_compatible(y, x, mode)
                    }) =>
            {
                let merged: Vec<Ty> = aa
                    .iter()
                    .zip(ba.iter())
                    .map(|(x, y)| refine_int_vars(x, y).unwrap_or_else(|| x.clone()))
                    .collect();
                Ty::Struct(*a, merged)
            }
            (Ty::Enum(a, aa), Ty::Enum(b, ba))
                if a == b
                    && aa.len() == ba.len()
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(x, y, mode) && self.is_compatible(y, x, mode)
                    }) =>
            {
                let merged: Vec<Ty> = aa
                    .iter()
                    .zip(ba.iter())
                    .map(|(x, y)| refine_int_vars(x, y).unwrap_or_else(|| x.clone()))
                    .collect();
                Ty::Enum(*a, merged)
            }
            (Ty::Struct(a, aa), Ty::StructView(b, ba))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(&x.view_sort(), y, mode)
                            && self.is_compatible(y, &x.view_sort(), mode)
                    }) =>
            {
                Ty::StructView(*a, aa.iter().map(Ty::view_sort).collect())
            }
            (Ty::StructView(a, aa), Ty::Struct(b, ba))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(x, &y.view_sort(), mode)
                            && self.is_compatible(&y.view_sort(), x, mode)
                    }) =>
            {
                Ty::StructView(*a, ba.iter().map(Ty::view_sort).collect())
            }
            (Ty::Enum(a, aa), Ty::EnumView(b, ba))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(&x.view_sort(), y, mode)
                            && self.is_compatible(y, &x.view_sort(), mode)
                    }) =>
            {
                Ty::EnumView(*a, aa.iter().map(Ty::view_sort).collect())
            }
            (Ty::EnumView(a, aa), Ty::Enum(b, ba))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(x, &y.view_sort(), mode)
                            && self.is_compatible(&y.view_sort(), x, mode)
                    }) =>
            {
                Ty::EnumView(*a, ba.iter().map(Ty::view_sort).collect())
            }
            (Ty::Seq(a), Ty::Seq(b))
                if mode.is_erased()
                    && self.is_compatible(a, b, mode)
                    && self.is_compatible(b, a, mode) =>
            {
                Ty::Seq(Box::new(a.view_sort()))
            }
            (Ty::Tuple(as_), Ty::Tuple(bs))
                if mode.is_erased()
                    && as_.len() == bs.len()
                    && as_.iter().zip(bs.iter()).all(|(a, b)| {
                        self.is_compatible(a, b, mode) && self.is_compatible(b, a, mode)
                    }) =>
            {
                Ty::Tuple(as_.iter().map(Ty::view_sort).collect())
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "incompatible operand types `{}` and `{}` (implicit numeric coercions are forbidden)",
                            self.ty_name(lhs),
                            self.ty_name(rhs)
                        ),
                        span,
                    )
                    .with_code("E0310"),
                );
                Ty::Error
            }
        }
    }

    // ========================================================================
    // `match` Expressions, Pattern Typing & Exhaustiveness / Unreachability
    // ========================================================================

    fn check_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        span: Span,
        mode: Mode,
        expected: Option<&Ty>,
    ) -> Ty {
        // Evaluate scrutinee in `mode` (moves non-Copy locals in `Exec`; NI-Frame in `Spec`/`Proof`).
        let scrut_ty = self.check_expr(scrutinee, mode, None, None);
        let perms_before = self.perms.clone();
        let outer_local_count = perms_before.len();

        let mut arm_perms: Vec<Vec<PermState>> = Vec::with_capacity(arms.len());
        let mut arm_tys: Vec<(Ty, Span)> = Vec::with_capacity(arms.len());
        let mut norm_pats: Vec<(NPat, Span)> = Vec::with_capacity(arms.len());
        let mut has_pat_error = scrut_ty == Ty::Error;

        for arm in arms {
            // Restore pre-match permissions while strictly preserving `perms.len() == locals.len()`.
            for (slot, &saved) in self.perms.iter_mut().zip(perms_before.iter()) {
                *slot = saved;
            }
            self.push_scope();

            let mut bound_names: HashMap<Symbol, Span> = HashMap::new();
            let mut pat_err = false;
            let npat =
                self.check_pattern(&arm.pat, &scrut_ty, mode, &mut bound_names, &mut pat_err);
            if pat_err {
                has_pat_error = true;
            }
            norm_pats.push((npat, arm.pat.span()));

            let arm_ty = self.check_expr(&arm.body, mode, expected, None);
            self.pop_scope();

            arm_perms.push(self.perms[..outer_local_count].to_vec());
            arm_tys.push((arm_ty, arm.body.span()));
        }

        // Conservative `PermState` merge across ALL arms, preserving `perms.len() == locals.len()`.
        for (slot, &saved) in self.perms.iter_mut().zip(perms_before.iter()) {
            *slot = saved;
        }
        for ap in &arm_perms {
            for i in 0..outer_local_count {
                if let PermState::Moved { moved_at } = ap[i]
                    && !matches!(self.perms[i], PermState::Moved { .. })
                {
                    self.perms[i] = PermState::Moved { moved_at };
                }
            }
        }
        debug_assert_eq!(self.perms.len(), self.locals.len());

        // Constructor-specialization unreachability (`E0321`) & exhaustiveness (`E0320`).
        if !has_pat_error {
            let mut matrix: Vec<Vec<NPat>> = Vec::with_capacity(norm_pats.len());
            for (npat, pat_span) in norm_pats {
                let row = vec![npat];
                if !self.is_pattern_useful(&matrix, &row, std::slice::from_ref(&scrut_ty)) {
                    self.diags.push(
                        Diagnostic::error("unreachable match arm", pat_span).with_code("E0321"),
                    );
                }
                matrix.push(row);
            }

            let witnesses =
                self.find_missing_witnesses(&matrix, std::slice::from_ref(&scrut_ty), 8);
            if !witnesses.is_empty() {
                let formatted: Vec<String> = witnesses
                    .iter()
                    .filter_map(|row| row.first())
                    .map(|w| self.format_witness(w))
                    .collect();
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "non-exhaustive match: missing pattern(s): {}",
                            formatted.join(", ")
                        ),
                        span,
                    )
                    .with_code("E0320"),
                );
            }
        }

        // Unify arm result types.
        if arms.is_empty() {
            return if scrut_ty == Ty::Never {
                Ty::Never
            } else {
                Ty::Error
            };
        }

        let mut res_ty: Option<Ty> = None;
        for (arm_ty, arm_span) in arm_tys {
            if arm_ty == Ty::Never {
                continue;
            }
            match &res_ty {
                None => {
                    if let Some(exp) = expected
                        && self.is_compatible(exp, &arm_ty, mode)
                    {
                        if arm_ty == Ty::IntVar {
                            res_ty = Some(exp.clone());
                        } else {
                            res_ty = Some(arm_ty);
                        }
                    } else {
                        res_ty = Some(arm_ty);
                    }
                }
                Some(acc) => {
                    if self.is_compatible(acc, &arm_ty, mode) {
                        if *acc == Ty::IntVar && arm_ty != Ty::IntVar {
                            res_ty = Some(arm_ty);
                        }
                    } else if self.is_compatible(&arm_ty, acc, mode) {
                        res_ty = Some(arm_ty);
                    } else if let Some(exp) = expected
                        && self.is_compatible(exp, acc, mode)
                        && self.is_compatible(exp, &arm_ty, mode)
                    {
                        res_ty = Some(exp.clone());
                    } else {
                        let acc_clone = acc.clone();
                        self.expect_compatible(&acc_clone, &arm_ty, arm_span, mode);
                    }
                }
            }
        }

        res_ty.unwrap_or(Ty::Never)
    }

    fn check_pattern(
        &mut self,
        pat: &Pattern,
        expected: &Ty,
        mode: Mode,
        bound_names: &mut HashMap<Symbol, Span>,
        has_error: &mut bool,
    ) -> NPat {
        match pat {
            Pattern::Wildcard { .. } => NPat::Wild,

            Pattern::Ident { name, span } => {
                if let Some(&prev_span) = bound_names.get(name) {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "identifier `{}` is bound more than once in the same pattern",
                                self.interner.resolve(*name)
                            ),
                            *span,
                        )
                        .with_code("E0201")
                        .with_label(prev_span, "first binding here"),
                    );
                } else {
                    bound_names.insert(*name, *span);
                    let local_ty = if *expected == Ty::IntVar {
                        if mode == Mode::Exec {
                            Ty::Int(Signedness::Signed, IntWidth::B64)
                        } else {
                            Ty::MathInt
                        }
                    } else {
                        expected.clone()
                    };
                    self.bind_local(Some(*name), local_ty, false, mode.is_erased(), *span);
                }
                NPat::Wild
            }

            Pattern::BoolLit { value, span } => {
                if *expected != Ty::Bool && *expected != Ty::Error {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "mismatched pattern: expected `{}`, found `bool`",
                                self.ty_name(expected)
                            ),
                            *span,
                        )
                        .with_code("E0310"),
                    );
                    *has_error = true;
                }
                NPat::Ctor(Ctor::Bool(*value), Vec::new())
            }

            Pattern::IntLit {
                base,
                suffix,
                neg,
                span,
            } => {
                let effective_ty = if let Some(suf) = suffix {
                    let lit_ty = self.check_int_lit(Some(*suf), *span, mode, Some(expected));
                    if lit_ty == Ty::Error {
                        *has_error = true;
                        return NPat::Wild;
                    }
                    if !self.is_compatible(expected, &lit_ty, mode) {
                        self.expect_compatible(expected, &lit_ty, *span, mode);
                        *has_error = true;
                        return NPat::Wild;
                    }
                    lit_ty
                } else {
                    if *expected != Ty::Error && !expected.is_any_int() {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "mismatched pattern: expected `{}`, found integer literal",
                                    self.ty_name(expected)
                                ),
                                *span,
                            )
                            .with_code("E0310"),
                        );
                        *has_error = true;
                        return NPat::Wild;
                    }
                    expected.clone()
                };

                if *neg && matches!(effective_ty, Ty::Int(Signedness::Unsigned, _) | Ty::MathNat) {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "cannot match unsigned type `{}` against negative integer pattern",
                                self.ty_name(&effective_ty)
                            ),
                            *span,
                        )
                        .with_code("E0310"),
                    );
                    *has_error = true;
                    return NPat::Wild;
                }

                let Some(mag) = parse_int_pattern_magnitude(self.sources, *span, *base, *neg)
                else {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "integer pattern is out of range for type `{}`",
                                self.ty_name(&effective_ty)
                            ),
                            *span,
                        )
                        .with_code("E0310"),
                    );
                    *has_error = true;
                    return NPat::Wild;
                };

                if let Ty::Int(sign, width) = effective_ty
                    && !int_pattern_in_range(mag, *neg, sign, width)
                {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "integer pattern is out of range for type `{}`",
                                self.ty_name(&effective_ty)
                            ),
                            *span,
                        )
                        .with_code("E0310"),
                    );
                    *has_error = true;
                    return NPat::Wild;
                }

                let signed_val = if *neg {
                    if mag > (i128::MAX as u128) {
                        *has_error = true;
                        return NPat::Wild;
                    }
                    -(mag as i128)
                } else {
                    if mag > (i128::MAX as u128) {
                        *has_error = true;
                        return NPat::Wild;
                    }
                    mag as i128
                };

                NPat::Ctor(Ctor::Int(signed_val), Vec::new())
            }

            Pattern::Tuple { elems, span } => {
                if elems.is_empty() && *expected == Ty::Unit {
                    return NPat::Ctor(Ctor::Unit, Vec::new());
                }
                match expected {
                    Ty::Tuple(ts) => {
                        if ts.len() != elems.len() {
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "tuple pattern has {} element(s), expected {}",
                                        elems.len(),
                                        ts.len()
                                    ),
                                    *span,
                                )
                                .with_code("E0310"),
                            );
                            *has_error = true;
                        }
                        let mut sub_pats = Vec::with_capacity(elems.len());
                        for (p, t) in elems.iter().zip(ts.iter()) {
                            sub_pats.push(self.check_pattern(p, t, mode, bound_names, has_error));
                        }
                        for p in elems.iter().skip(ts.len()) {
                            let _ = self.check_pattern(p, &Ty::Error, mode, bound_names, has_error);
                        }
                        NPat::Ctor(Ctor::Tuple(elems.len()), sub_pats)
                    }
                    Ty::Error => {
                        for p in elems {
                            let _ = self.check_pattern(p, &Ty::Error, mode, bound_names, has_error);
                        }
                        NPat::Wild
                    }
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "mismatched pattern: expected `{}`, found tuple",
                                    self.ty_name(expected)
                                ),
                                *span,
                            )
                            .with_code("E0310"),
                        );
                        *has_error = true;
                        for p in elems {
                            let _ = self.check_pattern(p, &Ty::Error, mode, bound_names, has_error);
                        }
                        NPat::Wild
                    }
                }
            }

            Pattern::Variant {
                segments,
                generics,
                fields,
                span,
            } => {
                let Some((eid, v_idx, preset_args)) = self.resolve_variant_path(segments, *span)
                else {
                    *has_error = true;
                    for f in fields {
                        let _ = self.check_pattern(f, &Ty::Error, mode, bound_names, has_error);
                    }
                    return NPat::Wild;
                };
                self.pat_variants.insert(*span, (eid, v_idx));

                let edef = self.symbols.enums[eid.0 as usize].clone();
                let (is_view, enum_args) = match expected {
                    Ty::Enum(exp_eid, args) if *exp_eid == eid => (false, args.clone()),
                    Ty::EnumView(exp_eid, args) if *exp_eid == eid => (true, args.clone()),
                    Ty::Error => (false, vec![Ty::Error; edef.type_params.len()]),
                    _ => {
                        let found_name = self.symbols.enum_display_name(eid, self.interner);
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "mismatched pattern: expected `{}`, found `{found_name}`",
                                    self.ty_name(expected)
                                ),
                                *span,
                            )
                            .with_code("E0310"),
                        );
                        *has_error = true;
                        (false, vec![Ty::Error; edef.type_params.len()])
                    }
                };

                // Validate explicit turbofish or preset type alias args against scrutinee type args.
                let explicit_args = if !generics.is_empty() {
                    let resolved = resolve_generic_args(
                        generics,
                        &self.symbols,
                        self.current_module,
                        &self.active_type_params,
                        true,
                        self.sources,
                        self.interner,
                        self.diags,
                    );
                    if !resolved.is_empty() {
                        Some(resolved)
                    } else {
                        preset_args
                    }
                } else {
                    preset_args
                };
                if let Some(exp_targs) = explicit_args {
                    if exp_targs.len() != edef.type_params.len() {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "enum `{}` expects {} type argument(s), found {}",
                                    self.interner.resolve(edef.name),
                                    edef.type_params.len(),
                                    exp_targs.len()
                                ),
                                *span,
                            )
                            .with_code("E0310"),
                        );
                        *has_error = true;
                    } else {
                        for (pat_arg, scrut_arg) in exp_targs.iter().zip(enum_args.iter()) {
                            let pat_cmp = if is_view {
                                pat_arg.view_sort()
                            } else {
                                pat_arg.clone()
                            };
                            if !self.is_compatible(scrut_arg, &pat_cmp, mode) {
                                self.expect_compatible(scrut_arg, &pat_cmp, *span, mode);
                                *has_error = true;
                            }
                        }
                    }
                }

                let enum_name = self.symbols.enum_name(eid, self.interner);
                let vdef = edef.variants[v_idx as usize].clone();
                let var_name = self.interner.resolve(vdef.name).to_string();

                if fields.len() != vdef.fields.len() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "variant `{enum_name}::{var_name}` has {} field(s), found {}",
                                vdef.fields.len(),
                                fields.len()
                            ),
                            *span,
                        )
                        .with_code("E0312"),
                    );
                    *has_error = true;
                }

                let mut sub_pats = Vec::with_capacity(vdef.fields.len());
                for (p, fty) in fields.iter().zip(vdef.fields.iter()) {
                    let subst_fty = fty.subst(&enum_args);
                    let expected_f = if is_view {
                        subst_fty.view_sort()
                    } else {
                        subst_fty
                    };
                    sub_pats.push(self.check_pattern(p, &expected_f, mode, bound_names, has_error));
                }
                for p in fields.iter().skip(vdef.fields.len()) {
                    let _ = self.check_pattern(p, &Ty::Error, mode, bound_names, has_error);
                }
                while sub_pats.len() < vdef.fields.len() {
                    sub_pats.push(NPat::Wild);
                }

                NPat::Ctor(Ctor::Variant(eid, v_idx), sub_pats)
            }
        }
    }

    fn ctor_field_tys(&self, ctor: &Ctor, ty: &Ty) -> Vec<Ty> {
        match (ctor, ty) {
            (Ctor::Tuple(_), Ty::Tuple(elems)) => elems.clone(),
            (Ctor::Variant(eid, v_idx), Ty::Enum(_, args)) => self.symbols.enums[eid.0 as usize]
                .variants[*v_idx as usize]
                .fields
                .iter()
                .map(|f| f.subst(args))
                .collect(),
            (Ctor::Variant(eid, v_idx), Ty::EnumView(_, args)) => {
                self.symbols.enums[eid.0 as usize].variants[*v_idx as usize]
                    .fields
                    .iter()
                    .map(|f| f.subst(args).view_sort())
                    .collect()
            }
            _ => Vec::new(),
        }
    }

    /// Finite constructor signature for `ty`, or `None` if `ty` has an open/infinite domain.
    fn finite_ctors(&self, ty: &Ty) -> Option<Vec<Ctor>> {
        match ty {
            Ty::Never => Some(Vec::new()),
            Ty::Bool => Some(vec![Ctor::Bool(false), Ctor::Bool(true)]),
            Ty::Unit => Some(vec![Ctor::Unit]),
            Ty::Tuple(elems) => Some(vec![Ctor::Tuple(elems.len())]),
            Ty::Enum(eid, _) | Ty::EnumView(eid, _) => {
                let count = self.symbols.enums[eid.0 as usize].variants.len();
                Some((0..count).map(|i| Ctor::Variant(*eid, i as u32)).collect())
            }
            _ => None,
        }
    }

    fn is_pattern_useful(&self, matrix: &[Vec<NPat>], row: &[NPat], col_tys: &[Ty]) -> bool {
        if col_tys.is_empty() {
            return matrix.is_empty();
        }
        let ty0 = &col_tys[0];
        let rest_tys = &col_tys[1..];
        let q0 = &row[0];
        let q_rest = &row[1..];

        match q0 {
            NPat::Ctor(c, q_args) => {
                let sub_tys = self.ctor_field_tys(c, ty0);
                let mut new_tys = Vec::with_capacity(sub_tys.len() + rest_tys.len());
                new_tys.extend(sub_tys.iter().cloned());
                new_tys.extend_from_slice(rest_tys);

                let mut new_row = Vec::with_capacity(q_args.len() + q_rest.len());
                new_row.extend(q_args.iter().cloned());
                new_row.extend_from_slice(q_rest);

                let spec_mat = specialize_matrix(matrix, c, sub_tys.len());
                self.is_pattern_useful(&spec_mat, &new_row, &new_tys)
            }
            NPat::Wild => {
                let head_ctors: HashSet<Ctor> = matrix
                    .iter()
                    .filter_map(|r| match &r[0] {
                        NPat::Ctor(c, _) => Some(c.clone()),
                        NPat::Wild => None,
                    })
                    .collect();

                if let Some(all_ctors) = self.finite_ctors(ty0) {
                    let is_complete = all_ctors.iter().all(|c| head_ctors.contains(c));
                    if is_complete {
                        for c in all_ctors {
                            let sub_tys = self.ctor_field_tys(&c, ty0);
                            let mut new_tys = Vec::with_capacity(sub_tys.len() + rest_tys.len());
                            new_tys.extend(sub_tys.iter().cloned());
                            new_tys.extend_from_slice(rest_tys);

                            let mut new_row = Vec::with_capacity(sub_tys.len() + q_rest.len());
                            new_row.resize(sub_tys.len(), NPat::Wild);
                            new_row.extend_from_slice(q_rest);

                            let spec_mat = specialize_matrix(matrix, &c, sub_tys.len());
                            if self.is_pattern_useful(&spec_mat, &new_row, &new_tys) {
                                return true;
                            }
                        }
                        return false;
                    }
                }

                let def_mat = default_matrix(matrix);
                self.is_pattern_useful(&def_mat, q_rest, rest_tys)
            }
        }
    }

    fn find_missing_witnesses(
        &self,
        matrix: &[Vec<NPat>],
        col_tys: &[Ty],
        limit: usize,
    ) -> Vec<Vec<Witness>> {
        if limit == 0 {
            return Vec::new();
        }
        if col_tys.is_empty() {
            return if matrix.is_empty() {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        }

        let ty0 = &col_tys[0];
        let rest_tys = &col_tys[1..];
        let head_ctors: HashSet<Ctor> = matrix
            .iter()
            .filter_map(|r| match &r[0] {
                NPat::Ctor(c, _) => Some(c.clone()),
                NPat::Wild => None,
            })
            .collect();

        let mut out = Vec::new();
        if let Some(all_ctors) = self.finite_ctors(ty0) {
            for c in all_ctors {
                if out.len() >= limit {
                    break;
                }
                let remaining = limit - out.len();
                let sub_tys = self.ctor_field_tys(&c, ty0);
                if head_ctors.contains(&c) {
                    let mut new_tys = Vec::with_capacity(sub_tys.len() + rest_tys.len());
                    new_tys.extend(sub_tys.iter().cloned());
                    new_tys.extend_from_slice(rest_tys);

                    let spec_mat = specialize_matrix(matrix, &c, sub_tys.len());
                    for mut w in self.find_missing_witnesses(&spec_mat, &new_tys, remaining) {
                        let rest_w = w.split_off(sub_tys.len());
                        let mut full = Vec::with_capacity(1 + rest_w.len());
                        full.push(witness_from_ctor(&c, w));
                        full.extend(rest_w);
                        out.push(full);
                    }
                } else {
                    // Missing head constructor: check if `default_matrix` leaves any `rest_tys` uncovered.
                    let def_mat = default_matrix(matrix);
                    for rest_w in self.find_missing_witnesses(&def_mat, rest_tys, remaining) {
                        let wilds = vec![Witness::Wild; sub_tys.len()];
                        let mut full = Vec::with_capacity(1 + rest_w.len());
                        full.push(witness_from_ctor(&c, wilds));
                        full.extend(rest_w);
                        out.push(full);
                    }
                }
            }
        } else {
            // Open/infinite domain (integers, etc.): uncovered iff default matrix leaves rest uncovered.
            let def_mat = default_matrix(matrix);
            for rest_w in self.find_missing_witnesses(&def_mat, rest_tys, limit) {
                let mut full = Vec::with_capacity(1 + rest_w.len());
                full.push(Witness::Wild);
                full.extend(rest_w);
                out.push(full);
            }
        }

        out
    }

    fn format_witness(&self, w: &Witness) -> String {
        match w {
            Witness::Wild => "_".into(),
            Witness::Bool(true) => "true".into(),
            Witness::Bool(false) => "false".into(),
            Witness::Unit => "()".into(),
            Witness::Tuple(elems) => {
                let parts: Vec<String> = elems.iter().map(|e| self.format_witness(e)).collect();
                format!("({})", parts.join(", "))
            }
            Witness::Variant(eid, v_idx, fields) => {
                let edef = &self.symbols.enums[eid.0 as usize];
                let vdef = &edef.variants[*v_idx as usize];
                let e_name = self.interner.resolve(edef.name);
                let v_name = self.interner.resolve(vdef.name);
                if fields.is_empty() {
                    format!("{e_name}::{v_name}")
                } else {
                    let parts: Vec<String> =
                        fields.iter().map(|f| self.format_witness(f)).collect();
                    format!("{e_name}::{v_name}({})", parts.join(", "))
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
enum NPat {
    Wild,
    Ctor(Ctor, Vec<NPat>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Ctor {
    Bool(bool),
    Int(i128),
    Unit,
    Tuple(usize),
    Variant(EnumId, u32),
}

#[derive(Clone, Debug)]
enum Witness {
    Wild,
    Bool(bool),
    Unit,
    Tuple(Vec<Witness>),
    Variant(EnumId, u32, Vec<Witness>),
}

fn witness_from_ctor(ctor: &Ctor, sub: Vec<Witness>) -> Witness {
    match ctor {
        Ctor::Bool(b) => Witness::Bool(*b),
        Ctor::Unit => Witness::Unit,
        Ctor::Tuple(_) => Witness::Tuple(sub),
        Ctor::Variant(eid, v_idx) => Witness::Variant(*eid, *v_idx, sub),
        Ctor::Int(_) => Witness::Wild,
    }
}

fn specialize_matrix(matrix: &[Vec<NPat>], ctor: &Ctor, arity: usize) -> Vec<Vec<NPat>> {
    let mut out = Vec::new();
    for row in matrix {
        match &row[0] {
            NPat::Ctor(c, args) if c == ctor => {
                let mut new_row = Vec::with_capacity(arity + row.len() - 1);
                new_row.extend(args.iter().cloned());
                while new_row.len() < arity {
                    new_row.push(NPat::Wild);
                }
                new_row.extend_from_slice(&row[1..]);
                out.push(new_row);
            }
            NPat::Wild => {
                let mut new_row = Vec::with_capacity(arity + row.len() - 1);
                new_row.resize(arity, NPat::Wild);
                new_row.extend_from_slice(&row[1..]);
                out.push(new_row);
            }
            _ => {}
        }
    }
    out
}

fn default_matrix(matrix: &[Vec<NPat>]) -> Vec<Vec<NPat>> {
    let mut out = Vec::new();
    for row in matrix {
        if matches!(row[0], NPat::Wild) {
            out.push(row[1..].to_vec());
        }
    }
    out
}

fn parse_int_pattern_magnitude(
    sources: &dyn SourceProvider,
    span: Span,
    base: IntBase,
    neg: bool,
) -> Option<u128> {
    let raw = sources.slice_span(span);
    let without_neg = if neg {
        raw.trim_start()
            .strip_prefix('-')
            .unwrap_or(raw)
            .trim_start()
    } else {
        raw.trim()
    };
    let stripped = strip_int_suffix(without_neg);
    let digits: String = stripped
        .trim_start_matches("0x")
        .trim_start_matches("0X")
        .trim_start_matches("0o")
        .trim_start_matches("0O")
        .trim_start_matches("0b")
        .trim_start_matches("0B")
        .chars()
        .filter(|&c| c != '_')
        .collect();
    u128::from_str_radix(&digits, base as u32).ok()
}

fn int_pattern_in_range(mag: u128, neg: bool, sign: Signedness, width: IntWidth) -> bool {
    let bits = width.bytes(PtrWidth::W64) * 8;
    match sign {
        Signedness::Unsigned => {
            if neg {
                return false;
            }
            let max = if bits >= 128 {
                u128::MAX
            } else {
                (1u128 << bits) - 1
            };
            mag <= max
        }
        Signedness::Signed => {
            let max_pos = (1u128 << (bits - 1)) - 1;
            let max_neg = 1u128 << (bits - 1);
            if neg { mag <= max_neg } else { mag <= max_pos }
        }
    }
}

fn identity_params(type_params: &[TypeParamDef]) -> Vec<Ty> {
    type_params
        .iter()
        .enumerate()
        .map(|(i, tp)| Ty::Param {
            index: i as u32,
            name: tp.name,
        })
        .collect()
}

fn refine_int_vars(existing: &Ty, concrete: &Ty) -> Option<Ty> {
    match (existing, concrete) {
        (Ty::IntVar, c) if c.is_any_int() && *c != Ty::IntVar => Some(c.clone()),
        (Ty::Seq(e), Ty::Seq(c)) => refine_int_vars(e, c).map(|r| Ty::Seq(Box::new(r))),
        (Ty::Array(e, en), Ty::Array(c, cn)) if en == cn => {
            refine_int_vars(e, c).map(|r| Ty::Array(Box::new(r), *en))
        }
        (Ty::Slice(e), Ty::Slice(c)) => refine_int_vars(e, c).map(|r| Ty::Slice(Box::new(r))),
        (
            Ty::Ref {
                is_mut: em,
                inner: ei,
            },
            Ty::Ref { inner: ci, .. },
        ) => refine_int_vars(ei, ci).map(|r| Ty::Ref {
            is_mut: *em,
            inner: Box::new(r),
        }),
        (
            Ty::RawPtr {
                is_mut: em,
                inner: ei,
            },
            Ty::RawPtr { inner: ci, .. },
        ) => refine_int_vars(ei, ci).map(|r| Ty::RawPtr {
            is_mut: *em,
            inner: Box::new(r),
        }),
        (Ty::Tuple(es), Ty::Tuple(cs)) if es.len() == cs.len() => {
            let mut changed = false;
            let mut out = Vec::with_capacity(es.len());
            for (e, c) in es.iter().zip(cs.iter()) {
                if let Some(r) = refine_int_vars(e, c) {
                    changed = true;
                    out.push(r);
                } else {
                    out.push(e.clone());
                }
            }
            if changed { Some(Ty::Tuple(out)) } else { None }
        }
        (Ty::Struct(a, aa), Ty::Struct(b, ba)) if a == b && aa.len() == ba.len() => {
            let mut changed = false;
            let mut out = Vec::with_capacity(aa.len());
            for (e, c) in aa.iter().zip(ba.iter()) {
                if let Some(r) = refine_int_vars(e, c) {
                    changed = true;
                    out.push(r);
                } else {
                    out.push(e.clone());
                }
            }
            if changed {
                Some(Ty::Struct(*a, out))
            } else {
                None
            }
        }
        (Ty::Enum(a, aa), Ty::Enum(b, ba)) if a == b && aa.len() == ba.len() => {
            let mut changed = false;
            let mut out = Vec::with_capacity(aa.len());
            for (e, c) in aa.iter().zip(ba.iter()) {
                if let Some(r) = refine_int_vars(e, c) {
                    changed = true;
                    out.push(r);
                } else {
                    out.push(e.clone());
                }
            }
            if changed {
                Some(Ty::Enum(*a, out))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn unify_param_pattern(pattern: &Ty, concrete: &Ty, slots: &mut [Option<Ty>], mode: Mode) {
    if matches!(concrete, Ty::Error | Ty::Never) {
        return;
    }
    match pattern {
        Ty::Param { index, .. } => {
            let idx = *index as usize;
            if idx < slots.len() {
                match &slots[idx] {
                    None => slots[idx] = Some(concrete.clone()),
                    Some(existing) => {
                        if let Some(refined) = refine_int_vars(existing, concrete) {
                            slots[idx] = Some(refined);
                        }
                    }
                }
            }
        }
        Ty::Ref { inner: p_in, .. } => {
            if let Ty::Ref { inner: c_in, .. } = concrete {
                if let (Ty::Slice(pe), Ty::Array(ce, _)) = (p_in.as_ref(), c_in.as_ref()) {
                    unify_param_pattern(pe, ce, slots, mode);
                } else {
                    unify_param_pattern(p_in, c_in, slots, mode);
                }
            }
        }
        Ty::RawPtr { inner: p_in, .. } => {
            if let Ty::RawPtr { inner: c_in, .. } = concrete {
                unify_param_pattern(p_in, c_in, slots, mode);
            }
        }
        Ty::Array(pe, _) => {
            if let Ty::Array(ce, _) = concrete {
                unify_param_pattern(pe, ce, slots, mode);
            }
        }
        Ty::Slice(pe) => match concrete {
            Ty::Slice(ce) | Ty::Array(ce, _) => unify_param_pattern(pe, ce, slots, mode),
            _ => {}
        },
        Ty::Seq(pe) => {
            if let Ty::Seq(ce) = concrete {
                unify_param_pattern(pe, ce, slots, mode);
            }
        }
        Ty::Tuple(pes) => {
            if let Ty::Tuple(ces) = concrete
                && pes.len() == ces.len()
            {
                for (p, c) in pes.iter().zip(ces.iter()) {
                    unify_param_pattern(p, c, slots, mode);
                }
            }
        }
        Ty::Struct(pid, pargs) => match concrete {
            Ty::Struct(cid, cargs) if pid == cid && pargs.len() == cargs.len() => {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, slots, mode);
                }
            }
            Ty::StructView(cid, cargs)
                if mode.is_erased() && pid == cid && pargs.len() == cargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, slots, mode);
                }
            }
            _ => {}
        },
        Ty::StructView(pid, pargs) => match concrete {
            Ty::StructView(cid, cargs) if pid == cid && pargs.len() == cargs.len() => {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, slots, mode);
                }
            }
            Ty::Struct(cid, cargs)
                if mode.is_erased() && pid == cid && pargs.len() == cargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, slots, mode);
                }
            }
            _ => {}
        },
        Ty::Enum(pid, pargs) => match concrete {
            Ty::Enum(cid, cargs) if pid == cid && pargs.len() == cargs.len() => {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, slots, mode);
                }
            }
            Ty::EnumView(cid, cargs)
                if mode.is_erased() && pid == cid && pargs.len() == cargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, slots, mode);
                }
            }
            _ => {}
        },
        Ty::EnumView(pid, pargs) => match concrete {
            Ty::EnumView(cid, cargs) if pid == cid && pargs.len() == cargs.len() => {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, slots, mode);
                }
            }
            Ty::Enum(cid, cargs)
                if mode.is_erased() && pid == cid && pargs.len() == cargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, slots, mode);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

/// Substitute `ty` using `slots` only if EVERY `Ty::Param` referenced inside `ty`
/// has already been resolved to `Some(...)`, preventing callee type params from
/// colliding with caller type params.
fn partial_subst(ty: &Ty, slots: &[Option<Ty>]) -> Option<Ty> {
    match ty {
        Ty::Param { index, .. } => slots.get(*index as usize).and_then(|s| s.clone()),
        Ty::Seq(e) => Some(Ty::Seq(Box::new(partial_subst(e, slots)?))),
        Ty::Array(e, n) => Some(Ty::Array(Box::new(partial_subst(e, slots)?), *n)),
        Ty::Slice(e) => Some(Ty::Slice(Box::new(partial_subst(e, slots)?))),
        Ty::Ref { is_mut, inner } => Some(Ty::Ref {
            is_mut: *is_mut,
            inner: Box::new(partial_subst(inner, slots)?),
        }),
        Ty::RawPtr { is_mut, inner } => Some(Ty::RawPtr {
            is_mut: *is_mut,
            inner: Box::new(partial_subst(inner, slots)?),
        }),
        Ty::Tuple(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(partial_subst(e, slots)?);
            }
            Some(Ty::Tuple(out))
        }
        Ty::Struct(id, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(partial_subst(a, slots)?);
            }
            Some(Ty::Struct(*id, out))
        }
        Ty::StructView(id, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(partial_subst(a, slots)?);
            }
            Some(Ty::StructView(*id, out))
        }
        Ty::Enum(id, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(partial_subst(a, slots)?);
            }
            Some(Ty::Enum(*id, out))
        }
        Ty::EnumView(id, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(partial_subst(a, slots)?);
            }
            Some(Ty::EnumView(*id, out))
        }
        _ => Some(ty.clone()),
    }
}

fn default_int_vars(ty: &Ty, default_int: &Ty) -> Ty {
    match ty {
        Ty::IntVar => default_int.clone(),
        Ty::Seq(e) => Ty::Seq(Box::new(default_int_vars(e, default_int))),
        Ty::Array(e, n) => Ty::Array(Box::new(default_int_vars(e, default_int)), *n),
        Ty::Slice(e) => Ty::Slice(Box::new(default_int_vars(e, default_int))),
        Ty::Ref { is_mut, inner } => Ty::Ref {
            is_mut: *is_mut,
            inner: Box::new(default_int_vars(inner, default_int)),
        },
        Ty::RawPtr { is_mut, inner } => Ty::RawPtr {
            is_mut: *is_mut,
            inner: Box::new(default_int_vars(inner, default_int)),
        },
        Ty::Tuple(elems) => Ty::Tuple(
            elems
                .iter()
                .map(|e| default_int_vars(e, default_int))
                .collect(),
        ),
        Ty::Struct(id, args) => Ty::Struct(
            *id,
            args.iter()
                .map(|a| default_int_vars(a, default_int))
                .collect(),
        ),
        Ty::StructView(id, args) => Ty::StructView(
            *id,
            args.iter()
                .map(|a| default_int_vars(a, default_int))
                .collect(),
        ),
        Ty::Enum(id, args) => Ty::Enum(
            *id,
            args.iter()
                .map(|a| default_int_vars(a, default_int))
                .collect(),
        ),
        Ty::EnumView(id, args) => Ty::EnumView(
            *id,
            args.iter()
                .map(|a| default_int_vars(a, default_int))
                .collect(),
        ),
        _ => ty.clone(),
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
        Expr::MethodCall { receiver, args, .. } => {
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
