//! Pass 2: Modal checker (`Exec`/`Spec`/`Proof`), type checker, and affine
//! borrow checker — mirroring `lean/Sigillum/Typing.lean` 1-to-1.

mod calls;
mod expr;
mod generics;
mod loans;
mod pat;
mod recursion;

use std::collections::HashMap;

use diagnostics::{Diagnostic, DiagnosticBag, SourceProvider, Span};
use lexer::{Interner, Symbol};
use parser::{
    Block, ContractClause, ExprId, ExternFnDecl, FnDecl, FnKind, Item, Program, Stmt, StructDecl,
    TheoremDecl, TraitDecl, TypeExpr,
};

use crate::symbols::{
    ConstParamDef, DefId, LocalInfo, ResolvedPath, SemaResult, SymbolTable, TypeParamDef,
    resolve_type_expr,
};
use crate::ty::{ConstVal, EnumId, IntWidth, Mode, ModuleId, Signedness, StructId, TraitId, Ty};

use generics::{const_vals_compatible, identity_const_params, identity_params, refine_int_vars};
use loans::{PermState, ScopeFrame};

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
        expr_const_args: HashMap::new(),
        pat_variants: HashMap::new(),
        quant_binder_types: HashMap::new(),
        locals: Vec::new(),
        perms: Vec::new(),
        scopes: Vec::new(),
        active_type_params: Vec::new(),
        active_const_params: Vec::new(),
        active_self_ty: None,
        active_impl_trait: None,
        in_unsafe: false,
        in_sealed_fn: false,
        in_loop_depth: 0,
        allow_old: false,
        result_ty: None,
        fn_ret_ty: None,
    };

    let mut next_mod_id = 1u32;
    let mut struct_idx = 0usize;
    let mut trait_idx = 0usize;
    let mut fn_idx = 0usize;
    let mut extern_fn_idx = 0usize;
    let mut thm_idx = 0usize;
    let mut ax_idx = 0usize;
    let mut const_idx = 0usize;

    checker.check_module_items(
        &program.items,
        ModuleId::ROOT,
        &mut next_mod_id,
        &mut struct_idx,
        &mut trait_idx,
        &mut fn_idx,
        &mut extern_fn_idx,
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
        expr_const_args: checker.expr_const_args,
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
    expr_const_args: HashMap<ExprId, Vec<ConstVal>>,
    pat_variants: HashMap<Span, (EnumId, u32)>,
    quant_binder_types: HashMap<Span, Ty>,
    locals: Vec<LocalInfo>,
    perms: Vec<PermState>,
    scopes: Vec<ScopeFrame>,
    active_type_params: Vec<TypeParamDef>,
    active_const_params: Vec<ConstParamDef>,
    active_self_ty: Option<Ty>,
    active_impl_trait: Option<TraitId>,
    in_unsafe: bool,
    in_sealed_fn: bool,
    in_loop_depth: usize,
    allow_old: bool,
    result_ty: Option<Ty>,
    fn_ret_ty: Option<Ty>,
}

impl<'a> Checker<'a> {
    fn is_copy(&self, ty: &Ty) -> bool {
        self.symbols.is_ty_copy(ty, &self.active_type_params)
    }

    fn is_self_type_sym(&self, sym: Symbol) -> bool {
        self.interner.resolve(sym) == "Self"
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
        struct_idx: &mut usize,
        trait_idx: &mut usize,
        fn_idx: &mut usize,
        extern_fn_idx: &mut usize,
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
                            struct_idx,
                            trait_idx,
                            fn_idx,
                            extern_fn_idx,
                            thm_idx,
                            ax_idx,
                            const_idx,
                        );
                    }
                }
                Item::Struct(s) => {
                    debug_assert_eq!(self.symbols.structs[*struct_idx].module, mod_id);
                    self.check_struct_invariants(s, *struct_idx);
                    *struct_idx += 1;
                }
                Item::Trait(tr) => {
                    debug_assert_eq!(self.symbols.traits[*trait_idx].module, mod_id);
                    self.check_trait(tr, *trait_idx);
                    *trait_idx += 1;
                }
                Item::Impl(imp) => {
                    let prev_impl_trait = self.active_impl_trait;
                    self.active_impl_trait = imp.trait_ref.as_ref().and_then(|tr_ref| {
                        let TypeExpr::Path { segments, .. } = tr_ref else {
                            return None;
                        };
                        match self.symbols.peek_path_in_mod(segments, mod_id) {
                            Some(ResolvedPath::Item {
                                def: DefId::Trait(tid),
                                ..
                            }) => Some(tid),
                            _ => None,
                        }
                    });
                    for m in &imp.methods {
                        debug_assert_eq!(self.symbols.fns[*fn_idx].module, mod_id);
                        self.check_fn(m, *fn_idx);
                        *fn_idx += 1;
                    }
                    for p in &imp.proofs {
                        debug_assert_eq!(self.symbols.theorems[*thm_idx].module, mod_id);
                        self.check_theorem(p, *thm_idx);
                        *thm_idx += 1;
                    }
                    self.active_impl_trait = prev_impl_trait;
                }
                Item::Fn(f) => {
                    debug_assert_eq!(self.symbols.fns[*fn_idx].module, mod_id);
                    self.check_fn(f, *fn_idx);
                    *fn_idx += 1;
                }
                Item::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        debug_assert_eq!(self.symbols.extern_fns[*extern_fn_idx].module, mod_id);
                        self.check_extern_fn(ef, *extern_fn_idx);
                        *extern_fn_idx += 1;
                    }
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
                Item::Enum(_) | Item::TypeAlias(_) | Item::Use(_) | Item::Error { .. } => {}
            }
        }

        self.current_module = prev_mod;
    }

    fn check_struct_invariants(&mut self, s: &StructDecl, struct_idx: usize) {
        if s.invariants.is_empty() {
            return;
        }
        let sdef = self.symbols.structs[struct_idx].clone();
        self.active_type_params = sdef.type_params.clone();
        self.active_const_params = sdef.const_params.clone();
        let self_ty = Ty::Struct(
            sdef.id,
            identity_params(&sdef.type_params),
            identity_const_params(&sdef.const_params),
        );
        self.active_self_ty = Some(self_ty.clone());
        self.scopes.clear();
        self.push_scope();
        self.allow_old = false;
        self.result_ty = None;

        if let Some(self_sym) = self.interner.lookup("self") {
            self.bind_local(Some(self_sym), self_ty, false, true, s.span);
        }

        for clause in &s.invariants {
            if let ContractClause::Invariant { expr, .. } = clause {
                let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                self.expect_prop(&ty, expr.span());
            }
        }

        self.pop_scope();
        self.active_type_params.clear();
        self.active_const_params.clear();
        self.active_self_ty = None;
    }

    fn check_trait(&mut self, tr: &TraitDecl, trait_idx: usize) {
        let tdef = self.symbols.traits[trait_idx].clone();
        let tid = tdef.id;
        let self_sym = self
            .interner
            .lookup("Self")
            .or_else(|| self.interner.lookup("self"))
            .unwrap_or(tr.name);
        let self_ty = Ty::Param {
            index: 0,
            name: self_sym,
        };

        let prev_impl_trait = self.active_impl_trait;
        self.active_type_params = vec![TypeParamDef {
            name: self_sym,
            is_copy: false,
            bounds: vec![tid],
            span: tr.span,
        }];
        self.active_const_params.clear();
        self.active_self_ty = Some(self_ty);
        self.active_impl_trait = Some(tid);

        for m_decl in &tr.methods {
            let Some(m_sig) = tdef.methods.iter().find(|ms| ms.span == m_decl.span) else {
                continue;
            };
            self.scopes.clear();
            self.push_scope();
            for p in &m_sig.params {
                self.bind_local(Some(p.name), p.ty.clone(), p.is_mut, true, p.span);
            }
            let mut seen_decreases = false;
            for clause in &m_decl.contracts {
                match clause {
                    ContractClause::Requires { expr, .. } => {
                        if m_decl.kind != FnKind::Spec {
                            self.allow_old = false;
                            self.result_ty = None;
                            let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                            self.expect_prop(&ty, expr.span());
                        }
                    }
                    ContractClause::Ensures { expr, .. } => {
                        if m_decl.kind != FnKind::Spec {
                            self.allow_old = true;
                            self.result_ty = Some(m_sig.ret.clone());
                            let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                            self.expect_prop(&ty, expr.span());
                        }
                    }
                    ContractClause::Decreases { expr, span } => {
                        if seen_decreases {
                            self.diags.push(
                                Diagnostic::error(
                                    "duplicate `decreases` clause on trait method",
                                    *span,
                                )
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
            self.pop_scope();
        }

        for law_decl in &tr.laws {
            let Some(law_sig) = tdef.laws.iter().find(|ls| ls.span == law_decl.span) else {
                continue;
            };
            self.scopes.clear();
            self.push_scope();
            self.allow_old = false;
            self.result_ty = None;
            for p in &law_sig.params {
                self.bind_local(Some(p.name), p.ty.clone(), false, true, p.span);
            }
            for clause in &law_decl.contracts {
                match clause {
                    ContractClause::Requires { expr, .. }
                    | ContractClause::Ensures { expr, .. } => {
                        let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                        self.expect_prop(&ty, expr.span());
                    }
                    ContractClause::Decreases { span, .. } => {
                        self.diags.push(
                            Diagnostic::error("`decreases` is not allowed on trait laws", *span)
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
        }

        self.active_type_params.clear();
        self.active_const_params.clear();
        self.active_self_ty = None;
        self.active_impl_trait = prev_impl_trait;
        self.allow_old = false;
        self.result_ty = None;
    }

    fn check_fn(&mut self, f: &FnDecl, fn_idx: usize) {
        let sig = self.symbols.fns[fn_idx].clone();
        if sig.module == ModuleId::ROOT
            && sig.impl_owner.is_none()
            && self.interner.resolve(f.name) == "main"
            && (!sig.type_params.is_empty() || !sig.const_params.is_empty())
        {
            self.diags.push(
                Diagnostic::error(
                    "`main` function cannot have generic type or const parameters",
                    f.span,
                )
                .with_code("E0310"),
            );
        }
        self.active_type_params = sig.type_params.clone();
        self.active_const_params = sig.const_params.clone();
        self.active_self_ty = sig.self_ty.clone();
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
        self.active_const_params.clear();
        self.active_self_ty = None;
        self.in_unsafe = prev_unsafe;
        self.in_sealed_fn = prev_sealed;
        self.fn_ret_ty = None;
        self.allow_old = false;
        self.result_ty = None;
    }

    fn check_extern_fn(&mut self, ef: &ExternFnDecl, extern_fn_idx: usize) {
        let sig = self.symbols.extern_fns[extern_fn_idx].clone();
        self.active_type_params.clear();
        self.active_const_params.clear();
        self.active_self_ty = None;
        self.scopes.clear();
        self.push_scope();

        for p in &sig.params {
            self.bind_local(Some(p.name), p.ty.clone(), p.is_mut, false, p.span);
        }

        for clause in &ef.contracts {
            match clause {
                ContractClause::Requires { expr, .. } => {
                    self.allow_old = false;
                    self.result_ty = None;
                    let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                    self.expect_prop(&ty, expr.span());
                }
                ContractClause::Ensures { expr, .. } => {
                    self.allow_old = true;
                    self.result_ty = Some(sig.ret.clone());
                    let ty = self.check_expr(expr, Mode::Spec, Some(&Ty::Prop), None);
                    self.expect_prop(&ty, expr.span());
                }
                ContractClause::Decreases { span, .. } => {
                    self.diags.push(
                        Diagnostic::error(
                            "`decreases` is not allowed on `extern` functions",
                            *span,
                        )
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
        self.allow_old = false;
        self.result_ty = None;
    }

    fn check_theorem(&mut self, t: &TheoremDecl, thm_idx: usize) {
        let sig = self.symbols.theorems[thm_idx].clone();
        self.active_type_params = sig.type_params.clone();
        self.active_const_params = sig.const_params.clone();
        self.active_self_ty = sig.self_ty.clone();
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
        self.active_const_params.clear();
        self.active_self_ty = None;
        self.fn_ret_ty = None;
    }

    fn check_axiom(&mut self, a: &parser::AxiomDecl, ax_idx: usize) {
        let sig = self.symbols.axioms[ax_idx].clone();
        self.active_type_params = sig.type_params.clone();
        self.active_const_params = sig.const_params.clone();
        self.active_self_ty = None;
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
        self.active_const_params.clear();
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
                        &self.active_const_params,
                        self.active_self_ty.as_ref(),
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
            (Ty::Struct(a, aa, ac), Ty::Struct(b, ba, bc))
                if a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y)) =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(x, y, mode))
            }
            (Ty::StructView(a, aa, ac), Ty::StructView(b, ba, bc))
                if a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y)) =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(x, y, mode))
            }
            (Ty::Enum(a, aa, ac), Ty::Enum(b, ba, bc))
                if a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y)) =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(x, y, mode))
            }
            (Ty::EnumView(a, aa, ac), Ty::EnumView(b, ba, bc))
                if a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y)) =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(x, y, mode))
            }
            (Ty::Struct(a, aa, ac), Ty::StructView(b, ba, bc))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y)) =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(&x.view_sort(), y, mode))
            }
            (Ty::StructView(a, aa, ac), Ty::Struct(b, ba, bc))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y)) =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(x, &y.view_sort(), mode))
            }
            (Ty::Enum(a, aa, ac), Ty::EnumView(b, ba, bc))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y)) =>
            {
                aa.iter()
                    .zip(ba.iter())
                    .all(|(x, y)| self.is_compatible(&x.view_sort(), y, mode))
            }
            (Ty::EnumView(a, aa, ac), Ty::Enum(b, ba, bc))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y)) =>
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
            (Ty::Array(e, en), Ty::Array(f, fn_)) if const_vals_compatible(*en, *fn_) => {
                self.is_compatible(e, f, mode)
            }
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
            (Ty::Struct(a, aa, ac), Ty::Struct(b, ba, bc))
                if a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y))
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(x, y, mode) && self.is_compatible(y, x, mode)
                    }) =>
            {
                let merged: Vec<Ty> = aa
                    .iter()
                    .zip(ba.iter())
                    .map(|(x, y)| refine_int_vars(x, y).unwrap_or_else(|| x.clone()))
                    .collect();
                Ty::Struct(*a, merged, ac.clone())
            }
            (Ty::Enum(a, aa, ac), Ty::Enum(b, ba, bc))
                if a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y))
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(x, y, mode) && self.is_compatible(y, x, mode)
                    }) =>
            {
                let merged: Vec<Ty> = aa
                    .iter()
                    .zip(ba.iter())
                    .map(|(x, y)| refine_int_vars(x, y).unwrap_or_else(|| x.clone()))
                    .collect();
                Ty::Enum(*a, merged, ac.clone())
            }
            (Ty::Struct(a, aa, ac), Ty::StructView(b, ba, bc))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y))
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(&x.view_sort(), y, mode)
                            && self.is_compatible(y, &x.view_sort(), mode)
                    }) =>
            {
                Ty::StructView(*a, aa.iter().map(Ty::view_sort).collect(), ac.clone())
            }
            (Ty::StructView(a, aa, ac), Ty::Struct(b, ba, bc))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y))
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(x, &y.view_sort(), mode)
                            && self.is_compatible(&y.view_sort(), x, mode)
                    }) =>
            {
                Ty::StructView(*a, ba.iter().map(Ty::view_sort).collect(), bc.clone())
            }
            (Ty::Enum(a, aa, ac), Ty::EnumView(b, ba, bc))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y))
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(&x.view_sort(), y, mode)
                            && self.is_compatible(y, &x.view_sort(), mode)
                    }) =>
            {
                Ty::EnumView(*a, aa.iter().map(Ty::view_sort).collect(), ac.clone())
            }
            (Ty::EnumView(a, aa, ac), Ty::Enum(b, ba, bc))
                if mode.is_erased()
                    && a == b
                    && aa.len() == ba.len()
                    && ac.len() == bc.len()
                    && ac
                        .iter()
                        .zip(bc.iter())
                        .all(|(&x, &y)| const_vals_compatible(x, y))
                    && aa.iter().zip(ba.iter()).all(|(x, y)| {
                        self.is_compatible(x, &y.view_sort(), mode)
                            && self.is_compatible(&y.view_sort(), x, mode)
                    }) =>
            {
                Ty::EnumView(*a, ba.iter().map(Ty::view_sort).collect(), bc.clone())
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
}
