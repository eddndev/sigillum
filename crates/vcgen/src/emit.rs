//! Verification Condition (VC) representation and generation from checked AST.

use std::collections::HashMap;

use diagnostics::Span;
use lexer::{IntBase, Interner, Symbol};
use parser::{
    AssignOp, AxiomDecl, BinOp, Block, ContractClause, ElseBranch, Expr, FnDecl, FnKind, Item,
    PrimType, Program, QuantifierKind, Stmt, TheoremDecl, TypeExpr, UnaryOp,
};
use sema::{DefId, IntWidth, PtrWidth, SemaResult, Signedness, Ty};

/// Category of a static verification obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcKind {
    ArithOverflow,
    DivByZero,
    ShiftBounds,
    CastRange,
    SliceBounds,
    Assert,
    Postcondition,
    CallPrecondition,
    LoopInvariantInit,
    LoopInvariantPreserve,
    LoopDecreasesNonNeg,
    LoopDecreasesStrict,
}

/// A single self-contained verification condition emitted for Lean 4 discharge.
#[derive(Clone, Debug)]
pub struct Vc {
    pub id: usize,
    pub fn_name: String,
    pub kind: VcKind,
    pub label: String,
    pub span: Span,
    /// Lean 4 universally quantified variables `(name, LeanType)`.
    pub binders: Vec<(String, String)>,
    /// Logical hypotheses (`Prop` expressions in Lean 4).
    pub hypotheses: Vec<String>,
    /// Target goal (`Prop` expression in Lean 4).
    pub goal: String,
    /// If `Some(reason)`, this obligation could not be faithfully translated
    /// into the Lean 4 `omega` fragment and must be rejected with `E0501`
    /// rather than silently skipped.
    pub unsupported_reason: Option<String>,
}

/// Generate all static verification conditions for a semantically checked program.
pub fn generate_vcs(
    program: &Program,
    sema: &SemaResult,
    src: &str,
    interner: &Interner,
    ptr_width: PtrWidth,
) -> Vec<Vc> {
    let mut fn_decls = Vec::new();
    let mut theorem_decls = Vec::new();
    let mut axiom_decls = Vec::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => fn_decls.push(f),
            Item::Theorem(t) => theorem_decls.push(t),
            Item::Axiom(a) => axiom_decls.push(a),
            _ => {}
        }
    }

    let mut vcgen = VcGen {
        fn_decls,
        theorem_decls,
        axiom_decls,
        sema,
        src,
        interner,
        ptr_width,
        vcs: Vec::new(),
        fn_name: String::new(),
        binders: Vec::new(),
        hyps: Vec::new(),
        var_expr: HashMap::new(),
        var_types: HashMap::new(),
        old_expr: HashMap::new(),
        slice_len_var: HashMap::new(),
        fresh_counter: 0,
    };

    for item in &program.items {
        if let Item::Fn(f) = item
            && f.kind != FnKind::Spec
        {
            vcgen.gen_fn(f);
        }
    }

    vcgen.vcs
}

struct TranslateEnv<'a> {
    var_expr: &'a HashMap<Symbol, String>,
    old_expr: &'a HashMap<Symbol, String>,
    slice_len_var: &'a HashMap<Symbol, String>,
    result_term: Option<&'a str>,
}

struct VcGen<'a> {
    fn_decls: Vec<&'a FnDecl>,
    theorem_decls: Vec<&'a TheoremDecl>,
    axiom_decls: Vec<&'a AxiomDecl>,
    sema: &'a SemaResult,
    src: &'a str,
    interner: &'a Interner,
    ptr_width: PtrWidth,
    vcs: Vec<Vc>,
    fn_name: String,
    binders: Vec<(String, String)>,
    hyps: Vec<String>,
    /// Current symbolic Lean term for each runtime variable name.
    var_expr: HashMap<Symbol, String>,
    /// Underlying value type for each variable (for `&mut T`, stores `T`).
    var_types: HashMap<Symbol, Ty>,
    /// Entry-state symbolic Lean term for `old(...)`.
    old_expr: HashMap<Symbol, String>,
    /// Symbolic Lean `Int` variable representing `.len()` for slice/array params/locals.
    slice_len_var: HashMap<Symbol, String>,
    fresh_counter: usize,
}

impl<'a> VcGen<'a> {
    fn fresh_name(&mut self, prefix: &str) -> String {
        let n = self.fresh_counter;
        self.fresh_counter += 1;
        format!("_{prefix}_{n}")
    }

    fn current_env<'b>(&'b self, result_term: Option<&'b str>) -> TranslateEnv<'b> {
        TranslateEnv {
            var_expr: &self.var_expr,
            old_expr: &self.old_expr,
            slice_len_var: &self.slice_len_var,
            result_term,
        }
    }

    fn push_vc(&mut self, kind: VcKind, label: impl Into<String>, span: Span, goal: String) {
        let id = self.vcs.len();
        self.vcs.push(Vc {
            id,
            fn_name: self.fn_name.clone(),
            kind,
            label: label.into(),
            span,
            binders: self.binders.clone(),
            hypotheses: self.hyps.clone(),
            goal,
            unsupported_reason: None,
        });
    }

    fn push_unsupported(
        &mut self,
        kind: VcKind,
        label: impl Into<String>,
        span: Span,
        reason: impl Into<String>,
    ) {
        let id = self.vcs.len();
        self.vcs.push(Vc {
            id,
            fn_name: self.fn_name.clone(),
            kind,
            label: label.into(),
            span,
            binders: self.binders.clone(),
            hypotheses: self.hyps.clone(),
            goal: "False".into(),
            unsupported_reason: Some(reason.into()),
        });
    }

    fn int_bounds_prop(&self, ty: &Ty, term: &str) -> Option<String> {
        let Ty::Int(sign, width) = ty else {
            return None;
        };
        let (min_s, max_s) = int_range_strings(*sign, *width, self.ptr_width);
        Some(format!("({min_s} <= ({term}) ∧ ({term}) <= {max_s})"))
    }

    fn lean_type_for(&self, ty: &Ty) -> &'static str {
        if *ty == Ty::Bool { "Bool" } else { "Int" }
    }

    fn fresh_bounded_binder(&mut self, prefix: &str, ty: &Ty) -> Option<String> {
        match ty {
            Ty::Int(_, _) | Ty::MathInt | Ty::MathNat | Ty::Bool => {
                let fresh = self.fresh_name(prefix);
                let lean_ty = self.lean_type_for(ty);
                self.binders.push((fresh.clone(), lean_ty.into()));
                if let Some(b) = self.int_bounds_prop(ty, &fresh) {
                    self.hyps.push(b);
                } else if *ty == Ty::MathNat {
                    self.hyps.push(format!("(0 <= ({fresh}))"));
                }
                Some(fresh)
            }
            _ => None,
        }
    }

    fn havoc_var(&mut self, sym: Symbol) {
        if !self.var_expr.contains_key(&sym) {
            return;
        }
        let ty = self.var_types.get(&sym).cloned().unwrap_or(Ty::Error);
        let name = self.interner.resolve(sym);
        let fresh = self.fresh_name(name);
        let lean_ty = self.lean_type_for(&ty);
        self.binders.push((fresh.clone(), lean_ty.into()));
        if let Some(b) = self.int_bounds_prop(&ty, &fresh) {
            self.hyps.push(b);
        } else if ty == Ty::MathNat {
            self.hyps.push(format!("(0 <= ({fresh}))"));
        }
        self.var_expr.insert(sym, fresh);
    }

    fn place_ty_expr(&self, place: &Expr) -> Ty {
        if let Some(ty) = self.sema.expr_types.get(&place.id())
            && *ty != Ty::Error
        {
            return ty.clone();
        }
        match place {
            Expr::Unary {
                op: UnaryOp::Deref,
                operand,
                ..
            } => match self.place_ty_expr(operand) {
                Ty::Ref { inner, .. } | Ty::RawPtr { inner, .. } => *inner,
                other => other,
            },
            Expr::Index { target, .. } => {
                let t = self.place_ty_expr(target);
                match t {
                    Ty::Slice(elem) | Ty::Array(elem, _) => *elem,
                    Ty::Ref { inner, .. } => match *inner {
                        Ty::Slice(elem) | Ty::Array(elem, _) => *elem,
                        _ => Ty::Error,
                    },
                    _ => Ty::Error,
                }
            }
            Expr::Path { segments, .. } if segments.len() == 1 => self
                .var_types
                .get(&segments[0])
                .cloned()
                .unwrap_or(Ty::Error),
            _ => Ty::Error,
        }
    }

    fn gen_fn(&mut self, f: &FnDecl) {
        self.fn_name = self.interner.resolve(f.name).to_string();
        self.binders.clear();
        self.hyps.clear();
        self.var_expr.clear();
        self.var_types.clear();
        self.old_expr.clear();
        self.slice_len_var.clear();
        self.fresh_counter = 0;

        // Find resolved signature for `f`.
        let sig = self
            .sema
            .symbols
            .fns
            .iter()
            .find(|s| s.name == f.name && s.span == f.span)
            .cloned();

        if let Some(sig) = &sig {
            for p in &sig.params {
                let pname = self.interner.resolve(p.name);
                let lean_var = sanitize_lean_ident(pname);
                match &p.ty {
                    Ty::Int(_, _) | Ty::MathInt | Ty::MathNat => {
                        self.binders.push((lean_var.clone(), "Int".into()));
                        if let Some(b) = self.int_bounds_prop(&p.ty, &lean_var) {
                            self.hyps.push(b);
                        } else if p.ty == Ty::MathNat {
                            self.hyps.push(format!("(0 <= {lean_var})"));
                        }
                        self.var_expr.insert(p.name, lean_var.clone());
                        self.var_types.insert(p.name, p.ty.clone());
                        self.old_expr.insert(p.name, lean_var);
                    }
                    Ty::Bool => {
                        self.binders.push((lean_var.clone(), "Bool".into()));
                        self.var_expr.insert(p.name, lean_var.clone());
                        self.var_types.insert(p.name, Ty::Bool);
                        self.old_expr.insert(p.name, lean_var);
                    }
                    Ty::Ref { inner, .. } => match inner.as_ref() {
                        Ty::Int(_, _) => {
                            self.binders.push((lean_var.clone(), "Int".into()));
                            if let Some(b) = self.int_bounds_prop(inner, &lean_var) {
                                self.hyps.push(b);
                            }
                            self.var_expr.insert(p.name, lean_var.clone());
                            self.var_types.insert(p.name, (**inner).clone());
                            self.old_expr.insert(p.name, lean_var);
                        }
                        Ty::Bool => {
                            self.binders.push((lean_var.clone(), "Bool".into()));
                            self.var_expr.insert(p.name, lean_var.clone());
                            self.var_types.insert(p.name, Ty::Bool);
                            self.old_expr.insert(p.name, lean_var);
                        }
                        Ty::Slice(_) => {
                            let len_var = format!("{lean_var}_len");
                            self.binders.push((len_var.clone(), "Int".into()));
                            let max_usize = int_range_strings(
                                Signedness::Unsigned,
                                IntWidth::Ptr,
                                self.ptr_width,
                            )
                            .1;
                            self.hyps
                                .push(format!("(0 <= {len_var} ∧ {len_var} <= {max_usize})"));
                            self.slice_len_var.insert(p.name, len_var);
                            self.var_expr.insert(p.name, lean_var.clone());
                            self.var_types.insert(p.name, (**inner).clone());
                            self.old_expr.insert(p.name, lean_var);
                        }
                        Ty::Array(_, n) => {
                            self.slice_len_var.insert(p.name, n.to_string());
                            self.var_expr.insert(p.name, lean_var.clone());
                            self.var_types.insert(p.name, (**inner).clone());
                            self.old_expr.insert(p.name, lean_var);
                        }
                        _ => {
                            self.binders.push((lean_var.clone(), "Int".into()));
                            self.var_expr.insert(p.name, lean_var.clone());
                            self.var_types.insert(p.name, (**inner).clone());
                            self.old_expr.insert(p.name, lean_var);
                        }
                    },
                    Ty::Array(_, n) => {
                        self.slice_len_var.insert(p.name, n.to_string());
                        self.var_expr.insert(p.name, lean_var.clone());
                        self.var_types.insert(p.name, p.ty.clone());
                        self.old_expr.insert(p.name, lean_var);
                    }
                    _ => {
                        self.binders.push((lean_var.clone(), "Int".into()));
                        self.var_expr.insert(p.name, lean_var.clone());
                        self.var_types.insert(p.name, p.ty.clone());
                        self.old_expr.insert(p.name, lean_var);
                    }
                }
            }
        }

        // Inject `requires` clauses as assumptions.
        let mut ensures_clauses = Vec::new();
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
                _ => {}
            }
        }

        // Walk body and verify every safety obligation and postcondition at return points.
        let ret_term = self.gen_block(&f.body, &ensures_clauses);

        // If function can fall through without returning via an explicit `return`, check `ensures`.
        if !block_always_returns(&f.body) {
            self.emit_postconditions(&ensures_clauses, ret_term.as_deref());
        }
    }

    fn emit_postconditions(&mut self, ensures: &[(&Expr, Span)], result_term: Option<&str>) {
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
    }

    fn gen_block(&mut self, block: &Block, ensures: &[(&Expr, Span)]) -> Option<String> {
        for stmt in &block.stmts {
            self.gen_stmt(stmt, ensures);
        }
        block
            .tail
            .as_deref()
            .and_then(|e| self.gen_expr(e, ensures))
    }

    fn gen_stmt(&mut self, stmt: &Stmt, ensures: &[(&Expr, Span)]) {
        match stmt {
            Stmt::Let {
                is_ghost,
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
                let val_term = self.gen_expr(value, ensures);
                if let Some(sym) = *name {
                    let stored_ty = match &ty {
                        Ty::Ref { inner, .. } => (**inner).clone(),
                        other => other.clone(),
                    };
                    self.var_types.insert(sym, stored_ty);

                    // Track slice/array lengths for local bindings too.
                    match &ty {
                        Ty::Array(_, n) => {
                            self.slice_len_var.insert(sym, n.to_string());
                        }
                        Ty::Ref { inner, .. } => match inner.as_ref() {
                            Ty::Array(_, n) => {
                                self.slice_len_var.insert(sym, n.to_string());
                            }
                            Ty::Slice(_) => {
                                if let Some(len_t) = self.target_len_term(value) {
                                    self.slice_len_var.insert(sym, len_t);
                                }
                            }
                            _ => {}
                        },
                        _ => {}
                    }

                    let lean_v = self.fresh_name(self.interner.resolve(sym));
                    let lean_ty = self.lean_type_for(&ty);
                    self.binders.push((lean_v.clone(), lean_ty.into()));
                    if let Some(t) = val_term {
                        self.hyps.push(format!("({lean_v} = ({t}))"));
                    }
                    if let Some(b) = self.int_bounds_prop(&ty, &lean_v) {
                        self.hyps.push(b);
                    }
                    self.var_expr.insert(sym, lean_v);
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

            Stmt::Return { value, .. } => {
                let ret_term = value.as_ref().and_then(|e| self.gen_expr(e, ensures));
                self.emit_postconditions(ensures, ret_term.as_deref());
            }

            Stmt::Expr { expr, .. } => {
                let _ = self.gen_expr(expr, ensures);
            }

            Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::Error { .. } => {}
        }
    }

    /// Check all safety VCs inside an `Exec` expression and return its symbolic Lean term.
    fn gen_expr(&mut self, expr: &Expr, ensures: &[(&Expr, Span)]) -> Option<String> {
        let ty = self
            .sema
            .expr_types
            .get(&expr.id())
            .cloned()
            .unwrap_or(Ty::Error);

        match expr {
            Expr::IntLit { base, span, .. } => Some(parse_int_lit_decimal(self.src, *span, *base)),
            Expr::BoolLit { value, .. } => Some(if *value {
                "true".into()
            } else {
                "false".into()
            }),
            Expr::Path { segments, .. } if segments.len() == 1 => {
                self.var_expr.get(&segments[0]).cloned()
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
                    UnaryOp::Deref | UnaryOp::Ref | UnaryOp::RefMut => inner,
                }
            }

            Expr::Binary {
                op, lhs, rhs, span, ..
            } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    let _ = self.gen_expr(lhs, ensures);
                    let saved_hyps_len = self.hyps.len();
                    if let Some(lp) = self.translate_prop(lhs, None) {
                        if *op == BinOp::And {
                            self.hyps.push(lp);
                        } else {
                            self.hyps.push(format!("(¬({lp}))"));
                        }
                    }
                    let _ = self.gen_expr(rhs, ensures);
                    self.hyps.truncate(saved_hyps_len);
                    return None;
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
                if ty.is_machine_int() {
                    if src_ty == Ty::Bool {
                        let fresh = self.fresh_name("bool_cast");
                        self.binders.push((fresh.clone(), "Int".into()));
                        self.hyps.push(format!("(0 <= ({fresh}) ∧ ({fresh}) <= 1)"));
                        return Some(fresh);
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
                if !matches!(target.as_ref(), Expr::Path { segments, .. } if segments.len() == 1) {
                    let _ = self.gen_expr(target, ensures);
                }
                let idx_term = self.gen_expr(index, ensures);
                let len_term = self.target_len_term(target);
                if let (Some(idx_t), Some(len_t)) = (idx_term, len_term) {
                    self.push_vc(
                        VcKind::SliceBounds,
                        "index within slice/array bounds (erased bounds check)",
                        *span,
                        format!("(0 <= ({idx_t}) ∧ ({idx_t}) < ({len_t}))"),
                    );
                } else {
                    self.push_unsupported(
                        VcKind::SliceBounds,
                        "index within slice/array bounds (erased bounds check)",
                        *span,
                        "cannot translate slice/array length or index into Lean 4 term",
                    );
                }
                self.fresh_bounded_binder("idx_val", &ty)
            }

            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let m = self.interner.resolve(*method);
                if m == "len" && args.is_empty() {
                    if !matches!(receiver.as_ref(), Expr::Path { segments, .. } if segments.len() == 1)
                    {
                        let _ = self.gen_expr(receiver, ensures);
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

            Expr::While {
                cond,
                contracts,
                body,
                ..
            } => {
                self.gen_while(cond, contracts, body, ensures);
                None
            }

            Expr::Loop {
                contracts, body, ..
            } => {
                self.gen_loop(contracts, body, ensures);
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
            } => self.gen_call(callee, args, *span, ensures),

            Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
                for e in elems {
                    let _ = self.gen_expr(e, ensures);
                }
                None
            }

            Expr::ArrayRepeat { value, count, .. } => {
                let _ = self.gen_expr(value, ensures);
                let _ = self.gen_expr(count, ensures);
                None
            }

            Expr::StructLit { fields, .. } => {
                for f in fields {
                    let _ = self.gen_expr(&f.value, ensures);
                }
                None
            }

            Expr::FieldAccess { target, .. } | Expr::TupleIndex { target, .. } => {
                let _ = self.gen_expr(target, ensures);
                None
            }

            _ => None,
        }
    }

    fn gen_assign(
        &mut self,
        op: AssignOp,
        target: &Expr,
        value: &Expr,
        span: Span,
        ensures: &[(&Expr, Span)],
    ) {
        // Check bounds if target is `buf[i] = val` or `buf[i] op= val`.
        if let Expr::Index {
            target: arr,
            index,
            span: idx_span,
            ..
        } = target
        {
            if !matches!(arr.as_ref(), Expr::Path { segments, .. } if segments.len() == 1) {
                let _ = self.gen_expr(arr, ensures);
            }
            let idx_term = self.gen_expr(index, ensures);
            let len_term = self.target_len_term(arr);
            if let (Some(idx_t), Some(len_t)) = (idx_term, len_term) {
                self.push_vc(
                    VcKind::SliceBounds,
                    "store index within slice/array bounds",
                    *idx_span,
                    format!("(0 <= ({idx_t}) ∧ ({idx_t}) < ({len_t}))"),
                );
            } else {
                self.push_unsupported(
                    VcKind::SliceBounds,
                    "store index within slice/array bounds",
                    *idx_span,
                    "cannot translate slice/array length or index into Lean 4 term",
                );
            }

            let val_term = self.gen_expr(value, ensures);
            let elem_ty = self.place_ty_expr(target);
            if op != AssignOp::Assign {
                let cur_elem = self.fresh_bounded_binder("elem", &elem_ty);
                let _ = self.check_compound_assign_op(op, &elem_ty, cur_elem, val_term, span);
            }
            return;
        }

        let val_term = self.gen_expr(value, ensures);
        let target_sym = extract_assigned_var(target);
        let target_ty = self.place_ty_expr(target);

        if let Some(sym) = target_sym {
            let new_term = match op {
                AssignOp::Assign => val_term,
                other => {
                    let cur = self.var_expr.get(&sym).cloned();
                    self.check_compound_assign_op(other, &target_ty, cur, val_term, span)
                }
            };
            let fresh = self.fresh_name(self.interner.resolve(sym));
            let lean_ty = self.lean_type_for(&target_ty);
            self.binders.push((fresh.clone(), lean_ty.into()));
            if let Some(t) = new_term {
                self.hyps.push(format!("({fresh} = ({t}))"));
            }
            if let Some(b) = self.int_bounds_prop(&target_ty, &fresh) {
                self.hyps.push(b);
            }
            self.var_expr.insert(sym, fresh);
        } else {
            // Non-local place (e.g. `s.field op= val`): still check compound safety VCs!
            let _ = self.gen_expr(target, ensures);
            if op != AssignOp::Assign {
                let cur = self.fresh_bounded_binder("place", &target_ty);
                let _ = self.check_compound_assign_op(op, &target_ty, cur, val_term, span);
            }
        }
    }

    fn check_compound_assign_op(
        &mut self,
        op: AssignOp,
        target_ty: &Ty,
        cur: Option<String>,
        val: Option<String>,
        span: Span,
    ) -> Option<String> {
        match op {
            AssignOp::AddAssign | AssignOp::SubAssign | AssignOp::MulAssign => {
                let (op_sym, op_name) = match op {
                    AssignOp::AddAssign => ("+", "addition"),
                    AssignOp::SubAssign => ("-", "subtraction"),
                    AssignOp::MulAssign => ("*", "multiplication"),
                    _ => unreachable!(),
                };
                if let (Some(c), Some(v)) = (cur, val) {
                    let res = format!("(({c}) {op_sym} ({v}))");
                    if let Some(bounds) = self.int_bounds_prop(target_ty, &res) {
                        self.push_vc(
                            VcKind::ArithOverflow,
                            format!("no overflow in compound {op_name}"),
                            span,
                            bounds,
                        );
                    }
                    Some(res)
                } else {
                    if target_ty.is_machine_int() {
                        self.push_unsupported(
                            VcKind::ArithOverflow,
                            format!("no overflow in compound {op_name}"),
                            span,
                            "cannot translate operand of compound assignment into Lean 4 term",
                        );
                    }
                    None
                }
            }
            AssignOp::DivAssign | AssignOp::RemAssign => {
                if let (Some(c), Some(v)) = (cur, val) {
                    if let Ty::Int(sign, width) = target_ty {
                        let goal = match sign {
                            Signedness::Unsigned => format!("(({v}) ≠ 0)"),
                            Signedness::Signed => {
                                let (min_s, _) =
                                    int_range_strings(Signedness::Signed, *width, self.ptr_width);
                                format!("(({v}) ≠ 0 ∧ ¬(({c}) = {min_s} ∧ ({v}) = -1))")
                            }
                        };
                        self.push_vc(
                            VcKind::DivByZero,
                            "divisor is non-zero and compound division does not overflow",
                            span,
                            goal,
                        );
                    }
                    let fn_name = if op == AssignOp::DivAssign {
                        "Int.tdiv"
                    } else {
                        "Int.tmod"
                    };
                    let tdiv_term = format!("({fn_name} ({c}) ({v}))");
                    if matches!(target_ty, Ty::Int(Signedness::Unsigned, _)) {
                        let ediv_op = if op == AssignOp::DivAssign { "/" } else { "%" };
                        if let Some(fresh) = self.fresh_bounded_binder("udiv", target_ty) {
                            self.hyps.push(format!("({fresh} = ({tdiv_term}))"));
                            self.hyps
                                .push(format!("({fresh} = (({c}) {ediv_op} ({v})))"));
                            return Some(fresh);
                        }
                    }
                    Some(tdiv_term)
                } else {
                    if target_ty.is_machine_int() {
                        self.push_unsupported(
                            VcKind::DivByZero,
                            "divisor is non-zero and compound division does not overflow",
                            span,
                            "cannot translate operand of compound division into Lean 4 term",
                        );
                    }
                    None
                }
            }
            AssignOp::ShlAssign | AssignOp::ShrAssign => {
                if let Ty::Int(_, width) = target_ty {
                    let bits = width.bytes(self.ptr_width) * 8;
                    if let Some(v) = val {
                        self.push_vc(
                            VcKind::ShiftBounds,
                            format!("compound shift amount within 0..{bits}"),
                            span,
                            format!("(0 <= ({v}) ∧ ({v}) < {bits})"),
                        );
                    } else {
                        self.push_unsupported(
                            VcKind::ShiftBounds,
                            format!("compound shift amount within 0..{bits}"),
                            span,
                            "cannot translate compound shift amount into Lean 4 term",
                        );
                    }
                }
                None
            }
            AssignOp::BitAndAssign | AssignOp::BitOrAssign | AssignOp::BitXorAssign => None,
            AssignOp::Assign => val,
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
        for (&sym, old_v) in &self.var_expr.clone() {
            let tv = then_vars.get(&sym).unwrap_or(old_v);
            let ev = else_vars.get(&sym).unwrap_or(old_v);
            if tv != old_v || ev != old_v {
                let ty = self.var_types.get(&sym).cloned().unwrap_or(Ty::Error);
                let joined = self.fresh_name(self.interner.resolve(sym));
                let lean_ty = self.lean_type_for(&ty);
                self.binders.push((joined.clone(), lean_ty.into()));
                if let Some(b) = self.int_bounds_prop(&ty, &joined) {
                    self.hyps.push(b);
                }
                if let Some(cp) = &cond_prop {
                    self.hyps.push(format!("(({cp}) → ({joined} = ({tv})))"));
                    self.hyps.push(format!("((¬({cp})) → ({joined} = ({ev})))"));
                }
                self.var_expr.insert(sym, joined);
            }
        }

        if else_branch.is_some()
            && matches!(if_ty, Ty::Int(_, _) | Ty::MathInt | Ty::MathNat | Ty::Bool)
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

    fn gen_call(
        &mut self,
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

        // 1. Evaluate arguments in order and capture pre-call terms & slice lengths.
        let mut pre_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut post_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut call_slice_len: HashMap<Symbol, String> = HashMap::new();
        let mut mut_arg_info: Vec<(usize, Option<Symbol>, Ty)> = Vec::new();

        for (i, arg_expr) in args.iter().enumerate() {
            let param_sig = callee_sig.params.get(i);
            let is_ghost = param_sig.is_some_and(|p| p.is_ghost);

            let arg_term = if is_ghost {
                self.translate_term(arg_expr, None, false)
            } else {
                self.gen_expr(arg_expr, ensures)
            };

            if let Some(p) = param_sig {
                if let Some(t) = arg_term {
                    pre_var_expr.insert(p.name, t.clone());
                    post_var_expr.insert(p.name, t);
                }
                if let Some(len_t) = self.target_len_term(arg_expr) {
                    call_slice_len.insert(p.name, len_t);
                }
                if let Ty::Ref {
                    is_mut: true,
                    inner,
                } = &p.ty
                {
                    let caller_var = extract_mut_arg_var(arg_expr);
                    mut_arg_info.push((i, caller_var, (**inner).clone()));
                }
            }
        }

        // 2. Check every `requires` clause of the callee at this call site.
        {
            let pre_env = TranslateEnv {
                var_expr: &pre_var_expr,
                old_expr: &pre_var_expr,
                slice_len_var: &call_slice_len,
                result_term: None,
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
        }

        // 3. Havoc every `&mut` argument to a fresh post-call Lean binder (with `inBounds`).
        for (param_idx, caller_var, inner_ty) in mut_arg_info {
            let param_name = callee_sig.params[param_idx].name;
            if matches!(
                inner_ty,
                Ty::Int(_, _) | Ty::MathInt | Ty::MathNat | Ty::Bool
            ) {
                let prefix = caller_var
                    .map(|s| self.interner.resolve(s))
                    .unwrap_or_else(|| self.interner.resolve(param_name));
                if let Some(post_binder) = self.fresh_bounded_binder(prefix, &inner_ty) {
                    if let Some(sym) = caller_var {
                        self.var_expr.insert(sym, post_binder.clone());
                    }
                    post_var_expr.insert(param_name, post_binder);
                }
            }
        }

        // 4. Bind the call return value to a fresh Lean binder (with return type `inBounds`).
        let ret_term = self.fresh_bounded_binder(&format!("{callee_name}_ret"), &callee_sig.ret);

        // 5. Inject callee `ensures` clauses as post-call hypotheses (`old(*param)` -> pre, `*param` -> post, `result` -> ret).
        let mut ensures_hyps = Vec::new();
        {
            let post_env = TranslateEnv {
                var_expr: &post_var_expr,
                old_expr: &pre_var_expr,
                slice_len_var: &call_slice_len,
                result_term: ret_term.as_deref(),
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

    fn gen_proof_block(&mut self, block: &Block) {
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
                Stmt::Expr {
                    expr:
                        Expr::Call {
                            callee, args, span, ..
                        },
                    ..
                } => {
                    self.gen_proof_lemma_call(callee, args, *span);
                }
                _ => {}
            }
        }
    }

    fn gen_proof_lemma_call(&mut self, callee: &Expr, args: &[Expr], call_span: Span) {
        let (lemma_name, params, contracts): (String, &[parser::Param], &[ContractClause]) =
            match self.sema.expr_defs.get(&callee.id()) {
                Some(&DefId::Theorem(tid)) => {
                    let decl = self.theorem_decls[tid.0 as usize];
                    (
                        self.interner.resolve(decl.name).to_string(),
                        &decl.params,
                        &decl.contracts,
                    )
                }
                Some(&DefId::Axiom(aid)) => {
                    let decl = self.axiom_decls[aid.0 as usize];
                    (
                        self.interner.resolve(decl.name).to_string(),
                        &decl.params,
                        &decl.contracts,
                    )
                }
                _ => return,
            };

        let mut arg_var_expr = HashMap::new();
        let mut arg_slice_len = HashMap::new();
        for (p, a) in params.iter().zip(args.iter()) {
            if let Some(t) = self.translate_term(a, None, false) {
                arg_var_expr.insert(p.name, t);
            }
            if let Some(len_t) = self.target_len_term(a) {
                arg_slice_len.insert(p.name, len_t);
            }
        }

        let mut ensures_hyps = Vec::new();
        {
            let env = TranslateEnv {
                var_expr: &arg_var_expr,
                old_expr: &arg_var_expr,
                slice_len_var: &arg_slice_len,
                result_term: None,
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

        // 1. VC-Init: pre-loop state satisfies every invariant.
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

        // Collect variables mutated inside the loop guard or body (automatic framing for unmodified vars).
        let mut modified = Vec::new();
        collect_modified_in_expr(cond, self.sema, &mut modified);
        collect_modified_vars(body, self.sema, &mut modified);

        let saved_binders = self.binders.clone();
        let saved_hyps = self.hyps.clone();
        let saved_vars = self.var_expr.clone();

        // 2 & 3. Inductive step: havoc modified vars (with type bounds), assume invariants.
        for &sym in &modified {
            self.havoc_var(sym);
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

        // Verify all safety obligations inside loop body.
        let _ = self.gen_block(body, ensures);

        if !block_always_returns(body) {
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

        // 4. Post-loop state: restore frame, havoc modified vars (with bounds), assume `invariant`
        //    (and `¬cond` only when the loop cannot exit early via `break`).
        self.binders = saved_binders;
        self.hyps = saved_hyps;
        self.var_expr = saved_vars;
        for &sym in &modified {
            self.havoc_var(sym);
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

    fn gen_loop(&mut self, contracts: &[ContractClause], body: &Block, ensures: &[(&Expr, Span)]) {
        let mut invariants = Vec::new();
        let mut decreases = Vec::new();
        for c in contracts {
            match c {
                ContractClause::Invariant { expr, span } => invariants.push((expr, *span)),
                ContractClause::Decreases { expr, span } => decreases.push((expr, *span)),
                _ => {}
            }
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

        let mut modified = Vec::new();
        collect_modified_vars(body, self.sema, &mut modified);

        let saved_binders = self.binders.clone();
        let saved_hyps = self.hyps.clone();
        let saved_vars = self.var_expr.clone();

        for &sym in &modified {
            self.havoc_var(sym);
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

        let _ = self.gen_block(body, ensures);

        if !block_always_returns(body) {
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
        for &(inv_expr, _) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.hyps.push(prop);
            }
        }
    }

    fn target_len_term(&self, target: &Expr) -> Option<String> {
        let env = self.current_env(None);
        self.target_len_term_in(target, &env)
    }

    fn target_len_term_in(&self, target: &Expr, env: &TranslateEnv<'_>) -> Option<String> {
        match target {
            Expr::Path { segments, .. } if segments.len() == 1 => {
                if let Some(len) = env.slice_len_var.get(&segments[0]) {
                    return Some(len.clone());
                }
                match self.sema.expr_types.get(&target.id()) {
                    Some(Ty::Array(_, n)) => Some(n.to_string()),
                    Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                        Ty::Array(_, n) => Some(n.to_string()),
                        _ => None,
                    },
                    _ => None,
                }
            }
            Expr::View { expr, .. }
            | Expr::Unary {
                op: UnaryOp::Ref | UnaryOp::RefMut | UnaryOp::Deref,
                operand: expr,
                ..
            } => self.target_len_term_in(expr, env),
            _ => match self.sema.expr_types.get(&target.id()) {
                Some(Ty::Array(_, n)) => Some(n.to_string()),
                Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                    Ty::Array(_, n) => Some(n.to_string()),
                    _ => None,
                },
                _ => None,
            },
        }
    }

    // ========================================================================
    // Spec Expression -> Lean 4 Prop / Int Term Translator
    // ========================================================================

    fn translate_prop(&self, expr: &Expr, result_term: Option<&str>) -> Option<String> {
        let env = self.current_env(result_term);
        self.translate_prop_in(expr, &env)
    }

    fn translate_prop_in(&self, expr: &Expr, env: &TranslateEnv<'_>) -> Option<String> {
        match expr {
            Expr::BoolLit { value, .. } => Some(if *value {
                "True".into()
            } else {
                "False".into()
            }),
            Expr::View { expr: inner, .. } => self.translate_prop_in(inner, env),
            Expr::Path { segments, .. } if segments.len() == 1 => {
                if self.sema.expr_types.get(&expr.id()) == Some(&Ty::Bool) {
                    let v = env.var_expr.get(&segments[0])?;
                    Some(format!("(({v}) = true)"))
                } else {
                    None
                }
            }
            Expr::Result { .. } => {
                if self.sema.expr_types.get(&expr.id()) == Some(&Ty::Bool) {
                    let rt = env.result_term?;
                    Some(format!("(({rt}) = true)"))
                } else {
                    None
                }
            }
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
                ..
            } => self
                .translate_prop_in(operand, env)
                .map(|p| format!("(¬({p}))")),
            Expr::Unary {
                op: UnaryOp::Deref,
                operand,
                ..
            } => self.translate_prop_in(operand, env),
            Expr::Binary { op, lhs, rhs, .. } => match op {
                BinOp::And => Some(format!(
                    "(({}) ∧ ({}))",
                    self.translate_prop_in(lhs, env)?,
                    self.translate_prop_in(rhs, env)?
                )),
                BinOp::Or => Some(format!(
                    "(({}) ∨ ({}))",
                    self.translate_prop_in(lhs, env)?,
                    self.translate_prop_in(rhs, env)?
                )),
                BinOp::Implies => Some(format!(
                    "(({}) → ({}))",
                    self.translate_prop_in(lhs, env)?,
                    self.translate_prop_in(rhs, env)?
                )),
                BinOp::Iff => Some(format!(
                    "(({}) ↔ ({}))",
                    self.translate_prop_in(lhs, env)?,
                    self.translate_prop_in(rhs, env)?
                )),
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let l = self.translate_term_in(lhs, env, false)?;
                    let r = self.translate_term_in(rhs, env, false)?;
                    let sym = match op {
                        BinOp::Eq => "=",
                        BinOp::Ne => "≠",
                        BinOp::Lt => "<",
                        BinOp::Le => "<=",
                        BinOp::Gt => ">",
                        BinOp::Ge => ">=",
                        _ => unreachable!(),
                    };
                    Some(format!("(({l}) {sym} ({r}))"))
                }
                _ => None,
            },
            Expr::Quantifier {
                kind,
                binders,
                body,
                ..
            } => {
                let mut ext_vars = env.var_expr.clone();
                let mut lean_binders: Vec<(String, &'static str, Option<String>)> =
                    Vec::with_capacity(binders.len());

                for b in binders {
                    let qname = format!("q_{}_{}", self.interner.resolve(b.name), b.span.start);
                    let TypeExpr::Primitive { prim, .. } = &b.ty else {
                        return None;
                    };
                    let (lean_ty, guard) = match prim {
                        PrimType::Int => ("Int", None),
                        PrimType::Nat => ("Int", Some(format!("(0 <= ({qname}))"))),
                        PrimType::Bool => ("Bool", None),
                        other => {
                            let ty = Ty::from_prim(*other);
                            if ty.is_machine_int() {
                                ("Int", self.int_bounds_prop(&ty, &qname))
                            } else {
                                return None;
                            }
                        }
                    };
                    ext_vars.insert(b.name, qname.clone());
                    lean_binders.push((qname, lean_ty, guard));
                }

                let ext_env = TranslateEnv {
                    var_expr: &ext_vars,
                    old_expr: env.old_expr,
                    slice_len_var: env.slice_len_var,
                    result_term: env.result_term,
                };
                let mut acc = self.translate_prop_in(body, &ext_env)?;

                for (qname, lean_ty, guard) in lean_binders.into_iter().rev() {
                    match kind {
                        QuantifierKind::Forall => {
                            if let Some(g) = guard {
                                acc = format!("(({g}) → ({acc}))");
                            }
                            acc = format!("(∀ ({qname} : {lean_ty}), {acc})");
                        }
                        QuantifierKind::Exists => {
                            if let Some(g) = guard {
                                acc = format!("(({g}) ∧ ({acc}))");
                            }
                            acc = format!("(∃ ({qname} : {lean_ty}), {acc})");
                        }
                    }
                }
                Some(acc)
            }
            _ => None,
        }
    }

    fn translate_term(
        &self,
        expr: &Expr,
        result_term: Option<&str>,
        use_old: bool,
    ) -> Option<String> {
        let env = self.current_env(result_term);
        self.translate_term_in(expr, &env, use_old)
    }

    fn translate_term_in(
        &self,
        expr: &Expr,
        env: &TranslateEnv<'_>,
        use_old: bool,
    ) -> Option<String> {
        match expr {
            Expr::IntLit { base, span, .. } => Some(parse_int_lit_decimal(self.src, *span, *base)),
            Expr::BoolLit { value, .. } => Some(if *value {
                "true".into()
            } else {
                "false".into()
            }),
            Expr::Result { .. } => env.result_term.map(|s| s.to_string()),
            Expr::Old { expr: inner, .. } => self.translate_term_in(inner, env, true),
            Expr::View { expr: inner, .. } => self.translate_term_in(inner, env, use_old),
            Expr::Cast { expr: inner, .. } => {
                let inner_ty = self.sema.expr_types.get(&inner.id());
                if inner_ty.is_some_and(|t| t.is_any_int()) {
                    self.translate_term_in(inner, env, use_old)
                } else {
                    None
                }
            }
            Expr::Unary {
                op: UnaryOp::Deref | UnaryOp::Ref | UnaryOp::RefMut,
                operand,
                ..
            } => self.translate_term_in(operand, env, use_old),
            Expr::Unary {
                op: UnaryOp::Neg,
                operand,
                ..
            } => self
                .translate_term_in(operand, env, use_old)
                .map(|t| format!("(-({t}))")),
            Expr::Path { segments, .. } if segments.len() == 1 => {
                let map = if use_old { env.old_expr } else { env.var_expr };
                map.get(&segments[0]).cloned()
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let m = self.interner.resolve(*method);
                if m == "len" && args.is_empty() {
                    self.target_len_term_in(receiver, env)
                } else if m == "as_nat" && args.is_empty() {
                    self.translate_term_in(receiver, env, use_old)
                } else {
                    None
                }
            }
            Expr::Binary { op, lhs, rhs, .. } => {
                let l = self.translate_term_in(lhs, env, use_old)?;
                let r = self.translate_term_in(rhs, env, use_old)?;
                match op {
                    BinOp::Add => Some(format!("(({l}) + ({r}))")),
                    BinOp::Sub => Some(format!("(({l}) - ({r}))")),
                    BinOp::Mul => Some(format!("(({l}) * ({r}))")),
                    BinOp::Div => Some(format!("(Int.tdiv ({l}) ({r}))")),
                    BinOp::Rem => Some(format!("(Int.tmod ({l}) ({r}))")),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

fn extract_assigned_var(target: &Expr) -> Option<Symbol> {
    match target {
        Expr::Path { segments, .. } if segments.len() == 1 => Some(segments[0]),
        Expr::Unary {
            op: UnaryOp::Deref,
            operand,
            ..
        } => extract_assigned_var(operand),
        _ => None,
    }
}

fn extract_mut_arg_var(expr: &Expr) -> Option<Symbol> {
    match expr {
        Expr::Path { segments, .. } if segments.len() == 1 => Some(segments[0]),
        Expr::Unary {
            op: UnaryOp::RefMut | UnaryOp::Deref,
            operand,
            ..
        } => extract_mut_arg_var(operand),
        _ => None,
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

fn expr_always_returns(expr: &Expr) -> bool {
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
        _ => false,
    }
}

fn collect_modified_vars(block: &Block, sema: &SemaResult, out: &mut Vec<Symbol>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Expr { expr, .. } => collect_modified_in_expr(expr, sema, out),
            Stmt::Let { value, .. } => collect_modified_in_expr(value, sema, out),
            Stmt::Return { value: Some(v), .. } => collect_modified_in_expr(v, sema, out),
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_modified_in_expr(tail, sema, out);
    }
}

fn collect_modified_in_expr(expr: &Expr, sema: &SemaResult, out: &mut Vec<Symbol>) {
    match expr {
        Expr::Assign { target, value, .. } => {
            if let Some(sym) = extract_assigned_var(target)
                && !out.contains(&sym)
            {
                out.push(sym);
            }
            collect_modified_in_expr(target, sema, out);
            collect_modified_in_expr(value, sema, out);
        }
        Expr::Call { args, .. } => {
            for arg in args {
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
                    && let Some(sym) = extract_mut_arg_var(arg)
                    && !out.contains(&sym)
                {
                    out.push(sym);
                }
                collect_modified_in_expr(arg, sema, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_modified_in_expr(receiver, sema, out);
            for arg in args {
                collect_modified_in_expr(arg, sema, out);
            }
        }
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_modified_in_expr(cond, sema, out);
            collect_modified_vars(then_block, sema, out);
            match else_branch {
                Some(ElseBranch::Block(b)) => collect_modified_vars(b, sema, out),
                Some(ElseBranch::If(e)) => collect_modified_in_expr(e, sema, out),
                None => {}
            }
        }
        Expr::While { cond, body, .. } => {
            collect_modified_in_expr(cond, sema, out);
            collect_modified_vars(body, sema, out);
        }
        Expr::Loop { body, .. }
        | Expr::Block { block: body, .. }
        | Expr::UnsafeBlock { block: body, .. } => collect_modified_vars(body, sema, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_modified_in_expr(lhs, sema, out);
            collect_modified_in_expr(rhs, sema, out);
        }
        Expr::Unary { operand, .. } => collect_modified_in_expr(operand, sema, out),
        Expr::Cast { expr: inner, .. } => collect_modified_in_expr(inner, sema, out),
        Expr::Index { target, index, .. } => {
            collect_modified_in_expr(target, sema, out);
            collect_modified_in_expr(index, sema, out);
        }
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            for e in elems {
                collect_modified_in_expr(e, sema, out);
            }
        }
        Expr::ArrayRepeat { value, count, .. } => {
            collect_modified_in_expr(value, sema, out);
            collect_modified_in_expr(count, sema, out);
        }
        Expr::StructLit { fields, .. } => {
            for f in fields {
                collect_modified_in_expr(&f.value, sema, out);
            }
        }
        Expr::FieldAccess { target, .. } | Expr::TupleIndex { target, .. } => {
            collect_modified_in_expr(target, sema, out);
        }
        _ => {}
    }
}

fn sanitize_lean_ident(name: &str) -> String {
    format!("v_{name}")
}

fn parse_int_lit_decimal(src: &str, span: Span, base: IntBase) -> String {
    let raw = &src[span.range()];
    let mut stripped = raw;
    for suf in [
        "usize", "isize", "u64", "u32", "u16", "u8", "i64", "i32", "i16", "i8", "int", "nat",
    ] {
        if let Some(p) = raw.strip_suffix(suf) {
            stripped = p.trim_end_matches('_');
            break;
        }
    }
    let digits: String = stripped
        .trim_start_matches("0x")
        .trim_start_matches("0o")
        .trim_start_matches("0b")
        .chars()
        .filter(|&c| c != '_')
        .collect();
    u128::from_str_radix(&digits, base as u32)
        .map(|v| v.to_string())
        .unwrap_or_else(|_| "0".into())
}

fn int_range_strings(
    sign: Signedness,
    width: IntWidth,
    ptr_width: PtrWidth,
) -> (&'static str, &'static str) {
    let bits = width.bytes(ptr_width) * 8;
    match (sign, bits) {
        (Signedness::Unsigned, 8) => ("0", "255"),
        (Signedness::Unsigned, 16) => ("0", "65535"),
        (Signedness::Unsigned, 32) => ("0", "4294967295"),
        (Signedness::Unsigned, 64) => ("0", "18446744073709551615"),
        (Signedness::Signed, 8) => ("-128", "127"),
        (Signedness::Signed, 16) => ("-32768", "32767"),
        (Signedness::Signed, 32) => ("-2147483648", "2147483647"),
        (Signedness::Signed, 64) => ("-9223372036854775808", "9223372036854775807"),
        _ => ("0", "18446744073709551615"),
    }
}
