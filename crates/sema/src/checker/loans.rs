use std::collections::HashMap;

use diagnostics::{Diagnostic, Span};
use lexer::Symbol;
use parser::{AssignOp, Expr, ExprId, UnaryOp};

use crate::symbols::{DefId, LocalInfo};
use crate::ty::{LocalId, Mode, Signedness, Ty};

use super::Checker;

/// Affine ownership and active borrow state for a local variable (`Δ`),
/// mirroring `Sigillum.PermState` in `lean/Sigillum/Syntax.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PermState {
    Owned,
    Moved { moved_at: Span },
    SharedLoan { count: u32, loaned_at: Span },
    MutLoan { loaned_at: Span },
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ActiveLoan {
    pub(super) target: LocalId,
    pub(super) is_mut: bool,
}

#[derive(Default)]
pub(super) struct ScopeFrame {
    bindings: HashMap<Symbol, LocalId>,
    pub(super) loans: Vec<ActiveLoan>,
}

impl<'a> Checker<'a> {
    // ========================================================================
    // Scope & Loan Management (`EndBorrow` on scope exit)
    // ========================================================================

    pub(super) fn push_scope(&mut self) {
        self.scopes.push(ScopeFrame::default());
    }

    pub(super) fn pop_scope(&mut self) {
        if let Some(frame) = self.scopes.pop() {
            self.release_loans(&frame.loans);
        }
    }

    pub(super) fn release_loans(&mut self, loans: &[ActiveLoan]) {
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

    pub(super) fn bind_local(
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

    pub(super) fn lookup_local(&self, sym: Symbol) -> Option<LocalId> {
        for scope in self.scopes.iter().rev() {
            if let Some(&id) = scope.bindings.get(&sym) {
                return Some(id);
            }
        }
        None
    }

    pub(super) fn merge_branch_perms(&mut self, a: &[PermState], b: &[PermState]) {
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

    pub(super) fn check_unary(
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
                        if mode != Mode::Exec {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot dereference raw pointer in `Spec` or `Proof` mode",
                                    span,
                                )
                                .with_code("E0303"),
                            );
                            return Ty::Error;
                        }
                        if !self.in_unsafe {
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

    pub(super) fn read_ref_without_moving(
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

    pub(super) fn check_assign(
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

    pub(super) fn place_root_local(&self, expr: &Expr) -> Option<LocalId> {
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

    pub(super) fn place_is_mutable(&self, expr: &Expr, root_id: LocalId) -> bool {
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

    pub(super) fn direct_local(&self, expr: &Expr) -> Option<LocalId> {
        if let Expr::Path { segments, .. } = expr
            && segments.len() == 1
        {
            return self.lookup_local(segments[0]);
        }
        None
    }
}
