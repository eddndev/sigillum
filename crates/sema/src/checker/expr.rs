use diagnostics::{Diagnostic, Span};
use lexer::{IntSuffix, Symbol};
use parser::{BinOp, Block, ContractClause, ElseBranch, Expr, ExprId, GenericArg};

use crate::symbols::{DefId, ResolvedPath, eval_const_usize, resolve_type_expr};
use crate::ty::{ConstVal, EnumId, IntWidth, Mode, Signedness, Ty};

use super::Checker;
use super::generics::{identity_const_params, identity_params, unify_param_pattern};
use super::loans::{ActiveLoan, PermState};

impl<'a> Checker<'a> {
    // ========================================================================
    // Expressions (Modal + Type + Affine Borrow Checking)
    // ========================================================================

    pub(super) fn check_expr(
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
            Expr::ByteStringLit { span, .. } => {
                let len =
                    lexer::decode_byte_string_lit(self.sources.slice_span(*span)).len() as u64;
                Ty::Ref {
                    is_mut: false,
                    inner: Box::new(Ty::Array(
                        Box::new(Ty::Int(Signedness::Unsigned, IntWidth::B8)),
                        ConstVal::Value(len),
                    )),
                }
            }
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
                let dst_ty = resolve_type_expr(
                    ty,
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
                let src_ty = if matches!(dst_ty, Ty::RawPtr { .. }) {
                    if let Some(local_id) = self.direct_local(inner)
                        && matches!(self.locals[local_id.0 as usize].ty, Ty::Ref { .. })
                    {
                        self.read_ref_without_moving(local_id, inner.id(), inner.span(), mode)
                    } else if matches!(inner.as_ref(), Expr::IntLit { .. }) {
                        self.check_expr(inner, mode, Some(&Ty::usize()), None)
                    } else {
                        self.check_expr(inner, mode, None, None)
                    }
                } else {
                    self.check_expr(inner, mode, None, None)
                };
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
                let involves_raw_ptr =
                    matches!(src_ty, Ty::RawPtr { .. }) || matches!(dst_ty, Ty::RawPtr { .. });
                if mode != Mode::Exec && involves_raw_ptr {
                    self.diags.push(
                        Diagnostic::error(
                            "raw pointer casts are only allowed in `Exec` mode",
                            *span,
                        )
                        .with_code("E0303"),
                    );
                    return Ty::Error;
                }
                if src_ty != Ty::Error && dst_ty != Ty::Error {
                    let is_ptr_sized_int = |t: &Ty| matches!(t, Ty::Int(_, IntWidth::Ptr));
                    let is_sized_pointee = |t: &Ty| !matches!(t, Ty::Slice(_) | Ty::Str);
                    let valid = (src_ty.is_any_int() && dst_ty.is_any_int())
                        || (src_ty == Ty::Bool && dst_ty.is_any_int())
                        || match (&src_ty, &dst_ty) {
                            (
                                Ty::Ref { inner: s_in, .. },
                                Ty::RawPtr {
                                    is_mut: false,
                                    inner: d_in,
                                },
                            ) => is_sized_pointee(s_in) && s_in == d_in,
                            (
                                Ty::Ref {
                                    is_mut: true,
                                    inner: s_in,
                                },
                                Ty::RawPtr {
                                    is_mut: true,
                                    inner: d_in,
                                },
                            ) => is_sized_pointee(s_in) && s_in == d_in,
                            (s, Ty::RawPtr { .. }) if is_ptr_sized_int(s) => true,
                            (Ty::RawPtr { .. }, d) if is_ptr_sized_int(d) => true,
                            (Ty::RawPtr { .. }, Ty::RawPtr { .. }) => true,
                            _ => false,
                        };
                    if !valid {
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
                        &self.active_const_params,
                        self.active_self_ty.as_ref(),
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
                id,
                receiver,
                method,
                generics,
                args,
                span,
            } => self.check_method_call(
                *id, receiver, *method, generics, args, *span, mode, expected,
            ),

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
                        Some(e) => Ty::Array(Box::new(e.clone()), ConstVal::Value(0)),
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
                Ty::Array(Box::new(first_ty), ConstVal::Value(elems.len() as u64))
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
                let len = eval_const_usize(
                    count,
                    &self.symbols,
                    self.current_module,
                    &self.active_const_params,
                    self.sources,
                    self.interner,
                    self.diags,
                    *span,
                );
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

    pub(super) fn check_int_lit(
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

    pub(super) fn resolve_self_path(
        &mut self,
        segments: &[Symbol],
        span: Span,
    ) -> Option<ResolvedPath> {
        let Some(self_ty) = self.active_self_ty.clone() else {
            self.diags.push(
                Diagnostic::error(
                    "`Self` is only valid inside an `impl` block or `struct` invariant",
                    span,
                )
                .with_code("E0206"),
            );
            return None;
        };
        if segments.len() != 2 {
            let path_str = segments
                .iter()
                .map(|s| self.interner.resolve(*s))
                .collect::<Vec<_>>()
                .join("::");
            self.diags.push(
                Diagnostic::error(format!("unresolved path `{path_str}`"), span).with_code("E0206"),
            );
            return None;
        }
        let next_sym = segments[1];
        match &self_ty {
            Ty::Error => return None,
            Ty::Struct(sid, _, _) => {
                let sdef = &self.symbols.structs[sid.0 as usize];
                if let Some(m) = sdef.inherent_methods.iter().find(|m| m.name == next_sym) {
                    if !self
                        .symbols
                        .is_visible(m.vis, m.impl_module, self.current_module)
                    {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "associated function `Self::{}` is private",
                                    self.interner.resolve(next_sym)
                                ),
                                span,
                            )
                            .with_code("E0210")
                            .with_label(m.span, "defined as private here"),
                        );
                        return None;
                    }
                    return Some(ResolvedPath::InherentFn {
                        fn_id: m.fn_id,
                        def_span: m.span,
                        preset_target_ty: Some(self_ty),
                    });
                }
            }
            Ty::Enum(eid, targs, cargs) => {
                let edef = &self.symbols.enums[eid.0 as usize];
                if let Some(v_idx) = edef.variants.iter().position(|v| v.name == next_sym) {
                    return Some(ResolvedPath::Variant {
                        enum_id: *eid,
                        variant_idx: v_idx as u32,
                        preset_args: Some((targs.clone(), cargs.clone())),
                    });
                }
                if let Some(m) = edef.inherent_methods.iter().find(|m| m.name == next_sym) {
                    if !self
                        .symbols
                        .is_visible(m.vis, m.impl_module, self.current_module)
                    {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "associated function `Self::{}` is private",
                                    self.interner.resolve(next_sym)
                                ),
                                span,
                            )
                            .with_code("E0210")
                            .with_label(m.span, "defined as private here"),
                        );
                        return None;
                    }
                    return Some(ResolvedPath::InherentFn {
                        fn_id: m.fn_id,
                        def_span: m.span,
                        preset_target_ty: Some(self_ty),
                    });
                }
            }
            _ => {}
        }

        // Fall back to the enclosing trait (inside `trait` contracts/laws or `impl Trait for Self`).
        if let Some(tid) = self.active_impl_trait {
            let tdef = &self.symbols.traits[tid.0 as usize];
            if let Some((midx, m)) = tdef
                .methods
                .iter()
                .enumerate()
                .find(|(_, m)| m.name == next_sym)
            {
                return Some(ResolvedPath::TraitMethod {
                    trait_id: tid,
                    method_idx: midx as u32,
                    def_span: m.span,
                });
            }
        }

        // Also check in-scope traits implemented for `Self` inside inherent `impl` blocks.
        match self.lookup_trait_item_for_type(&self_ty, next_sym, false) {
            super::calls::TraitMethodLookup::Found(tid, midx) => {
                let def_span = self.symbols.traits[tid.0 as usize].methods[midx as usize].span;
                return Some(ResolvedPath::TraitMethod {
                    trait_id: tid,
                    method_idx: midx,
                    def_span,
                });
            }
            super::calls::TraitMethodLookup::Ambiguous(tids) => {
                let names: Vec<String> = tids
                    .iter()
                    .map(|&tid| self.symbols.trait_display_name(tid, self.interner))
                    .collect();
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "ambiguous associated item `Self::{}`: candidates from traits {}",
                            self.interner.resolve(next_sym),
                            names.join(", ")
                        ),
                        span,
                    )
                    .with_code("E0223"),
                );
                return None;
            }
            super::calls::TraitMethodLookup::None => {}
        }

        match &self_ty {
            Ty::Struct(sid, _, _) => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "struct `{}` has no associated function `{}`",
                            self.symbols.struct_display_name(*sid, self.interner),
                            self.interner.resolve(next_sym)
                        ),
                        span,
                    )
                    .with_code("E0206"),
                );
            }
            Ty::Enum(eid, _, _) => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "enum `{}` has no variant or associated function `{}`",
                            self.symbols.enum_display_name(*eid, self.interner),
                            self.interner.resolve(next_sym)
                        ),
                        span,
                    )
                    .with_code("E0206"),
                );
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "`Self` (`{}`) has no associated item `{}`",
                            self.ty_name(&self_ty),
                            self.interner.resolve(next_sym)
                        ),
                        span,
                    )
                    .with_code("E0206"),
                );
            }
        }
        None
    }

    pub(super) fn resolve_variant_path(
        &mut self,
        segments: &[Symbol],
        span: Span,
    ) -> Option<(EnumId, u32, Option<crate::symbols::PresetGenericArgs>)> {
        let resolved = if segments.len() >= 2 && self.is_self_type_sym(segments[0]) {
            self.resolve_self_path(segments, span)?
        } else {
            self.symbols.resolve_path_in_mod(
                segments,
                self.current_module,
                span,
                self.interner,
                self.diags,
            )?
        };
        match resolved {
            ResolvedPath::Variant {
                enum_id,
                variant_idx,
                preset_args,
            } => Some((enum_id, variant_idx, preset_args)),
            ResolvedPath::Item { .. }
            | ResolvedPath::InherentFn { .. }
            | ResolvedPath::TraitMethod { .. } => {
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
            if let Some((idx, _)) = self
                .active_const_params
                .iter()
                .enumerate()
                .find(|(_, cp)| cp.name == sym)
            {
                if !generics.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "const parameter `{}` does not accept generic arguments",
                                self.interner.resolve(sym)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                }
                self.expr_defs
                    .insert(expr_id, DefId::ConstParam(idx as u32));
                return Ty::usize();
            }
            if self.is_self_type_sym(sym) {
                if self.active_self_ty.is_some() {
                    self.diags.push(
                        Diagnostic::error("`Self` is a type, not a value", span).with_code("E0206"),
                    );
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            "`Self` is only valid inside an `impl` block or `struct` invariant",
                            span,
                        )
                        .with_code("E0206"),
                    );
                }
                return Ty::Error;
            }
        }

        let Some(resolved) = (if segments.len() >= 2 && self.is_self_type_sym(segments[0]) {
            self.resolve_self_path(segments, span)
        } else {
            self.symbols.resolve_path_in_mod(
                segments,
                self.current_module,
                span,
                self.interner,
                self.diags,
            )
        }) else {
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
                let const_params = edef.const_params.clone();
                let param_order = edef.param_order.clone();
                let enum_name = self.symbols.enum_display_name(eid, self.interner);
                let (mut type_slots, mut const_slots) = self.seed_explicit_generic_args(
                    &type_params,
                    &const_params,
                    &param_order,
                    generics,
                    preset_args,
                    &enum_name,
                    span,
                );
                // Step B: expected target type seeding.
                if let Some(exp) = expected {
                    let pattern = Ty::Enum(
                        eid,
                        identity_params(&type_params),
                        identity_const_params(&const_params),
                    );
                    unify_param_pattern(&pattern, exp, &mut type_slots, &mut const_slots, mode);
                }
                let (final_targs, final_cargs) = self.finalize_generic_args(
                    &type_params,
                    &const_params,
                    type_slots,
                    const_slots,
                    mode,
                    mode == Mode::Exec,
                    &enum_name,
                    span,
                );
                if !final_targs.is_empty() {
                    self.expr_type_args.insert(expr_id, final_targs.clone());
                }
                if !final_cargs.is_empty() {
                    self.expr_const_args.insert(expr_id, final_cargs.clone());
                }
                Ty::Enum(eid, final_targs, final_cargs)
            }
            ResolvedPath::InherentFn { fn_id, .. } => {
                self.expr_defs.insert(expr_id, DefId::Fn(fn_id));
                Ty::Unit
            }
            ResolvedPath::TraitMethod {
                trait_id,
                method_idx,
                ..
            } => {
                self.expr_defs
                    .insert(expr_id, DefId::TraitMethod(trait_id, method_idx));
                Ty::Unit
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
                    DefId::Fn(_) | DefId::ExternFn(_) | DefId::Theorem(_) | DefId::Axiom(_) => {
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
                        Ty::Enum(eid, _, _) => self.symbols.enums[eid.0 as usize].is_unit_only(),
                        _ => false,
                    };
                    if !allowed {
                        let msg = if let Ty::Enum(eid, _, _) = unified {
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

    pub(super) fn lookup_struct_field(&mut self, target_ty: &Ty, field: Symbol, span: Span) -> Ty {
        let (is_view, inner) = match target_ty {
            Ty::Ref { inner, .. } => (false, inner.as_ref()),
            Ty::StructView(_, _, _) => (true, target_ty),
            other => (false, other),
        };
        let (sid, args, cargs) = match inner {
            Ty::Struct(id, args, cargs) | Ty::StructView(id, args, cargs) => {
                (*id, args.as_slice(), cargs.as_slice())
            }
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
                let fty = f.ty.subst(args, cargs);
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

    pub(super) fn lookup_tuple_elem(&mut self, target_ty: &Ty, index: u32, span: Span) -> Ty {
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
}
