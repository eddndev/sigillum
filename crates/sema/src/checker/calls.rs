use diagnostics::{Diagnostic, Span};
use lexer::Symbol;
use parser::{Expr, ExprId, FnKind, GenericArg, StructLitField};

use crate::symbols::{DefId, ResolvedPath, TypeParamDef};
use crate::ty::{Mode, Signedness, Ty};

use super::Checker;
use super::generics::{identity_params, partial_subst, unify_param_pattern};
use super::loans::ActiveLoan;

impl<'a> Checker<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_struct_lit(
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
    pub(super) fn check_call(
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

    pub(super) fn check_method_call(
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
}
