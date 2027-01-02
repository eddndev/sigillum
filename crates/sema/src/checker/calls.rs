use diagnostics::{Diagnostic, Span};
use lexer::Symbol;
use parser::{Expr, ExprId, FnKind, GenericArg, SelfReceiver, StructLitField, UnaryOp};

use crate::symbols::{
    AdtOwner, ConstParamDef, DefId, GenericParamKind, InherentMethod, ResolvedPath, TraitMethodSig,
    TypeParamDef, resolve_generic_args_for,
};
use crate::ty::{ConstVal, IntWidth, Mode, Signedness, TraitId, Ty};

use super::Checker;
use super::generics::{identity_const_params, identity_params, partial_subst, unify_param_pattern};
use super::loans::{ActiveLoan, PermState};

pub(super) enum TraitMethodLookup {
    None,
    Found(TraitId, u32),
    Ambiguous(Vec<TraitId>),
}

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
        let (sid, preset_args) = if segments.len() == 1 && self.is_self_type_sym(segments[0]) {
            match self.active_self_ty.clone() {
                Some(Ty::Struct(sid, targs, cargs)) => (sid, Some((targs, cargs))),
                Some(Ty::Error) => return Ty::Error,
                Some(other) => {
                    self.diags.push(
                        Diagnostic::error(
                            format!("`Self` (`{}`) is not a struct", self.ty_name(&other)),
                            span,
                        )
                        .with_code("E0206"),
                    );
                    return Ty::Error;
                }
                None => {
                    self.diags.push(
                        Diagnostic::error(
                            "`Self` is only valid inside an `impl` block or `struct` invariant",
                            span,
                        )
                        .with_code("E0206"),
                    );
                    return Ty::Error;
                }
            }
        } else {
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
                        Ty::Struct(sid, args, cargs) => {
                            let preset = if alias.type_params.is_empty()
                                && alias.const_params.is_empty()
                                && (!args.is_empty() || !cargs.is_empty())
                            {
                                Some((args.clone(), cargs.clone()))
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
            }
        };
        self.expr_defs.insert(expr_id, DefId::Struct(sid));
        let sdef = self.symbols.structs[sid.0 as usize].clone();
        let struct_name = self.symbols.struct_display_name(sid, self.interner);
        let type_params = sdef.type_params.clone();
        let const_params = sdef.const_params.clone();
        let param_order = sdef.param_order.clone();
        let has_generics = !type_params.is_empty() || !const_params.is_empty();

        let (mut type_slots, mut const_slots) = self.seed_explicit_generic_args(
            &type_params,
            &const_params,
            &param_order,
            generics,
            preset_args,
            &struct_name,
            span,
        );

        // Step A: read-only peek pre-pass over field value expressions.
        if has_generics {
            for f in fields {
                if let Some(def_f) = sdef.fields.iter().find(|df| df.name == f.name)
                    && let Some(peeked) = self.peek_arg_ty(&f.value, mode)
                {
                    unify_param_pattern(
                        &def_f.ty,
                        &peeked,
                        &mut type_slots,
                        &mut const_slots,
                        mode,
                    );
                }
            }
        }

        // Step B: expected target type seeding.
        if let Some(exp) = expected
            && has_generics
        {
            let pattern = Ty::Struct(
                sid,
                identity_params(&type_params),
                identity_const_params(&const_params),
            );
            unify_param_pattern(&pattern, exp, &mut type_slots, &mut const_slots, mode);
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
                let exp_f = partial_subst(&def_f.ty, &type_slots, &const_slots);
                let val_ty = self.check_expr(&f.value, mode, exp_f.as_ref(), Some(loan_sink));
                if has_generics {
                    unify_param_pattern(
                        &def_f.ty,
                        &val_ty,
                        &mut type_slots,
                        &mut const_slots,
                        mode,
                    );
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

        // Step D: finalize generic args & check compatibility of all fields.
        let (final_targs, final_cargs) = self.finalize_generic_args(
            &type_params,
            &const_params,
            type_slots,
            const_slots,
            mode,
            mode == Mode::Exec,
            &struct_name,
            span,
        );
        for (def_ty, val_ty, val_span) in checked_fields {
            let expected_ty = def_ty.subst(&final_targs, &final_cargs);
            self.expect_compatible(&expected_ty, &val_ty, val_span, mode);
        }
        if !final_targs.is_empty() {
            self.expr_type_args.insert(expr_id, final_targs.clone());
        }
        if !final_cargs.is_empty() {
            self.expr_const_args.insert(expr_id, final_cargs.clone());
        }
        Ty::Struct(sid, final_targs, final_cargs)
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

        // Syntax 3: Type-parameter path `T::cmp(&a, &b)` / `T::le(a, b)`
        if segments.len() == 2 && !self.is_self_type_sym(segments[0]) {
            let skip_index_0 = matches!(self.active_self_ty, Some(Ty::Param { index: 0, .. }));
            if let Some((tp_idx, tp)) = self
                .active_type_params
                .iter()
                .enumerate()
                .find(|(idx, tp)| !(*idx == 0 && skip_index_0) && tp.name == segments[0])
                .map(|(idx, tp)| (idx, tp.clone()))
            {
                let method_sym = segments[1];
                let mut matches: Vec<(TraitId, u32, Span)> = Vec::new();
                for &tid in &tp.bounds {
                    let tdef = &self.symbols.traits[tid.0 as usize];
                    if let Some((midx, m)) = tdef
                        .methods
                        .iter()
                        .enumerate()
                        .find(|(_, m)| m.name == method_sym)
                    {
                        matches.push((tid, midx as u32, m.span));
                    }
                }
                if matches.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "no trait method `{}` found for type parameter `{}`",
                                self.interner.resolve(method_sym),
                                self.interner.resolve(tp.name)
                            ),
                            callee.span(),
                        )
                        .with_code("E0206"),
                    );
                    return Ty::Error;
                }
                if matches.len() > 1 {
                    let names: Vec<String> = matches
                        .iter()
                        .map(|&(tid, _, _)| self.symbols.trait_display_name(tid, self.interner))
                        .collect();
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "ambiguous trait method `{}::{}`: candidates from traits {}",
                                self.interner.resolve(tp.name),
                                self.interner.resolve(method_sym),
                                names.join(", ")
                            ),
                            callee.span(),
                        )
                        .with_code("E0223"),
                    );
                    return Ty::Error;
                }
                let (tid, midx, def_span) = matches[0];
                let has_non_lt = generics
                    .iter()
                    .any(|ga| !matches!(ga, GenericArg::Lifetime { .. }));
                if has_non_lt {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "trait method `{}` takes 0 generic arguments",
                                self.interner.resolve(method_sym)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                }
                let self_ty = Ty::Param {
                    index: tp_idx as u32,
                    name: tp.name,
                };
                let mut call_loans = Vec::new();
                let ret = self.check_trait_method_call_known_self(
                    call_id,
                    Some(*id),
                    tid,
                    midx,
                    def_span,
                    self_ty,
                    args,
                    span,
                    mode,
                    &mut call_loans,
                );
                self.release_loans(&call_loans);
                return ret;
            }
        }

        let is_self_path = segments.len() >= 2 && self.is_self_type_sym(segments[0]);
        let Some(resolved) = (if is_self_path {
            self.resolve_self_path(segments, callee.span())
        } else {
            self.symbols.resolve_path_in_mod(
                segments,
                self.current_module,
                callee.span(),
                self.interner,
                self.diags,
            )
        }) else {
            return Ty::Error;
        };

        // Syntax 2 & 4: Qualified trait path `Ord::cmp(...)` or `Self::cmp(...)`
        if let ResolvedPath::TraitMethod {
            trait_id,
            method_idx,
            def_span,
        } = resolved
        {
            let mut call_loans = Vec::new();
            let ret = if is_self_path {
                let has_non_lt = generics
                    .iter()
                    .any(|ga| !matches!(ga, GenericArg::Lifetime { .. }));
                if has_non_lt {
                    self.diags.push(
                        Diagnostic::error("`Self` trait method takes 0 generic arguments", span)
                            .with_code("E0310"),
                    );
                }
                let self_ty = self.active_self_ty.clone().unwrap_or(Ty::Error);
                self.check_trait_method_call_known_self(
                    call_id,
                    Some(*id),
                    trait_id,
                    method_idx,
                    def_span,
                    self_ty,
                    args,
                    span,
                    mode,
                    &mut call_loans,
                )
            } else {
                self.check_qualified_trait_method_call(
                    call_id,
                    *id,
                    trait_id,
                    method_idx,
                    def_span,
                    generics,
                    args,
                    span,
                    mode,
                    expected,
                    &mut call_loans,
                )
            };
            self.release_loans(&call_loans);
            return ret;
        }

        let (def, def_span, preset_target_ty) = match resolved {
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
                let const_params = edef.const_params.clone();
                let param_order = edef.param_order.clone();
                let has_generics = !type_params.is_empty() || !const_params.is_empty();
                let (mut type_slots, mut const_slots) = self.seed_explicit_generic_args(
                    &type_params,
                    &const_params,
                    &param_order,
                    generics,
                    preset_args,
                    &enum_name,
                    span,
                );

                // Step A: read-only peek pre-pass over variant arguments.
                if has_generics {
                    for (field_ty, arg) in vdef.fields.iter().zip(args.iter()) {
                        if let Some(peeked) = self.peek_arg_ty(arg, mode) {
                            unify_param_pattern(
                                field_ty,
                                &peeked,
                                &mut type_slots,
                                &mut const_slots,
                                mode,
                            );
                        }
                    }
                }

                // Step B: expected target type seeding.
                if let Some(exp) = expected
                    && has_generics
                {
                    let pattern = Ty::Enum(
                        eid,
                        identity_params(&type_params),
                        identity_const_params(&const_params),
                    );
                    unify_param_pattern(&pattern, exp, &mut type_slots, &mut const_slots, mode);
                }

                // Step C: left-to-right arg checking with partial substitution.
                let mut checked_args: Vec<(Ty, Ty, Span)> = Vec::with_capacity(args.len());
                for (field_ty, arg) in vdef.fields.iter().zip(args.iter()) {
                    let exp_f = partial_subst(field_ty, &type_slots, &const_slots);
                    let arg_ty = self.check_expr(arg, mode, exp_f.as_ref(), Some(loan_sink));
                    if has_generics {
                        unify_param_pattern(
                            field_ty,
                            &arg_ty,
                            &mut type_slots,
                            &mut const_slots,
                            mode,
                        );
                    }
                    checked_args.push((field_ty.clone(), arg_ty, arg.span()));
                }
                for extra in args.iter().skip(vdef.fields.len()) {
                    let _ = self.check_expr(extra, mode, None, Some(loan_sink));
                }

                // Step D: finalize generic args & check compatibility.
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
                for (field_ty, arg_ty, arg_span) in checked_args {
                    let expected_ty = field_ty.subst(&final_targs, &final_cargs);
                    self.expect_compatible(&expected_ty, &arg_ty, arg_span, mode);
                }
                let result_ty = Ty::Enum(eid, final_targs.clone(), final_cargs.clone());
                self.expr_types.insert(*id, result_ty.clone());
                if !final_targs.is_empty() {
                    self.expr_type_args.insert(call_id, final_targs.clone());
                    self.expr_type_args.insert(*id, final_targs);
                }
                if !final_cargs.is_empty() {
                    self.expr_const_args.insert(call_id, final_cargs.clone());
                    self.expr_const_args.insert(*id, final_cargs);
                }
                return result_ty;
            }
            ResolvedPath::InherentFn {
                fn_id,
                def_span,
                preset_target_ty,
            } => (DefId::Fn(fn_id), def_span, preset_target_ty),
            ResolvedPath::Item { def, def_span } => (def, def_span, None),
            ResolvedPath::TraitMethod { .. } => unreachable!("handled above"),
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
                let fn_name = self.symbols.fn_display_name(fid, self.interner);
                self.check_fn_call_modal_and_unsafe(&sig, &fn_name, def_span, span, mode);

                let is_runtime = sig.kind != FnKind::Spec;
                let (mut init_tslots, mut init_cslots) = (
                    vec![None; sig.type_params.len()],
                    vec![None; sig.const_params.len()],
                );

                if let (Some(self_pat), Some(preset_ty)) =
                    (sig.self_ty.as_ref(), preset_target_ty.as_ref())
                {
                    unify_param_pattern(
                        self_pat,
                        preset_ty,
                        &mut init_tslots,
                        &mut init_cslots,
                        mode,
                    );
                }

                // Handle turbofish on associated function paths (`Type::<u64, 8>::new()` or
                // `Type::method::<U>()`). If `generics` doesn't match `sig.param_order.len()`
                // but matches the owner ADT's `param_order.len()`, resolve it as ADT args and
                // unify against `sig.self_ty`.
                let non_lt_count = generics
                    .iter()
                    .filter(|ga| !matches!(ga, GenericArg::Lifetime { .. }))
                    .count();
                let mut remaining_generics: &[GenericArg] = generics;
                if non_lt_count > 0
                    && non_lt_count != sig.param_order.len()
                    && preset_target_ty.is_none()
                    && let (Some(owner), Some(self_pat)) = (sig.impl_owner, sig.self_ty.as_ref())
                {
                    let adt_matches = match owner {
                        AdtOwner::Struct(sid) => {
                            self.symbols.structs[sid.0 as usize].param_order.len() == non_lt_count
                        }
                        AdtOwner::Enum(eid) => {
                            self.symbols.enums[eid.0 as usize].param_order.len() == non_lt_count
                        }
                    };
                    if adt_matches {
                        let adt_ty = match owner {
                            AdtOwner::Struct(sid) => {
                                let sdef = self.symbols.structs[sid.0 as usize].clone();
                                let sname = self.symbols.struct_display_name(sid, self.interner);
                                let (targs, cargs, ok) = resolve_generic_args_for(
                                    generics,
                                    &sdef.param_order,
                                    sdef.type_params.len(),
                                    sdef.const_params.len(),
                                    &sname,
                                    span,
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
                                if ok {
                                    Some(Ty::Struct(sid, targs, cargs))
                                } else {
                                    None
                                }
                            }
                            AdtOwner::Enum(eid) => {
                                let edef = self.symbols.enums[eid.0 as usize].clone();
                                let ename = self.symbols.enum_display_name(eid, self.interner);
                                let (targs, cargs, ok) = resolve_generic_args_for(
                                    generics,
                                    &edef.param_order,
                                    edef.type_params.len(),
                                    edef.const_params.len(),
                                    &ename,
                                    span,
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
                                if ok {
                                    Some(Ty::Enum(eid, targs, cargs))
                                } else {
                                    None
                                }
                            }
                        };
                        if let Some(target_ty) = adt_ty {
                            unify_param_pattern(
                                self_pat,
                                &target_ty,
                                &mut init_tslots,
                                &mut init_cslots,
                                mode,
                            );
                        }
                        remaining_generics = &[];
                    }
                }

                let (final_targs, final_cargs) = self.check_generic_call_args(
                    &sig.type_params,
                    &sig.const_params,
                    &sig.param_order,
                    remaining_generics,
                    init_tslots,
                    init_cslots,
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
                if !final_targs.is_empty() {
                    self.expr_type_args.insert(call_id, final_targs.clone());
                    self.expr_type_args.insert(*id, final_targs.clone());
                }
                if !final_cargs.is_empty() {
                    self.expr_const_args.insert(call_id, final_cargs.clone());
                    self.expr_const_args.insert(*id, final_cargs.clone());
                }
                sig.ret.subst(&final_targs, &final_cargs)
            }

            DefId::ExternFn(efid) => {
                let sig = self.symbols.extern_fns[efid.0 as usize].clone();
                let fn_name = self.symbols.extern_fn_display_name(efid, self.interner);
                if mode != Mode::Exec {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "cannot call `extern` function `{fn_name}` inside `Spec`/`Proof` mode"
                            ),
                            span,
                        )
                        .with_code("E0305")
                        .with_label(def_span, "extern function declared here"),
                    );
                } else if !self.in_unsafe {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "call to `extern` function `{fn_name}` requires an `unsafe` block or `unsafe fn`"
                            ),
                            span,
                        )
                        .with_code("E0406")
                        .with_label(def_span, "extern function declared here"),
                    );
                }
                let _ = self.check_generic_call_args(
                    &[],
                    &[],
                    &[],
                    generics,
                    Vec::new(),
                    Vec::new(),
                    &sig.params,
                    &sig.ret,
                    args,
                    expected,
                    span,
                    mode,
                    true,
                    &fn_name,
                    &mut call_loans,
                );
                sig.ret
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
                let init_tslots = vec![None; sig.type_params.len()];
                let init_cslots = vec![None; sig.const_params.len()];
                let (final_targs, final_cargs) = self.check_generic_call_args(
                    &sig.type_params,
                    &sig.const_params,
                    &sig.param_order,
                    generics,
                    init_tslots,
                    init_cslots,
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
                if !final_targs.is_empty() {
                    self.expr_type_args.insert(call_id, final_targs.clone());
                    self.expr_type_args.insert(*id, final_targs);
                }
                if !final_cargs.is_empty() {
                    self.expr_const_args.insert(call_id, final_cargs.clone());
                    self.expr_const_args.insert(*id, final_cargs);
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
                let init_tslots = vec![None; sig.type_params.len()];
                let init_cslots = vec![None; sig.const_params.len()];
                let (final_targs, final_cargs) = self.check_generic_call_args(
                    &sig.type_params,
                    &sig.const_params,
                    &sig.param_order,
                    generics,
                    init_tslots,
                    init_cslots,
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
                if !final_targs.is_empty() {
                    self.expr_type_args.insert(call_id, final_targs.clone());
                    self.expr_type_args.insert(*id, final_targs);
                }
                if !final_cargs.is_empty() {
                    self.expr_const_args.insert(call_id, final_cargs.clone());
                    self.expr_const_args.insert(*id, final_cargs);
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

    fn check_fn_call_modal_and_unsafe(
        &mut self,
        sig: &crate::symbols::FnSig,
        fn_name: &str,
        def_span: Span,
        call_span: Span,
        mode: Mode,
    ) {
        // `(NI-Call)`: Enforce strict world & seal call segregation.
        match (mode, sig.kind) {
            (Mode::Exec, FnKind::Spec) => {
                self.diags.push(
                    Diagnostic::error(
                        format!("cannot call erased `spec fn {fn_name}` from runtime `Exec` code"),
                        call_span,
                    )
                    .with_code("E0305")
                    .with_label(def_span, "declared as `spec fn` here"),
                );
            }
            (Mode::Exec, FnKind::Exec) if self.in_sealed_fn => {
                self.diags.push(
                    Diagnostic::error(
                        format!("`sealed fn` cannot call unsealed `fn {fn_name}`"),
                        call_span,
                    )
                    .with_code("E0305")
                    .with_label(def_span, "not marked `sealed` here"),
                );
            }
            (Mode::Spec | Mode::Proof, FnKind::Exec | FnKind::Sealed) => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "cannot call runtime function `{fn_name}` inside `Spec`/`Proof` mode"
                        ),
                        call_span,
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
                        "call to `unsafe fn {fn_name}` requires an `unsafe` block or `unsafe fn`"
                    ),
                    call_span,
                )
                .with_code("E0406"),
            );
        }
    }

    fn check_trait_method_call_modal_and_unsafe(
        &mut self,
        tm: &TraitMethodSig,
        fn_name: &str,
        def_span: Span,
        call_span: Span,
        mode: Mode,
    ) {
        match (mode, tm.kind) {
            (Mode::Exec, FnKind::Spec) => {
                self.diags.push(
                    Diagnostic::error(
                        format!("cannot call erased `spec fn {fn_name}` from runtime `Exec` code"),
                        call_span,
                    )
                    .with_code("E0305")
                    .with_label(def_span, "declared as `spec fn` here"),
                );
            }
            (Mode::Exec, FnKind::Exec) if self.in_sealed_fn => {
                self.diags.push(
                    Diagnostic::error(
                        format!("`sealed fn` cannot call unsealed `fn {fn_name}`"),
                        call_span,
                    )
                    .with_code("E0305")
                    .with_label(def_span, "not marked `sealed` here"),
                );
            }
            (Mode::Spec | Mode::Proof, FnKind::Exec | FnKind::Sealed) => {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "cannot call runtime function `{fn_name}` inside `Spec`/`Proof` mode"
                        ),
                        call_span,
                    )
                    .with_code("E0305")
                    .with_label(def_span, "runtime function declared here"),
                );
            }
            _ => {}
        }
        if mode == Mode::Exec && tm.is_unsafe && !self.in_unsafe {
            self.diags.push(
                Diagnostic::error(
                    format!(
                        "call to `unsafe fn {fn_name}` requires an `unsafe` block or `unsafe fn`"
                    ),
                    call_span,
                )
                .with_code("E0406"),
            );
        }
    }

    /// Look up a trait method (requiring `receiver.is_some()` when `require_receiver` is true)
    /// for `base_ty` in the current generic bound / module scope.
    pub(super) fn lookup_trait_item_for_type(
        &self,
        base_ty: &Ty,
        method: Symbol,
        require_receiver: bool,
    ) -> TraitMethodLookup {
        if *base_ty == Ty::Error {
            return TraitMethodLookup::None;
        }
        let mut candidates: Vec<(TraitId, u32)> = Vec::new();
        if let Ty::Param { index, .. } = base_ty {
            if let Some(tp) = self.active_type_params.get(*index as usize) {
                for &tid in &tp.bounds {
                    let tdef = &self.symbols.traits[tid.0 as usize];
                    if let Some((midx, _)) = tdef.methods.iter().enumerate().find(|(_, m)| {
                        m.name == method && (!require_receiver || m.receiver.is_some())
                    }) {
                        candidates.push((tid, midx as u32));
                    }
                }
            }
        } else {
            let mut in_scope_traits: Vec<TraitId> = Vec::new();
            if let Some(mod_def) = self.symbols.modules.get(self.current_module.0 as usize) {
                for entry in mod_def.entries.values() {
                    if let DefId::Trait(tid) = entry.def
                        && !in_scope_traits.contains(&tid)
                    {
                        in_scope_traits.push(tid);
                    }
                }
            }
            if let Some(tid) = self.active_impl_trait
                && !in_scope_traits.contains(&tid)
            {
                in_scope_traits.push(tid);
            }
            for tid in in_scope_traits {
                let tdef = &self.symbols.traits[tid.0 as usize];
                if let Some((midx, _)) =
                    tdef.methods.iter().enumerate().find(|(_, m)| {
                        m.name == method && (!require_receiver || m.receiver.is_some())
                    })
                    && self
                        .symbols
                        .resolve_trait_impl_in_bounds(base_ty, tid, &self.active_type_params)
                        .is_some()
                {
                    candidates.push((tid, midx as u32));
                }
            }
        }

        match candidates.len() {
            0 => TraitMethodLookup::None,
            1 => TraitMethodLookup::Found(candidates[0].0, candidates[0].1),
            _ => TraitMethodLookup::Ambiguous(candidates.into_iter().map(|(tid, _)| tid).collect()),
        }
    }

    pub(super) fn lookup_trait_method_for_receiver(
        &self,
        base_ty: &Ty,
        method: Symbol,
    ) -> TraitMethodLookup {
        self.lookup_trait_item_for_type(base_ty, method, true)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_trait_method_call_known_self(
        &mut self,
        call_id: ExprId,
        callee_id: Option<ExprId>,
        trait_id: TraitId,
        method_idx: u32,
        def_span: Span,
        self_ty: Ty,
        args: &[Expr],
        call_span: Span,
        mode: Mode,
        call_loans: &mut Vec<ActiveLoan>,
    ) -> Ty {
        let tm = self.symbols.traits[trait_id.0 as usize].methods[method_idx as usize].clone();
        let fn_name = format!(
            "{}::{}",
            self.symbols.trait_display_name(trait_id, self.interner),
            self.interner.resolve(tm.name)
        );
        self.check_trait_method_call_modal_and_unsafe(&tm, &fn_name, def_span, call_span, mode);

        if tm.params.len() != args.len() {
            self.diags.push(
                Diagnostic::error(
                    format!(
                        "expected {} argument(s), found {}",
                        tm.params.len(),
                        args.len()
                    ),
                    call_span,
                )
                .with_code("E0312"),
            );
        }

        let subst_self = [self_ty.clone()];
        for (p, a) in tm.params.iter().zip(args.iter()) {
            let arg_mode = if p.is_ghost { Mode::Spec } else { mode };
            let exp_ty = p.ty.subst(&subst_self, &[]);
            let arg_ty = self.check_expr(a, arg_mode, Some(&exp_ty), Some(call_loans));
            self.expect_compatible(&exp_ty, &arg_ty, a.span(), arg_mode);
        }
        for extra in args.iter().skip(tm.params.len()) {
            let _ = self.check_expr(extra, mode, None, Some(call_loans));
        }

        let def = DefId::TraitMethod(trait_id, method_idx);
        self.expr_defs.insert(call_id, def);
        self.expr_type_args.insert(call_id, subst_self.to_vec());
        if let Some(cid) = callee_id {
            self.expr_defs.insert(cid, def);
            self.expr_type_args.insert(cid, subst_self.to_vec());
            self.expr_modes.insert(cid, mode);
        }
        tm.ret.subst(&subst_self, &[])
    }

    #[allow(clippy::too_many_arguments)]
    fn check_qualified_trait_method_call(
        &mut self,
        call_id: ExprId,
        callee_id: ExprId,
        trait_id: TraitId,
        method_idx: u32,
        def_span: Span,
        generics: &[GenericArg],
        args: &[Expr],
        call_span: Span,
        mode: Mode,
        expected: Option<&Ty>,
        call_loans: &mut Vec<ActiveLoan>,
    ) -> Ty {
        let tm = self.symbols.traits[trait_id.0 as usize].methods[method_idx as usize].clone();
        let fn_name = format!(
            "{}::{}",
            self.symbols.trait_display_name(trait_id, self.interner),
            self.interner.resolve(tm.name)
        );
        self.check_trait_method_call_modal_and_unsafe(&tm, &fn_name, def_span, call_span, mode);

        let self_sym = self
            .interner
            .lookup("Self")
            .or_else(|| self.interner.lookup("self"))
            .unwrap_or(self.symbols.traits[trait_id.0 as usize].name);
        let type_params = [TypeParamDef {
            name: self_sym,
            is_copy: false,
            bounds: vec![trait_id],
            span: def_span,
        }];
        let param_order = [GenericParamKind::Type(0)];
        let is_runtime = tm.kind != FnKind::Spec;

        let (final_targs, _) = self.check_generic_call_args(
            &type_params,
            &[],
            &param_order,
            generics,
            vec![None],
            Vec::new(),
            &tm.params,
            &tm.ret,
            args,
            expected,
            call_span,
            mode,
            is_runtime,
            &fn_name,
            call_loans,
        );

        let def = DefId::TraitMethod(trait_id, method_idx);
        self.expr_defs.insert(call_id, def);
        self.expr_defs.insert(callee_id, def);
        self.expr_modes.insert(callee_id, mode);
        if !final_targs.is_empty() {
            self.expr_type_args.insert(call_id, final_targs.clone());
            self.expr_type_args.insert(callee_id, final_targs.clone());
        }
        tm.ret.subst(&final_targs, &[])
    }

    #[allow(clippy::too_many_arguments)]
    fn check_generic_call_args(
        &mut self,
        type_params: &[TypeParamDef],
        const_params: &[ConstParamDef],
        param_order: &[GenericParamKind],
        generics: &[GenericArg],
        mut type_slots: Vec<Option<Ty>>,
        mut const_slots: Vec<Option<ConstVal>>,
        params: &[crate::symbols::ParamSig],
        ret_pattern: &Ty,
        args: &[Expr],
        expected: Option<&Ty>,
        call_span: Span,
        call_mode: Mode,
        is_runtime_item: bool,
        item_name: &str,
        call_loans: &mut Vec<ActiveLoan>,
    ) -> (Vec<Ty>, Vec<ConstVal>) {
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

        let has_generics = !type_params.is_empty() || !const_params.is_empty();
        let has_non_lt = generics
            .iter()
            .any(|ga| !matches!(ga, GenericArg::Lifetime { .. }));
        if has_non_lt {
            let (explicit_t, explicit_c, ok) = resolve_generic_args_for(
                generics,
                param_order,
                type_params.len(),
                const_params.len(),
                item_name,
                call_span,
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
            if ok {
                for (slot, ty) in type_slots.iter_mut().zip(explicit_t) {
                    *slot = Some(ty);
                }
                for (slot, cv) in const_slots.iter_mut().zip(explicit_c) {
                    *slot = Some(cv);
                }
            } else {
                for slot in &mut type_slots {
                    if slot.is_none() {
                        *slot = Some(Ty::Error);
                    }
                }
                for slot in &mut const_slots {
                    if slot.is_none() {
                        *slot = Some(ConstVal::Error);
                    }
                }
            }
        }

        // Step A: read-only peek pre-pass over arguments.
        if has_generics {
            for (p, a) in params.iter().zip(args.iter()) {
                let arg_mode = if p.is_ghost { Mode::Spec } else { call_mode };
                if let Some(peeked) = self.peek_arg_ty(a, arg_mode) {
                    unify_param_pattern(
                        &p.ty,
                        &peeked,
                        &mut type_slots,
                        &mut const_slots,
                        arg_mode,
                    );
                }
            }
        }

        // Step B: expected return type seeding.
        if let Some(exp) = expected
            && has_generics
        {
            unify_param_pattern(
                ret_pattern,
                exp,
                &mut type_slots,
                &mut const_slots,
                call_mode,
            );
        }

        // Step C: left-to-right arg checking with partial substitution.
        let mut checked_args: Vec<(Ty, Ty, Span, Mode)> = Vec::with_capacity(args.len());
        for (p, a) in params.iter().zip(args.iter()) {
            let arg_mode = if p.is_ghost { Mode::Spec } else { call_mode };
            let exp_arg = partial_subst(&p.ty, &type_slots, &const_slots);
            let arg_ty = self.check_expr(a, arg_mode, exp_arg.as_ref(), Some(call_loans));
            if has_generics {
                unify_param_pattern(&p.ty, &arg_ty, &mut type_slots, &mut const_slots, arg_mode);
            }
            checked_args.push((p.ty.clone(), arg_ty, a.span(), arg_mode));
        }
        for extra in args.iter().skip(params.len()) {
            let _ = self.check_expr(extra, call_mode, None, Some(call_loans));
        }

        // Step D: finalize generic args & check compatibility for every argument.
        let (final_targs, final_cargs) = self.finalize_generic_args(
            type_params,
            const_params,
            type_slots,
            const_slots,
            call_mode,
            is_runtime_item,
            item_name,
            call_span,
        );
        for (p_ty, arg_ty, arg_span, arg_mode) in checked_args {
            let expected_ty = p_ty.subst(&final_targs, &final_cargs);
            self.expect_compatible(&expected_ty, &arg_ty, arg_span, arg_mode);
        }
        (final_targs, final_cargs)
    }

    fn is_adt_receiver(ty: &Ty, mode: Mode) -> bool {
        let base = match ty {
            Ty::Ref { inner, .. } => inner.as_ref(),
            other => other,
        };
        match base {
            Ty::Struct(_, _, _) | Ty::Enum(_, _, _) => true,
            Ty::StructView(_, _, _) | Ty::EnumView(_, _, _) => mode.is_erased(),
            _ => false,
        }
    }

    fn lookup_inherent_method(
        &self,
        base_ty: &Ty,
        method: Symbol,
        mode: Mode,
    ) -> Option<InherentMethod> {
        match base_ty {
            Ty::Struct(sid, _, _) => self.symbols.structs[sid.0 as usize]
                .inherent_methods
                .iter()
                .find(|m| m.name == method)
                .cloned(),
            Ty::StructView(sid, _, _) if mode.is_erased() => self.symbols.structs[sid.0 as usize]
                .inherent_methods
                .iter()
                .find(|m| m.name == method)
                .cloned(),
            Ty::Enum(eid, _, _) => self.symbols.enums[eid.0 as usize]
                .inherent_methods
                .iter()
                .find(|m| m.name == method)
                .cloned(),
            Ty::EnumView(eid, _, _) if mode.is_erased() => self.symbols.enums[eid.0 as usize]
                .inherent_methods
                .iter()
                .find(|m| m.name == method)
                .cloned(),
            _ => None,
        }
    }

    fn is_builtin_method_on(recv_ty: &Ty, m_name: &str) -> bool {
        match m_name {
            "len" => match recv_ty {
                Ty::Seq(_) | Ty::Array(_, _) | Ty::Slice(_) => true,
                Ty::Ref { inner, .. } => {
                    matches!(inner.as_ref(), Ty::Slice(_) | Ty::Array(_, _))
                }
                _ => false,
            },
            "as_ptr" => match recv_ty {
                Ty::Array(_, _) => true,
                Ty::Ref { inner, .. } => {
                    matches!(inner.as_ref(), Ty::Slice(_) | Ty::Array(_, _) | Ty::Str)
                }
                _ => false,
            },
            "as_mut_ptr" => match recv_ty {
                Ty::Array(_, _) => true,
                Ty::Ref { inner, .. } => {
                    matches!(inner.as_ref(), Ty::Slice(_) | Ty::Array(_, _))
                }
                _ => false,
            },
            "add" => matches!(recv_ty, Ty::RawPtr { .. }),
            "as_nat" => matches!(recv_ty, Ty::Int(Signedness::Unsigned, _) | Ty::MathNat),
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
            | "saturating_sub" | "overflowing_add" | "overflowing_sub" | "overflowing_mul" => {
                recv_ty.is_machine_int()
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_method_call(
        &mut self,
        expr_id: ExprId,
        receiver: &Expr,
        method: Symbol,
        generics: &[GenericArg],
        args: &[Expr],
        span: Span,
        mode: Mode,
        expected: Option<&Ty>,
    ) -> Ty {
        let m_name_str = self.interner.resolve(method).to_string();

        // Non-destructive receiver type inspection: check inherent methods and trait methods
        // before evaluating `receiver` so `&self` / `&mut self` auto-ref never prematurely
        // moves a non-Copy local (struct, enum, or generic `T`).
        if let Some(peeked) = self.peek_arg_ty(receiver, mode) {
            let base_ty = match &peeked {
                Ty::Ref { inner, .. } => inner.as_ref().clone(),
                other => other.clone(),
            };
            if Self::is_adt_receiver(&peeked, mode)
                && self
                    .lookup_inherent_method(&base_ty, method, mode)
                    .is_some()
            {
                return self.check_inherent_method_call(
                    expr_id, receiver, peeked, false, method, generics, args, span, mode, expected,
                );
            }
            if !Self::is_builtin_method_on(&peeked, &m_name_str) {
                match self.lookup_trait_method_for_receiver(&base_ty, method) {
                    TraitMethodLookup::Found(tid, midx) => {
                        return self.check_trait_method_call_on_receiver(
                            expr_id, receiver, peeked, false, tid, midx, generics, args, span, mode,
                        );
                    }
                    TraitMethodLookup::Ambiguous(tids) => {
                        let names: Vec<String> = tids
                            .iter()
                            .map(|&tid| self.symbols.trait_display_name(tid, self.interner))
                            .collect();
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "ambiguous method `{m_name_str}` on `{}`: candidates from traits {}",
                                    self.ty_name(&base_ty),
                                    names.join(", ")
                                ),
                                span,
                            )
                            .with_code("E0223"),
                        );
                        return Ty::Error;
                    }
                    TraitMethodLookup::None => {}
                }
            }
            if Self::is_adt_receiver(&peeked, mode) {
                return self.check_inherent_method_call(
                    expr_id, receiver, peeked, false, method, generics, args, span, mode, expected,
                );
            }
        }

        // Either built-in receiver or complex temporary expression (e.g. `if`/`match`/block):
        // evaluate receiver safely (without moving local refs or arrays for `.len()`/`.as_ptr()`/`.as_mut_ptr()`).
        let recv_ty = if let Some(local_id) = self.direct_local(receiver) {
            let info_ty = self.locals[local_id.0 as usize].ty.clone();
            if matches!(info_ty, Ty::Ref { .. })
                || (matches!(info_ty, Ty::Array(_, _))
                    && matches!(m_name_str.as_str(), "len" | "as_ptr" | "as_mut_ptr"))
            {
                self.read_ref_without_moving(local_id, receiver.id(), receiver.span(), mode)
            } else {
                self.check_expr(receiver, mode, None, None)
            }
        } else {
            self.check_expr(receiver, mode, None, None)
        };

        let base_ty = match &recv_ty {
            Ty::Ref { inner, .. } => inner.as_ref().clone(),
            other => other.clone(),
        };
        if Self::is_adt_receiver(&recv_ty, mode)
            && self
                .lookup_inherent_method(&base_ty, method, mode)
                .is_some()
        {
            return self.check_inherent_method_call(
                expr_id, receiver, recv_ty, true, method, generics, args, span, mode, expected,
            );
        }
        if !Self::is_builtin_method_on(&recv_ty, &m_name_str) {
            match self.lookup_trait_method_for_receiver(&base_ty, method) {
                TraitMethodLookup::Found(tid, midx) => {
                    return self.check_trait_method_call_on_receiver(
                        expr_id, receiver, recv_ty, true, tid, midx, generics, args, span, mode,
                    );
                }
                TraitMethodLookup::Ambiguous(tids) => {
                    let names: Vec<String> = tids
                        .iter()
                        .map(|&tid| self.symbols.trait_display_name(tid, self.interner))
                        .collect();
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "ambiguous method `{m_name_str}` on `{}`: candidates from traits {}",
                                self.ty_name(&base_ty),
                                names.join(", ")
                            ),
                            span,
                        )
                        .with_code("E0223"),
                    );
                    return Ty::Error;
                }
                TraitMethodLookup::None => {}
            }
        }
        if Self::is_adt_receiver(&recv_ty, mode) {
            return self.check_inherent_method_call(
                expr_id, receiver, recv_ty, true, method, generics, args, span, mode, expected,
            );
        }

        let m_name = m_name_str.as_str();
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

            "as_ptr" => {
                if mode != Mode::Exec {
                    self.diags.push(
                        Diagnostic::error("`as_ptr()` is only allowed in `Exec` mode", span)
                            .with_code("E0303"),
                    );
                    return Ty::Error;
                }
                if !args.is_empty() {
                    self.diags.push(
                        Diagnostic::error("`as_ptr()` takes 0 arguments", span).with_code("E0312"),
                    );
                    for a in args {
                        let _ = self.check_expr(a, Mode::Exec, None, None);
                    }
                }
                match &recv_ty {
                    Ty::Array(elem, _) => Ty::RawPtr {
                        is_mut: false,
                        inner: elem.clone(),
                    },
                    Ty::Ref { inner, .. } => match inner.as_ref() {
                        Ty::Slice(elem) | Ty::Array(elem, _) => Ty::RawPtr {
                            is_mut: false,
                            inner: elem.clone(),
                        },
                        Ty::Str => Ty::RawPtr {
                            is_mut: false,
                            inner: Box::new(Ty::Int(Signedness::Unsigned, IntWidth::B8)),
                        },
                        Ty::Error => Ty::Error,
                        _ => {
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "no method `as_ptr` on type `{}`",
                                        self.ty_name(&recv_ty)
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
                                format!("no method `as_ptr` on type `{}`", self.ty_name(&recv_ty)),
                                span,
                            )
                            .with_code("E0311"),
                        );
                        Ty::Error
                    }
                }
            }

            "as_mut_ptr" => {
                if mode != Mode::Exec {
                    self.diags.push(
                        Diagnostic::error("`as_mut_ptr()` is only allowed in `Exec` mode", span)
                            .with_code("E0303"),
                    );
                    return Ty::Error;
                }
                if !args.is_empty() {
                    self.diags.push(
                        Diagnostic::error("`as_mut_ptr()` takes 0 arguments", span)
                            .with_code("E0312"),
                    );
                    for a in args {
                        let _ = self.check_expr(a, Mode::Exec, None, None);
                    }
                }
                match &recv_ty {
                    Ty::Ref {
                        is_mut: true,
                        inner,
                    } => match inner.as_ref() {
                        Ty::Slice(elem) | Ty::Array(elem, _) => Ty::RawPtr {
                            is_mut: true,
                            inner: elem.clone(),
                        },
                        Ty::Error => Ty::Error,
                        _ => {
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "no method `as_mut_ptr` on type `{}`",
                                        self.ty_name(&recv_ty)
                                    ),
                                    span,
                                )
                                .with_code("E0311"),
                            );
                            Ty::Error
                        }
                    },
                    Ty::Ref {
                        is_mut: false,
                        inner,
                    } => match inner.as_ref() {
                        Ty::Slice(_) | Ty::Array(_, _) => {
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "cannot call `as_mut_ptr()` on immutable `{}`",
                                        self.ty_name(&recv_ty)
                                    ),
                                    span,
                                )
                                .with_code("E0402"),
                            );
                            Ty::Error
                        }
                        Ty::Error => Ty::Error,
                        _ => {
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "no method `as_mut_ptr` on type `{}`",
                                        self.ty_name(&recv_ty)
                                    ),
                                    span,
                                )
                                .with_code("E0311"),
                            );
                            Ty::Error
                        }
                    },
                    Ty::Array(elem, _) => {
                        let is_mutable_place = self
                            .place_root_local(receiver)
                            .is_some_and(|root_id| self.place_is_mutable(receiver, root_id));
                        if !is_mutable_place {
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "cannot call `as_mut_ptr()` on immutable `{}`; declare it `mut`",
                                        self.ty_name(&recv_ty)
                                    ),
                                    span,
                                )
                                .with_code("E0402"),
                            );
                            Ty::Error
                        } else {
                            Ty::RawPtr {
                                is_mut: true,
                                inner: elem.clone(),
                            }
                        }
                    }
                    Ty::Error => Ty::Error,
                    _ => {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "no method `as_mut_ptr` on type `{}`",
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

            "add" if matches!(recv_ty, Ty::RawPtr { .. }) => {
                if mode != Mode::Exec {
                    self.diags.push(
                        Diagnostic::error(
                            "raw pointer `.add()` is only allowed in `Exec` mode",
                            span,
                        )
                        .with_code("E0303"),
                    );
                    return Ty::Error;
                }
                if !self.in_unsafe {
                    self.diags.push(
                        Diagnostic::error(
                            "raw pointer `.add()` requires an `unsafe` block or `unsafe fn`",
                            span,
                        )
                        .with_code("E0406"),
                    );
                }
                if args.len() != 1 {
                    self.diags.push(
                        Diagnostic::error("`add()` takes 1 argument", span).with_code("E0312"),
                    );
                    for a in args {
                        let _ = self.check_expr(a, Mode::Exec, None, None);
                    }
                } else {
                    let off_ty = self.check_expr(&args[0], Mode::Exec, Some(&Ty::usize()), None);
                    self.expect_compatible(&Ty::usize(), &off_ty, args[0].span(), Mode::Exec);
                }
                recv_ty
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

    #[allow(clippy::too_many_arguments)]
    fn check_inherent_method_call(
        &mut self,
        expr_id: ExprId,
        receiver: &Expr,
        inspected_recv_ty: Ty,
        already_checked: bool,
        method: Symbol,
        generics: &[GenericArg],
        args: &[Expr],
        span: Span,
        mode: Mode,
        expected: Option<&Ty>,
    ) -> Ty {
        let m_name = self.interner.resolve(method).to_string();
        let base_ty = match &inspected_recv_ty {
            Ty::Ref { inner, .. } => inner.as_ref().clone(),
            other => other.clone(),
        };

        let Some(im) = self.lookup_inherent_method(&base_ty, method, mode) else {
            if !already_checked {
                let _ = self.check_expr(receiver, mode, None, None);
            }
            self.diags.push(
                Diagnostic::error(
                    format!(
                        "no method `{m_name}` found for type `{}`",
                        self.ty_name(&base_ty)
                    ),
                    span,
                )
                .with_code("E0311"),
            );
            return Ty::Error;
        };

        let Some(recv_kind) = im.receiver else {
            if !already_checked {
                let _ = self.check_expr(receiver, mode, None, None);
            }
            self.diags.push(
                Diagnostic::error(
                    format!(
                        "`{m_name}` is an associated function, not a method (has no `self` receiver)"
                    ),
                    span,
                )
                .with_code("E0311")
                .with_label(im.span, "defined without `self` here"),
            );
            return Ty::Error;
        };

        if !self
            .symbols
            .is_visible(im.vis, im.impl_module, self.current_module)
        {
            self.diags.push(
                Diagnostic::error(
                    format!(
                        "method `{m_name}` on `{}` is private",
                        self.ty_name(&base_ty)
                    ),
                    span,
                )
                .with_code("E0210")
                .with_label(im.span, "private method declared here"),
            );
        }

        let sig = self.symbols.fns[im.fn_id.0 as usize].clone();
        let fn_name = self.symbols.fn_display_name(im.fn_id, self.interner);
        self.check_fn_call_modal_and_unsafe(&sig, &fn_name, im.span, span, mode);

        // Temporary loan scope spanning the receiver auto-ref/reborrow and all arguments.
        let mut call_loans = Vec::new();
        let actual_recv_ty = self.check_method_receiver(
            receiver,
            &inspected_recv_ty,
            already_checked,
            recv_kind,
            span,
            mode,
            &mut call_loans,
        );

        let actual_base_ty = match &actual_recv_ty {
            Ty::Ref { inner, .. } => inner.as_ref().clone(),
            other => other.clone(),
        };

        let explicit_param_count = sig.params.len().saturating_sub(1);
        if args.len() != explicit_param_count {
            self.diags.push(
                Diagnostic::error(
                    format!(
                        "method `{m_name}` expects {} argument(s), found {}",
                        explicit_param_count,
                        args.len()
                    ),
                    span,
                )
                .with_code("E0312"),
            );
        }

        let mut type_slots: Vec<Option<Ty>> = vec![None; sig.type_params.len()];
        let mut const_slots: Vec<Option<ConstVal>> = vec![None; sig.const_params.len()];

        // Unify `impl_target_ty` against the receiver's base ADT type.
        unify_param_pattern(
            &im.impl_target_ty,
            &actual_base_ty,
            &mut type_slots,
            &mut const_slots,
            mode,
        );

        // Apply method-own turbofish `x.method::<U, M>(...)`.
        let has_non_lt = generics
            .iter()
            .any(|ga| !matches!(ga, GenericArg::Lifetime { .. }));
        if has_non_lt {
            let m_order: Vec<GenericParamKind> = sig
                .param_order
                .iter()
                .filter_map(|&k| match k {
                    GenericParamKind::Type(i) if (i as usize) >= im.impl_type_param_count => {
                        Some(GenericParamKind::Type(i - im.impl_type_param_count as u32))
                    }
                    GenericParamKind::Const(j) if (j as usize) >= im.impl_const_param_count => {
                        Some(GenericParamKind::Const(
                            j - im.impl_const_param_count as u32,
                        ))
                    }
                    _ => None,
                })
                .collect();
            let m_tp_count = sig.type_params.len() - im.impl_type_param_count;
            let m_cp_count = sig.const_params.len() - im.impl_const_param_count;
            let (mt, mc, ok) = resolve_generic_args_for(
                generics,
                &m_order,
                m_tp_count,
                m_cp_count,
                &fn_name,
                span,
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
            if ok {
                for (i, ty) in mt.into_iter().enumerate() {
                    type_slots[im.impl_type_param_count + i] = Some(ty);
                }
                for (j, cv) in mc.into_iter().enumerate() {
                    const_slots[im.impl_const_param_count + j] = Some(cv);
                }
            } else {
                type_slots[im.impl_type_param_count..].fill(Some(Ty::Error));
                const_slots[im.impl_const_param_count..].fill(Some(ConstVal::Error));
            }
        }

        let has_generics = !sig.type_params.is_empty() || !sig.const_params.is_empty();
        let explicit_params = if sig.params.is_empty() {
            &[][..]
        } else {
            &sig.params[1..]
        };

        // Step A: read-only peek over explicit method arguments.
        if has_generics {
            for (p, a) in explicit_params.iter().zip(args.iter()) {
                let arg_mode = if p.is_ghost { Mode::Spec } else { mode };
                if let Some(peeked) = self.peek_arg_ty(a, arg_mode) {
                    unify_param_pattern(
                        &p.ty,
                        &peeked,
                        &mut type_slots,
                        &mut const_slots,
                        arg_mode,
                    );
                }
            }
        }

        // Step B: expected return type seeding.
        if let Some(exp) = expected
            && has_generics
        {
            unify_param_pattern(&sig.ret, exp, &mut type_slots, &mut const_slots, mode);
        }

        // Step C: left-to-right argument checking with partial substitution.
        let mut checked_args: Vec<(Ty, Ty, Span, Mode)> = Vec::with_capacity(args.len());
        for (p, a) in explicit_params.iter().zip(args.iter()) {
            let arg_mode = if p.is_ghost { Mode::Spec } else { mode };
            let exp_arg = partial_subst(&p.ty, &type_slots, &const_slots);
            let arg_ty = self.check_expr(a, arg_mode, exp_arg.as_ref(), Some(&mut call_loans));
            if has_generics {
                unify_param_pattern(&p.ty, &arg_ty, &mut type_slots, &mut const_slots, arg_mode);
            }
            checked_args.push((p.ty.clone(), arg_ty, a.span(), arg_mode));
        }
        for extra in args.iter().skip(explicit_params.len()) {
            let _ = self.check_expr(extra, mode, None, Some(&mut call_loans));
        }

        // Step D: finalize generic args & check receiver + argument compatibility.
        let is_runtime = sig.kind != FnKind::Spec;
        let (final_targs, final_cargs) = self.finalize_generic_args(
            &sig.type_params,
            &sig.const_params,
            type_slots,
            const_slots,
            mode,
            is_runtime,
            &fn_name,
            span,
        );
        if let Some(self_param) = sig.params.first() {
            let expected_self = self_param.ty.subst(&final_targs, &final_cargs);
            self.expect_compatible(&expected_self, &actual_recv_ty, receiver.span(), mode);
        }
        for (p_ty, arg_ty, arg_span, arg_mode) in checked_args {
            let expected_ty = p_ty.subst(&final_targs, &final_cargs);
            self.expect_compatible(&expected_ty, &arg_ty, arg_span, arg_mode);
        }

        self.expr_defs.insert(expr_id, DefId::Fn(im.fn_id));
        if !final_targs.is_empty() {
            self.expr_type_args.insert(expr_id, final_targs.clone());
        }
        if !final_cargs.is_empty() {
            self.expr_const_args.insert(expr_id, final_cargs.clone());
        }

        self.release_loans(&call_loans);
        sig.ret.subst(&final_targs, &final_cargs)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_trait_method_call_on_receiver(
        &mut self,
        expr_id: ExprId,
        receiver: &Expr,
        inspected_recv_ty: Ty,
        already_checked: bool,
        trait_id: TraitId,
        method_idx: u32,
        generics: &[GenericArg],
        args: &[Expr],
        span: Span,
        mode: Mode,
    ) -> Ty {
        let tm = self.symbols.traits[trait_id.0 as usize].methods[method_idx as usize].clone();
        let m_name = self.interner.resolve(tm.name).to_string();
        let fn_name = format!(
            "{}::{}",
            self.symbols.trait_display_name(trait_id, self.interner),
            m_name
        );
        self.check_trait_method_call_modal_and_unsafe(&tm, &fn_name, tm.span, span, mode);

        let has_non_lt = generics
            .iter()
            .any(|ga| !matches!(ga, GenericArg::Lifetime { .. }));
        if has_non_lt {
            self.diags.push(
                Diagnostic::error(
                    format!("trait method `{m_name}` takes 0 generic arguments"),
                    span,
                )
                .with_code("E0310"),
            );
        }

        let recv_kind = tm
            .receiver
            .expect("lookup_trait_method_for_receiver requires receiver");
        let mut call_loans = Vec::new();
        let actual_recv_ty = self.check_method_receiver(
            receiver,
            &inspected_recv_ty,
            already_checked,
            recv_kind,
            span,
            mode,
            &mut call_loans,
        );

        let raw_base_ty = match &actual_recv_ty {
            Ty::Ref { inner, .. } => inner.as_ref().clone(),
            other => other.clone(),
        };
        let self_ty = if raw_base_ty == Ty::IntVar {
            if mode == Mode::Exec {
                Ty::Int(Signedness::Signed, IntWidth::B64)
            } else {
                Ty::MathInt
            }
        } else {
            raw_base_ty
        };

        let explicit_params = if tm.params.is_empty() {
            &[][..]
        } else {
            &tm.params[1..]
        };
        if args.len() != explicit_params.len() {
            self.diags.push(
                Diagnostic::error(
                    format!(
                        "method `{m_name}` expects {} argument(s), found {}",
                        explicit_params.len(),
                        args.len()
                    ),
                    span,
                )
                .with_code("E0312"),
            );
        }

        let subst_self = [self_ty.clone()];
        if let Some(self_param) = tm.params.first() {
            let expected_self = self_param.ty.subst(&subst_self, &[]);
            self.expect_compatible(&expected_self, &actual_recv_ty, receiver.span(), mode);
        }
        for (p, a) in explicit_params.iter().zip(args.iter()) {
            let arg_mode = if p.is_ghost { Mode::Spec } else { mode };
            let expected_ty = p.ty.subst(&subst_self, &[]);
            let arg_ty = self.check_expr(a, arg_mode, Some(&expected_ty), Some(&mut call_loans));
            self.expect_compatible(&expected_ty, &arg_ty, a.span(), arg_mode);
        }
        for extra in args.iter().skip(explicit_params.len()) {
            let _ = self.check_expr(extra, mode, None, Some(&mut call_loans));
        }

        self.expr_defs
            .insert(expr_id, DefId::TraitMethod(trait_id, method_idx));
        self.expr_type_args.insert(expr_id, subst_self.to_vec());

        self.release_loans(&call_loans);
        tm.ret.subst(&subst_self, &[])
    }

    #[allow(clippy::too_many_arguments)]
    fn check_method_receiver(
        &mut self,
        receiver: &Expr,
        inspected_ty: &Ty,
        already_checked: bool,
        recv_kind: SelfReceiver,
        call_span: Span,
        mode: Mode,
        call_loans: &mut Vec<ActiveLoan>,
    ) -> Ty {
        match recv_kind {
            SelfReceiver::Ref { is_mut: false, .. } => {
                if already_checked {
                    return match inspected_ty {
                        Ty::Ref { inner, .. } => Ty::Ref {
                            is_mut: false,
                            inner: inner.clone(),
                        },
                        other => Ty::Ref {
                            is_mut: false,
                            inner: Box::new(other.clone()),
                        },
                    };
                }
                if let Ty::Ref { inner, .. } = inspected_ty {
                    // Receiver is already `&T` or `&mut T`: reborrow immutably without moving.
                    if let Some(local_id) = self.direct_local(receiver) {
                        let rty = self.read_ref_without_moving(
                            local_id,
                            receiver.id(),
                            receiver.span(),
                            mode,
                        );
                        if rty == Ty::Error {
                            return Ty::Error;
                        }
                        if mode == Mode::Exec {
                            match self.perms[local_id.0 as usize] {
                                PermState::Owned => {
                                    self.perms[local_id.0 as usize] = PermState::SharedLoan {
                                        count: 1,
                                        loaned_at: call_span,
                                    };
                                    call_loans.push(ActiveLoan {
                                        target: local_id,
                                        is_mut: false,
                                    });
                                }
                                PermState::SharedLoan { count, loaned_at } => {
                                    self.perms[local_id.0 as usize] = PermState::SharedLoan {
                                        count: count + 1,
                                        loaned_at,
                                    };
                                    call_loans.push(ActiveLoan {
                                        target: local_id,
                                        is_mut: false,
                                    });
                                }
                                _ => {}
                            }
                        }
                        return Ty::Ref {
                            is_mut: false,
                            inner: inner.clone(),
                        };
                    }
                    let rty = self.check_expr(receiver, mode, None, Some(call_loans));
                    match rty {
                        Ty::Ref { inner, .. } => Ty::Ref {
                            is_mut: false,
                            inner,
                        },
                        Ty::Error => Ty::Error,
                        other => Ty::Ref {
                            is_mut: false,
                            inner: Box::new(other),
                        },
                    }
                } else {
                    // Auto-ref `&receiver`.
                    self.check_unary(
                        UnaryOp::Ref,
                        receiver,
                        receiver.span(),
                        mode,
                        None,
                        call_loans,
                    )
                }
            }

            SelfReceiver::Ref { is_mut: true, .. } => {
                if mode != Mode::Exec {
                    if !already_checked {
                        let _ = self.check_expr(receiver, mode, None, None);
                    }
                    self.diags.push(
                        Diagnostic::error(
                            "cannot call `&mut self` method in `Spec` or `Proof` mode",
                            call_span,
                        )
                        .with_code("E0303"),
                    );
                    return Ty::Error;
                }
                if already_checked {
                    return match inspected_ty {
                        Ty::Ref { is_mut: false, .. } => {
                            self.diags.push(
                                Diagnostic::error(
                                    "cannot call `&mut self` method on immutable `&` reference",
                                    call_span,
                                )
                                .with_code("E0402"),
                            );
                            Ty::Error
                        }
                        Ty::Ref {
                            is_mut: true,
                            inner,
                        } => Ty::Ref {
                            is_mut: true,
                            inner: inner.clone(),
                        },
                        other => Ty::Ref {
                            is_mut: true,
                            inner: Box::new(other.clone()),
                        },
                    };
                }
                match inspected_ty {
                    Ty::Ref { is_mut: false, .. } => {
                        if let Some(local_id) = self.direct_local(receiver) {
                            let _ = self.read_ref_without_moving(
                                local_id,
                                receiver.id(),
                                receiver.span(),
                                mode,
                            );
                        } else {
                            let _ = self.check_expr(receiver, mode, None, None);
                        }
                        self.diags.push(
                            Diagnostic::error(
                                "cannot call `&mut self` method on immutable `&` reference",
                                call_span,
                            )
                            .with_code("E0402"),
                        );
                        Ty::Error
                    }
                    Ty::Ref {
                        is_mut: true,
                        inner,
                    } => {
                        // Auto-reborrow `&mut *receiver` without requiring `receiver` binding itself to be `mut`.
                        if let Some(local_id) = self.direct_local(receiver) {
                            let rty = self.read_ref_without_moving(
                                local_id,
                                receiver.id(),
                                receiver.span(),
                                mode,
                            );
                            if rty == Ty::Error {
                                return Ty::Error;
                            }
                            match self.perms[local_id.0 as usize] {
                                PermState::Owned => {
                                    self.perms[local_id.0 as usize] = PermState::MutLoan {
                                        loaned_at: call_span,
                                    };
                                    call_loans.push(ActiveLoan {
                                        target: local_id,
                                        is_mut: true,
                                    });
                                }
                                PermState::SharedLoan { loaned_at, .. } => {
                                    self.diags.push(
                                        Diagnostic::error(
                                            "cannot mutably borrow while an immutable borrow is active",
                                            call_span,
                                        )
                                        .with_code("E0403")
                                        .with_label(loaned_at, "immutable borrow occurs here"),
                                    );
                                    return Ty::Error;
                                }
                                PermState::MutLoan { .. } | PermState::Moved { .. } => {
                                    return Ty::Error;
                                }
                            }
                            return Ty::Ref {
                                is_mut: true,
                                inner: inner.clone(),
                            };
                        }
                        if let Some(root_id) = self.place_root_local(receiver) {
                            match self.perms[root_id.0 as usize] {
                                PermState::Owned => {}
                                PermState::SharedLoan { loaned_at, .. } => {
                                    self.diags.push(
                                        Diagnostic::error(
                                            "cannot mutably borrow while an immutable borrow is active",
                                            call_span,
                                        )
                                        .with_code("E0403")
                                        .with_label(loaned_at, "immutable borrow occurs here"),
                                    );
                                    return Ty::Error;
                                }
                                PermState::MutLoan { loaned_at } => {
                                    self.diags.push(
                                        Diagnostic::error(
                                            "cannot borrow variable while an exclusive `&mut` borrow is active",
                                            call_span,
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
                                        Diagnostic::error("cannot borrow moved value", call_span)
                                            .with_code("E0401")
                                            .with_label(moved_at, "value moved here"),
                                    );
                                    return Ty::Error;
                                }
                            }
                            let saved_perm = self.perms[root_id.0 as usize];
                            let rty = self.check_expr(receiver, mode, None, Some(call_loans));
                            self.perms[root_id.0 as usize] = saved_perm;
                            if rty == Ty::Error {
                                return Ty::Error;
                            }
                            self.perms[root_id.0 as usize] = PermState::MutLoan {
                                loaned_at: call_span,
                            };
                            call_loans.push(ActiveLoan {
                                target: root_id,
                                is_mut: true,
                            });
                            return Ty::Ref {
                                is_mut: true,
                                inner: inner.clone(),
                            };
                        }
                        let rty = self.check_expr(receiver, mode, None, Some(call_loans));
                        match rty {
                            Ty::Ref {
                                is_mut: true,
                                inner,
                            } => Ty::Ref {
                                is_mut: true,
                                inner,
                            },
                            Ty::Error => Ty::Error,
                            _ => Ty::Error,
                        }
                    }
                    _ => {
                        // Auto-mut-ref `&mut receiver`.
                        self.check_unary(
                            UnaryOp::RefMut,
                            receiver,
                            receiver.span(),
                            mode,
                            None,
                            call_loans,
                        )
                    }
                }
            }

            SelfReceiver::Value { .. } => {
                if already_checked {
                    return match inspected_ty {
                        Ty::Ref { inner, .. } => {
                            if mode == Mode::Exec && !self.is_copy(inner) {
                                self.diags.push(
                                    Diagnostic::error(
                                        format!(
                                            "cannot move out of reference to call by-value `self` method on non-Copy type `{}`",
                                            self.ty_name(inner)
                                        ),
                                        call_span,
                                    )
                                    .with_code("E0401"),
                                );
                                return Ty::Error;
                            }
                            inner.as_ref().clone()
                        }
                        other => other.clone(),
                    };
                }
                if let Ty::Ref { inner, .. } = inspected_ty {
                    // Auto-deref `*receiver` for by-value `self` (only allowed for `Copy` types in `Exec`).
                    let rty = if let Some(local_id) = self.direct_local(receiver) {
                        self.read_ref_without_moving(local_id, receiver.id(), receiver.span(), mode)
                    } else {
                        self.check_expr(receiver, mode, None, Some(call_loans))
                    };
                    if rty == Ty::Error {
                        return Ty::Error;
                    }
                    if mode == Mode::Exec && !self.is_copy(inner) {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "cannot move out of reference to call by-value `self` method on non-Copy type `{}`",
                                    self.ty_name(inner)
                                ),
                                call_span,
                            )
                            .with_code("E0401"),
                        );
                        return Ty::Error;
                    }
                    inner.as_ref().clone()
                } else {
                    self.check_expr(receiver, mode, None, Some(call_loans))
                }
            }
        }
    }
}
