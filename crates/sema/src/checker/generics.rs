use diagnostics::{Diagnostic, Span};
use lexer::{IntSuffix, Symbol};
use parser::{BinOp, Expr, GenericArg, TypeExpr, UnaryOp};

use crate::symbols::{
    ConstParamDef, DefId, GenericParamKind, ResolvedPath, TypeParamDef, peek_const_usize,
    peek_const_usize_path, resolve_generic_args_for,
};
use crate::ty::{ConstVal, IntWidth, Mode, Signedness, Ty};

use super::Checker;

pub(super) fn const_vals_compatible(a: ConstVal, b: ConstVal) -> bool {
    a == b || a == ConstVal::Error || b == ConstVal::Error
}

impl<'a> Checker<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn seed_explicit_generic_args(
        &mut self,
        type_params: &[TypeParamDef],
        const_params: &[ConstParamDef],
        param_order: &[GenericParamKind],
        generics: &[GenericArg],
        preset_args: Option<(Vec<Ty>, Vec<ConstVal>)>,
        item_name: &str,
        span: Span,
    ) -> (Vec<Option<Ty>>, Vec<Option<ConstVal>>) {
        let mut type_slots: Vec<Option<Ty>> = vec![None; type_params.len()];
        let mut const_slots: Vec<Option<ConstVal>> = vec![None; const_params.len()];
        let has_non_lt = generics
            .iter()
            .any(|ga| !matches!(ga, GenericArg::Lifetime { .. }));

        if let Some((preset_t, preset_c)) = preset_args {
            for (slot, ty) in type_slots.iter_mut().zip(preset_t) {
                *slot = Some(ty);
            }
            for (slot, cv) in const_slots.iter_mut().zip(preset_c) {
                *slot = Some(cv);
            }
            if has_non_lt {
                self.diags.push(
                    Diagnostic::error(
                        format!(
                            "`{item_name}` already has fixed generic arguments from type alias or `Self`"
                        ),
                        span,
                    )
                    .with_code("E0310"),
                );
            }
            return (type_slots, const_slots);
        }
        if !has_non_lt {
            return (type_slots, const_slots);
        }
        let (explicit_t, explicit_c, ok) = resolve_generic_args_for(
            generics,
            param_order,
            type_params.len(),
            const_params.len(),
            item_name,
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
            for (slot, ty) in type_slots.iter_mut().zip(explicit_t) {
                *slot = Some(ty);
            }
            for (slot, cv) in const_slots.iter_mut().zip(explicit_c) {
                *slot = Some(cv);
            }
        } else {
            type_slots.fill(Some(Ty::Error));
            const_slots.fill(Some(ConstVal::Error));
        }
        (type_slots, const_slots)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn finalize_generic_args(
        &mut self,
        type_params: &[TypeParamDef],
        const_params: &[ConstParamDef],
        type_slots: Vec<Option<Ty>>,
        const_slots: Vec<Option<ConstVal>>,
        mode: Mode,
        is_runtime_item: bool,
        item_name: &str,
        span: Span,
    ) -> (Vec<Ty>, Vec<ConstVal>) {
        let default_int = if mode == Mode::Exec {
            Ty::Int(Signedness::Signed, IntWidth::B64)
        } else {
            Ty::MathInt
        };
        let mut final_type_args = Vec::with_capacity(type_params.len());
        for (tp, slot) in type_params.iter().zip(type_slots) {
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
                for &bound_tid in &tp.bounds {
                    if self
                        .symbols
                        .resolve_trait_impl_in_bounds(&ty, bound_tid, &self.active_type_params)
                        .is_none()
                    {
                        self.diags.push(
                            Diagnostic::error(
                                format!(
                                    "type argument `{}` does not satisfy trait bound `{}` on type parameter `{}` of `{item_name}`",
                                    self.ty_name(&ty),
                                    self.symbols.trait_display_name(bound_tid, self.interner),
                                    self.interner.resolve(tp.name),
                                ),
                                span,
                            )
                            .with_code("E0405"),
                        );
                    }
                }
            }
            final_type_args.push(ty);
        }

        let mut final_const_args = Vec::with_capacity(const_params.len());
        for (cp, slot) in const_params.iter().zip(const_slots) {
            let cv = match slot {
                Some(v) => v,
                None => {
                    self.diags.push(
                        Diagnostic::error(
                            format!(
                                "cannot infer const argument for `{}` on `{item_name}`; specify it with `::<...>`",
                                self.interner.resolve(cp.name)
                            ),
                            span,
                        )
                        .with_code("E0310"),
                    );
                    ConstVal::Error
                }
            };
            final_const_args.push(cv);
        }

        (final_type_args, final_const_args)
    }

    pub(super) fn peek_self_path(&self, segments: &[Symbol]) -> Option<ResolvedPath> {
        if segments.len() != 2 || !self.is_self_type_sym(segments[0]) {
            return None;
        }
        let next_sym = segments[1];
        let self_ty = self.active_self_ty.as_ref()?;
        match self_ty {
            Ty::Struct(sid, _, _) => {
                let sdef = self.symbols.structs.get(sid.0 as usize)?;
                if let Some(m) = sdef.inherent_methods.iter().find(|m| m.name == next_sym) {
                    if !self
                        .symbols
                        .is_visible(m.vis, m.impl_module, self.current_module)
                    {
                        return None;
                    }
                    return Some(ResolvedPath::InherentFn {
                        fn_id: m.fn_id,
                        def_span: m.span,
                        preset_target_ty: Some(self_ty.clone()),
                    });
                }
            }
            Ty::Enum(eid, targs, cargs) => {
                let edef = self.symbols.enums.get(eid.0 as usize)?;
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
                        return None;
                    }
                    return Some(ResolvedPath::InherentFn {
                        fn_id: m.fn_id,
                        def_span: m.span,
                        preset_target_ty: Some(self_ty.clone()),
                    });
                }
            }
            _ => {}
        }
        if let Some(tid) = self.active_impl_trait
            && let Some(tdef) = self.symbols.traits.get(tid.0 as usize)
            && let Some((midx, m)) = tdef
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
        None
    }

    /// Read-only best-effort type peek for bidirectional generic inference Step A.
    /// Never emits diagnostics, mutates permissions, or creates locals.
    pub(super) fn peek_arg_ty(&self, expr: &Expr, mode: Mode) -> Option<Ty> {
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
            Expr::ByteStringLit { span, .. } => {
                let len =
                    lexer::decode_byte_string_lit(self.sources.slice_span(*span)).len() as u64;
                Some(Ty::Ref {
                    is_mut: false,
                    inner: Box::new(Ty::Array(
                        Box::new(Ty::Int(Signedness::Unsigned, IntWidth::B8)),
                        ConstVal::Value(len),
                    )),
                })
            }
            Expr::Unit { .. } => Some(Ty::Unit),
            Expr::Result { .. } => self.result_ty.clone(),
            Expr::Old { expr: inner, .. } => self.peek_arg_ty(inner, Mode::Spec),
            Expr::View { expr: inner, .. } => self.peek_arg_ty(inner, mode).map(|t| t.view_sort()),
            Expr::Path {
                segments, generics, ..
            } => {
                if segments.len() == 1 {
                    if let Some(lid) = self.lookup_local(segments[0]) {
                        return Some(self.locals[lid.0 as usize].ty.clone());
                    }
                    if self
                        .active_const_params
                        .iter()
                        .any(|cp| cp.name == segments[0])
                    {
                        return Some(Ty::usize());
                    }
                }
                // Check type-parameter trait method call `T::method(...)`
                if segments.len() == 2 && !self.is_self_type_sym(segments[0]) {
                    let skip_index_0 =
                        matches!(self.active_self_ty, Some(Ty::Param { index: 0, .. }));
                    if let Some((tp_idx, tp)) = self
                        .active_type_params
                        .iter()
                        .enumerate()
                        .find(|(idx, tp)| !(*idx == 0 && skip_index_0) && tp.name == segments[0])
                    {
                        let mut found = None;
                        let mut count = 0usize;
                        for &tid in &tp.bounds {
                            if let Some((midx, _)) = self.symbols.traits[tid.0 as usize]
                                .methods
                                .iter()
                                .enumerate()
                                .find(|(_, m)| m.name == segments[1])
                            {
                                found = Some((tid, midx));
                                count += 1;
                            }
                        }
                        if count == 1
                            && let Some((tid, midx)) = found
                        {
                            let tm = &self.symbols.traits[tid.0 as usize].methods[midx];
                            let self_ty = Ty::Param {
                                index: tp_idx as u32,
                                name: tp.name,
                            };
                            return Some(tm.ret.subst(&[self_ty], &[]));
                        }
                        return None;
                    }
                }
                let is_self_path = segments.len() >= 2 && self.is_self_type_sym(segments[0]);
                let resolved = if is_self_path {
                    self.peek_self_path(segments)?
                } else {
                    self.symbols
                        .peek_path_in_mod(segments, self.current_module)?
                };
                match resolved {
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
                        if let Some((pt, pc)) = preset {
                            return Some(Ty::Enum(eid, pt, pc));
                        }
                        if edef.type_params.is_empty() && edef.const_params.is_empty() {
                            return Some(Ty::Enum(eid, Vec::new(), Vec::new()));
                        }
                        let (et, ec) = self.peek_generic_args_for(
                            generics,
                            &edef.param_order,
                            edef.type_params.len(),
                            edef.const_params.len(),
                        )?;
                        Some(Ty::Enum(eid, et, ec))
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
                Some(Ty::Array(
                    Box::new(best?),
                    ConstVal::Value(elems.len() as u64),
                ))
            }
            Expr::ArrayRepeat { value, count, .. } => {
                let v = self.peek_arg_ty(value, mode)?;
                let len = peek_const_usize(
                    count,
                    &self.symbols,
                    self.current_module,
                    &self.active_const_params,
                    self.sources,
                )?;
                Some(Ty::Array(Box::new(v), len))
            }
            Expr::StructLit {
                segments,
                generics,
                fields,
                ..
            } => {
                let (sid, preset) = if segments.len() == 1 && self.is_self_type_sym(segments[0]) {
                    match self.active_self_ty.as_ref()? {
                        Ty::Struct(sid, targs, cargs) => {
                            (*sid, Some((targs.clone(), cargs.clone())))
                        }
                        _ => return None,
                    }
                } else {
                    match self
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
                                Ty::Struct(sid, targs, cargs) => {
                                    let p = if alias.type_params.is_empty()
                                        && alias.const_params.is_empty()
                                        && (!targs.is_empty() || !cargs.is_empty())
                                    {
                                        Some((targs.clone(), cargs.clone()))
                                    } else {
                                        None
                                    };
                                    (*sid, p)
                                }
                                _ => return None,
                            }
                        }
                        _ => return None,
                    }
                };
                let sdef = &self.symbols.structs[sid.0 as usize];
                if let Some((pt, pc)) = preset {
                    return Some(Ty::Struct(sid, pt, pc));
                }
                if sdef.type_params.is_empty() && sdef.const_params.is_empty() {
                    return Some(Ty::Struct(sid, Vec::new(), Vec::new()));
                }
                if !generics.is_empty()
                    && let Some((et, ec)) = self.peek_generic_args_for(
                        generics,
                        &sdef.param_order,
                        sdef.type_params.len(),
                        sdef.const_params.len(),
                    )
                {
                    return Some(Ty::Struct(sid, et, ec));
                }
                let mut tslots = vec![None; sdef.type_params.len()];
                let mut cslots = vec![None; sdef.const_params.len()];
                for f in fields {
                    if let Some(def_f) = sdef.fields.iter().find(|df| df.name == f.name)
                        && let Some(pt) = self.peek_arg_ty(&f.value, mode)
                    {
                        unify_param_pattern(&def_f.ty, &pt, &mut tslots, &mut cslots, mode);
                    }
                }
                let resolved_t: Option<Vec<Ty>> = tslots.into_iter().collect();
                let resolved_c: Option<Vec<ConstVal>> = cslots.into_iter().collect();
                Some(Ty::Struct(sid, resolved_t?, resolved_c?))
            }
            Expr::Call { callee, args, .. } => {
                let Expr::Path {
                    segments, generics, ..
                } = callee.as_ref()
                else {
                    return None;
                };
                // Check type-parameter trait method call `T::method(...)`
                if segments.len() == 2 && !self.is_self_type_sym(segments[0]) {
                    let skip_index_0 =
                        matches!(self.active_self_ty, Some(Ty::Param { index: 0, .. }));
                    if let Some((tp_idx, tp)) = self
                        .active_type_params
                        .iter()
                        .enumerate()
                        .find(|(idx, tp)| !(*idx == 0 && skip_index_0) && tp.name == segments[0])
                    {
                        let mut found = None;
                        let mut count = 0usize;
                        for &tid in &tp.bounds {
                            if let Some((midx, _)) = self.symbols.traits[tid.0 as usize]
                                .methods
                                .iter()
                                .enumerate()
                                .find(|(_, m)| m.name == segments[1])
                            {
                                found = Some((tid, midx));
                                count += 1;
                            }
                        }
                        if count == 1
                            && let Some((tid, midx)) = found
                        {
                            let tm = &self.symbols.traits[tid.0 as usize].methods[midx];
                            let self_ty = Ty::Param {
                                index: tp_idx as u32,
                                name: tp.name,
                            };
                            return Some(tm.ret.subst(&[self_ty], &[]));
                        }
                        return None;
                    }
                }
                let is_self_path = segments.len() >= 2 && self.is_self_type_sym(segments[0]);
                let resolved = if is_self_path {
                    self.peek_self_path(segments)?
                } else {
                    self.symbols
                        .peek_path_in_mod(segments, self.current_module)?
                };
                match resolved {
                    ResolvedPath::Variant {
                        enum_id: eid,
                        variant_idx: v_idx,
                        preset_args: preset,
                    } => {
                        let edef = &self.symbols.enums[eid.0 as usize];
                        if let Some((pt, pc)) = preset {
                            return Some(Ty::Enum(eid, pt, pc));
                        }
                        if edef.type_params.is_empty() && edef.const_params.is_empty() {
                            return Some(Ty::Enum(eid, Vec::new(), Vec::new()));
                        }
                        if !generics.is_empty()
                            && let Some((et, ec)) = self.peek_generic_args_for(
                                generics,
                                &edef.param_order,
                                edef.type_params.len(),
                                edef.const_params.len(),
                            )
                        {
                            return Some(Ty::Enum(eid, et, ec));
                        }
                        let vdef = &edef.variants[v_idx as usize];
                        let mut tslots = vec![None; edef.type_params.len()];
                        let mut cslots = vec![None; edef.const_params.len()];
                        for (fty, a) in vdef.fields.iter().zip(args.iter()) {
                            if let Some(pt) = self.peek_arg_ty(a, mode) {
                                unify_param_pattern(fty, &pt, &mut tslots, &mut cslots, mode);
                            }
                        }
                        let resolved_t: Option<Vec<Ty>> = tslots.into_iter().collect();
                        let resolved_c: Option<Vec<ConstVal>> = cslots.into_iter().collect();
                        Some(Ty::Enum(eid, resolved_t?, resolved_c?))
                    }
                    ResolvedPath::Item {
                        def: DefId::ExternFn(efid),
                        ..
                    } => Some(self.symbols.extern_fns[efid.0 as usize].ret.clone()),
                    ResolvedPath::Item {
                        def: DefId::Fn(fid),
                        ..
                    } => {
                        let sig = &self.symbols.fns[fid.0 as usize];
                        if sig.type_params.is_empty() && sig.const_params.is_empty() {
                            return Some(sig.ret.clone());
                        }
                        if !generics.is_empty()
                            && let Some((et, ec)) = self.peek_generic_args_for(
                                generics,
                                &sig.param_order,
                                sig.type_params.len(),
                                sig.const_params.len(),
                            )
                        {
                            return Some(sig.ret.subst(&et, &ec));
                        }
                        let mut tslots = vec![None; sig.type_params.len()];
                        let mut cslots = vec![None; sig.const_params.len()];
                        for (p, a) in sig.params.iter().zip(args.iter()) {
                            let amode = if p.is_ghost { Mode::Spec } else { mode };
                            if let Some(pt) = self.peek_arg_ty(a, amode) {
                                unify_param_pattern(&p.ty, &pt, &mut tslots, &mut cslots, amode);
                            }
                        }
                        partial_subst(&sig.ret, &tslots, &cslots)
                    }
                    ResolvedPath::InherentFn {
                        fn_id: fid,
                        preset_target_ty,
                        ..
                    } => {
                        let sig = &self.symbols.fns[fid.0 as usize];
                        let mut tslots = vec![None; sig.type_params.len()];
                        let mut cslots = vec![None; sig.const_params.len()];
                        if let (Some(self_pat), Some(preset_ty)) =
                            (sig.self_ty.as_ref(), preset_target_ty.as_ref())
                        {
                            unify_param_pattern(
                                self_pat,
                                preset_ty,
                                &mut tslots,
                                &mut cslots,
                                mode,
                            );
                        }
                        if !generics.is_empty()
                            && let Some((et, ec)) = self.peek_generic_args_for(
                                generics,
                                &sig.param_order,
                                sig.type_params.len(),
                                sig.const_params.len(),
                            )
                        {
                            return Some(sig.ret.subst(&et, &ec));
                        }
                        for (p, a) in sig.params.iter().zip(args.iter()) {
                            let amode = if p.is_ghost { Mode::Spec } else { mode };
                            if let Some(pt) = self.peek_arg_ty(a, amode) {
                                unify_param_pattern(&p.ty, &pt, &mut tslots, &mut cslots, amode);
                            }
                        }
                        partial_subst(&sig.ret, &tslots, &cslots)
                    }
                    ResolvedPath::TraitMethod {
                        trait_id,
                        method_idx,
                        ..
                    } => {
                        let tm =
                            &self.symbols.traits[trait_id.0 as usize].methods[method_idx as usize];
                        if is_self_path {
                            let self_ty = self.active_self_ty.as_ref()?;
                            return Some(tm.ret.subst(std::slice::from_ref(self_ty), &[]));
                        }
                        let mut tslots: Vec<Option<Ty>> = vec![None];
                        let mut cslots: Vec<Option<ConstVal>> = Vec::new();
                        if !generics.is_empty()
                            && let Some((et, _)) = self.peek_generic_args_for(
                                generics,
                                &[GenericParamKind::Type(0)],
                                1,
                                0,
                            )
                        {
                            return Some(tm.ret.subst(&et, &[]));
                        }
                        for (p, a) in tm.params.iter().zip(args.iter()) {
                            let amode = if p.is_ghost { Mode::Spec } else { mode };
                            if let Some(pt) = self.peek_arg_ty(a, amode) {
                                unify_param_pattern(&p.ty, &pt, &mut tslots, &mut cslots, amode);
                            }
                        }
                        partial_subst(&tm.ret, &tslots, &cslots)
                    }
                    _ => None,
                }
            }
            Expr::MethodCall {
                receiver,
                method,
                generics,
                args,
                ..
            } => {
                let recv_ty = self.peek_arg_ty(receiver, mode)?;
                let base_ty = match &recv_ty {
                    Ty::Ref { inner, .. } => inner.as_ref(),
                    other => other,
                };
                let method_def = match base_ty {
                    Ty::Struct(sid, _, _) => self.symbols.structs[sid.0 as usize]
                        .inherent_methods
                        .iter()
                        .find(|m| m.name == *method),
                    Ty::StructView(sid, _, _) if mode.is_erased() => self.symbols.structs
                        [sid.0 as usize]
                        .inherent_methods
                        .iter()
                        .find(|m| m.name == *method),
                    Ty::Enum(eid, _, _) => self.symbols.enums[eid.0 as usize]
                        .inherent_methods
                        .iter()
                        .find(|m| m.name == *method),
                    Ty::EnumView(eid, _, _) if mode.is_erased() => self.symbols.enums
                        [eid.0 as usize]
                        .inherent_methods
                        .iter()
                        .find(|m| m.name == *method),
                    _ => None,
                };
                if let Some(im) = method_def {
                    let sig = &self.symbols.fns[im.fn_id.0 as usize];
                    let mut tslots = vec![None; sig.type_params.len()];
                    let mut cslots = vec![None; sig.const_params.len()];
                    unify_param_pattern(
                        &im.impl_target_ty,
                        base_ty,
                        &mut tslots,
                        &mut cslots,
                        mode,
                    );
                    if !generics.is_empty() {
                        let m_order: Vec<GenericParamKind> = sig
                            .param_order
                            .iter()
                            .filter_map(|&k| match k {
                                GenericParamKind::Type(i)
                                    if (i as usize) >= im.impl_type_param_count =>
                                {
                                    Some(GenericParamKind::Type(
                                        i - im.impl_type_param_count as u32,
                                    ))
                                }
                                GenericParamKind::Const(j)
                                    if (j as usize) >= im.impl_const_param_count =>
                                {
                                    Some(GenericParamKind::Const(
                                        j - im.impl_const_param_count as u32,
                                    ))
                                }
                                _ => None,
                            })
                            .collect();
                        let m_tp_count = sig.type_params.len() - im.impl_type_param_count;
                        let m_cp_count = sig.const_params.len() - im.impl_const_param_count;
                        if let Some((mt, mc)) =
                            self.peek_generic_args_for(generics, &m_order, m_tp_count, m_cp_count)
                        {
                            for (i, t) in mt.into_iter().enumerate() {
                                tslots[im.impl_type_param_count + i] = Some(t);
                            }
                            for (j, c) in mc.into_iter().enumerate() {
                                cslots[im.impl_const_param_count + j] = Some(c);
                            }
                        }
                    }
                    for (p, a) in sig.params.iter().skip(1).zip(args.iter()) {
                        let amode = if p.is_ghost { Mode::Spec } else { mode };
                        if let Some(pt) = self.peek_arg_ty(a, amode) {
                            unify_param_pattern(&p.ty, &pt, &mut tslots, &mut cslots, amode);
                        }
                    }
                    return partial_subst(&sig.ret, &tslots, &cslots);
                }
                // Built-in methods
                match self.interner.resolve(*method) {
                    "len" => match &recv_ty {
                        Ty::Seq(_) => Some(Ty::MathInt),
                        Ty::Array(_, _) | Ty::Slice(_) => Some(Ty::usize()),
                        Ty::Ref { inner, .. }
                            if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Array(_, _)) =>
                        {
                            Some(Ty::usize())
                        }
                        _ => None,
                    },
                    "as_ptr" => match &recv_ty {
                        Ty::Array(elem, _) => Some(Ty::RawPtr {
                            is_mut: false,
                            inner: elem.clone(),
                        }),
                        Ty::Ref { inner, .. } => match inner.as_ref() {
                            Ty::Slice(elem) | Ty::Array(elem, _) => Some(Ty::RawPtr {
                                is_mut: false,
                                inner: elem.clone(),
                            }),
                            Ty::Str => Some(Ty::RawPtr {
                                is_mut: false,
                                inner: Box::new(Ty::Int(Signedness::Unsigned, IntWidth::B8)),
                            }),
                            _ => None,
                        },
                        _ => None,
                    },
                    "as_mut_ptr" => match &recv_ty {
                        Ty::Array(elem, _) => Some(Ty::RawPtr {
                            is_mut: true,
                            inner: elem.clone(),
                        }),
                        Ty::Ref {
                            is_mut: true,
                            inner,
                        } => match inner.as_ref() {
                            Ty::Slice(elem) | Ty::Array(elem, _) => Some(Ty::RawPtr {
                                is_mut: true,
                                inner: elem.clone(),
                            }),
                            _ => None,
                        },
                        _ => None,
                    },
                    "add" if matches!(recv_ty, Ty::RawPtr { .. }) => Some(recv_ty),
                    "as_nat" => Some(Ty::MathNat),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add"
                    | "saturating_sub" => Some(recv_ty),
                    "overflowing_add" | "overflowing_sub" | "overflowing_mul" => {
                        Some(Ty::Tuple(vec![recv_ty, Ty::Bool]))
                    }
                    _ => {
                        if let super::calls::TraitMethodLookup::Found(tid, midx) =
                            self.lookup_trait_method_for_receiver(base_ty, *method)
                        {
                            let tm = &self.symbols.traits[tid.0 as usize].methods[midx as usize];
                            return Some(tm.ret.subst(std::slice::from_ref(base_ty), &[]));
                        }
                        None
                    }
                }
            }
            Expr::FieldAccess { target, field, .. } => {
                let target_ty = self.peek_arg_ty(target, mode)?;
                let (is_view, inner) = match &target_ty {
                    Ty::Ref { inner, .. } => (false, inner.as_ref()),
                    Ty::StructView(_, _, _) => (true, &target_ty),
                    other => (false, other),
                };
                let (sid, args, cargs) = match inner {
                    Ty::Struct(id, args, cargs) | Ty::StructView(id, args, cargs) => {
                        (*id, args.as_slice(), cargs.as_slice())
                    }
                    _ => return None,
                };
                let f = self.symbols.structs[sid.0 as usize]
                    .fields
                    .iter()
                    .find(|f| f.name == *field)?;
                let fty = f.ty.subst(args, cargs);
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

    fn peek_generic_args_for(
        &self,
        generics: &[GenericArg],
        param_order: &[GenericParamKind],
        type_count: usize,
        const_count: usize,
    ) -> Option<(Vec<Ty>, Vec<ConstVal>)> {
        let non_lt: Vec<&GenericArg> = generics
            .iter()
            .filter(|ga| !matches!(ga, GenericArg::Lifetime { .. }))
            .collect();
        if non_lt.len() != param_order.len() {
            return None;
        }
        let mut type_args = vec![Ty::Error; type_count];
        let mut const_args = vec![ConstVal::Error; const_count];
        for (ga, &kind) in non_lt.iter().zip(param_order.iter()) {
            match (kind, ga) {
                (GenericParamKind::Type(t_idx), GenericArg::Type(t)) => {
                    type_args[t_idx as usize] = self.peek_type_expr(t)?;
                }
                (GenericParamKind::Const(c_idx), GenericArg::Const(e)) => {
                    const_args[c_idx as usize] = peek_const_usize(
                        e,
                        &self.symbols,
                        self.current_module,
                        &self.active_const_params,
                        self.sources,
                    )?;
                }
                (
                    GenericParamKind::Const(c_idx),
                    GenericArg::Type(TypeExpr::Path {
                        segments,
                        generics: inner_g,
                        ..
                    }),
                ) if inner_g.is_empty() => {
                    const_args[c_idx as usize] = peek_const_usize_path(
                        segments,
                        &self.symbols,
                        self.current_module,
                        &self.active_const_params,
                    )?;
                }
                _ => return None,
            }
        }
        Some((type_args, const_args))
    }

    fn peek_type_expr(&self, ty_expr: &TypeExpr) -> Option<Ty> {
        match ty_expr {
            TypeExpr::Primitive { prim, .. } => Some(Ty::from_prim(*prim)),
            TypeExpr::Unit { .. } => Some(Ty::Unit),
            TypeExpr::Never { .. } => Some(Ty::Never),
            TypeExpr::SelfType { .. } => self.active_self_ty.clone(),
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
                peek_const_usize(
                    len,
                    &self.symbols,
                    self.current_module,
                    &self.active_const_params,
                    self.sources,
                )?,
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
                    let skip_index_0 =
                        matches!(self.active_self_ty, Some(Ty::Param { index: 0, .. }));
                    if let Some((idx, _)) = self
                        .active_type_params
                        .iter()
                        .enumerate()
                        .find(|(idx, tp)| !(*idx == 0 && skip_index_0) && tp.name == sym)
                    {
                        return Some(Ty::Param {
                            index: idx as u32,
                            name: sym,
                        });
                    }
                }
                match self
                    .symbols
                    .peek_path_in_mod(segments, self.current_module)?
                {
                    ResolvedPath::Item {
                        def: DefId::Struct(id),
                        ..
                    } => {
                        let sdef = &self.symbols.structs[id.0 as usize];
                        let (targs, cargs) = self.peek_generic_args_for(
                            generics,
                            &sdef.param_order,
                            sdef.type_params.len(),
                            sdef.const_params.len(),
                        )?;
                        Some(Ty::Struct(id, targs, cargs))
                    }
                    ResolvedPath::Item {
                        def: DefId::Enum(id),
                        ..
                    } => {
                        let edef = &self.symbols.enums[id.0 as usize];
                        let (targs, cargs) = self.peek_generic_args_for(
                            generics,
                            &edef.param_order,
                            edef.type_params.len(),
                            edef.const_params.len(),
                        )?;
                        Some(Ty::Enum(id, targs, cargs))
                    }
                    ResolvedPath::Item {
                        def: DefId::TypeAlias(id),
                        ..
                    } => {
                        let adef = &self.symbols.type_aliases[id.0 as usize];
                        let (targs, cargs) = self.peek_generic_args_for(
                            generics,
                            &adef.param_order,
                            adef.type_params.len(),
                            adef.const_params.len(),
                        )?;
                        Some(adef.ty.subst(&targs, &cargs))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

pub(super) fn identity_params(type_params: &[TypeParamDef]) -> Vec<Ty> {
    type_params
        .iter()
        .enumerate()
        .map(|(i, tp)| Ty::Param {
            index: i as u32,
            name: tp.name,
        })
        .collect()
}

pub(super) fn identity_const_params(const_params: &[ConstParamDef]) -> Vec<ConstVal> {
    const_params
        .iter()
        .enumerate()
        .map(|(i, cp)| ConstVal::Param {
            index: i as u32,
            name: cp.name,
        })
        .collect()
}

pub(super) fn refine_int_vars(existing: &Ty, concrete: &Ty) -> Option<Ty> {
    match (existing, concrete) {
        (Ty::IntVar, c) if c.is_any_int() && *c != Ty::IntVar => Some(c.clone()),
        (Ty::Seq(e), Ty::Seq(c)) => refine_int_vars(e, c).map(|r| Ty::Seq(Box::new(r))),
        (Ty::Array(e, en), Ty::Array(c, cn)) if const_vals_compatible(*en, *cn) => {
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
        (Ty::Struct(a, aa, ac), Ty::Struct(b, ba, bc))
            if a == b
                && aa.len() == ba.len()
                && ac.len() == bc.len()
                && ac
                    .iter()
                    .zip(bc.iter())
                    .all(|(&x, &y)| const_vals_compatible(x, y)) =>
        {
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
                Some(Ty::Struct(*a, out, ac.clone()))
            } else {
                None
            }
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
                Some(Ty::Enum(*a, out, ac.clone()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn unify_const_pattern(
    pattern: ConstVal,
    concrete: ConstVal,
    const_slots: &mut [Option<ConstVal>],
) {
    if concrete == ConstVal::Error {
        return;
    }
    if let ConstVal::Param { index, .. } = pattern {
        let idx = index as usize;
        if idx < const_slots.len() && const_slots[idx].is_none() {
            const_slots[idx] = Some(concrete);
        }
    }
}

pub(super) fn unify_param_pattern(
    pattern: &Ty,
    concrete: &Ty,
    type_slots: &mut [Option<Ty>],
    const_slots: &mut [Option<ConstVal>],
    mode: Mode,
) {
    if matches!(concrete, Ty::Error | Ty::Never) {
        return;
    }
    match pattern {
        Ty::Param { index, .. } => {
            let idx = *index as usize;
            if idx < type_slots.len() {
                match &type_slots[idx] {
                    None => type_slots[idx] = Some(concrete.clone()),
                    Some(existing) => {
                        if let Some(refined) = refine_int_vars(existing, concrete) {
                            type_slots[idx] = Some(refined);
                        }
                    }
                }
            }
        }
        Ty::Ref { inner: p_in, .. } => {
            if let Ty::Ref { inner: c_in, .. } = concrete {
                if let (Ty::Slice(pe), Ty::Array(ce, _)) = (p_in.as_ref(), c_in.as_ref()) {
                    unify_param_pattern(pe, ce, type_slots, const_slots, mode);
                } else {
                    unify_param_pattern(p_in, c_in, type_slots, const_slots, mode);
                }
            }
        }
        Ty::RawPtr { inner: p_in, .. } => {
            if let Ty::RawPtr { inner: c_in, .. } = concrete {
                unify_param_pattern(p_in, c_in, type_slots, const_slots, mode);
            }
        }
        Ty::Array(pe, pn) => {
            if let Ty::Array(ce, cn) = concrete {
                unify_param_pattern(pe, ce, type_slots, const_slots, mode);
                unify_const_pattern(*pn, *cn, const_slots);
            }
        }
        Ty::Slice(pe) => match concrete {
            Ty::Slice(ce) | Ty::Array(ce, _) => {
                unify_param_pattern(pe, ce, type_slots, const_slots, mode)
            }
            _ => {}
        },
        Ty::Seq(pe) => {
            if let Ty::Seq(ce) = concrete {
                unify_param_pattern(pe, ce, type_slots, const_slots, mode);
            }
        }
        Ty::Tuple(pes) => {
            if let Ty::Tuple(ces) = concrete
                && pes.len() == ces.len()
            {
                for (p, c) in pes.iter().zip(ces.iter()) {
                    unify_param_pattern(p, c, type_slots, const_slots, mode);
                }
            }
        }
        Ty::Struct(pid, pargs, pcargs) => match concrete {
            Ty::Struct(cid, cargs, ccargs)
                if pid == cid && pargs.len() == cargs.len() && pcargs.len() == ccargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, type_slots, const_slots, mode);
                }
                for (&p, &c) in pcargs.iter().zip(ccargs.iter()) {
                    unify_const_pattern(p, c, const_slots);
                }
            }
            Ty::StructView(cid, cargs, ccargs)
                if mode.is_erased()
                    && pid == cid
                    && pargs.len() == cargs.len()
                    && pcargs.len() == ccargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, type_slots, const_slots, mode);
                }
                for (&p, &c) in pcargs.iter().zip(ccargs.iter()) {
                    unify_const_pattern(p, c, const_slots);
                }
            }
            _ => {}
        },
        Ty::StructView(pid, pargs, pcargs) => match concrete {
            Ty::StructView(cid, cargs, ccargs)
                if pid == cid && pargs.len() == cargs.len() && pcargs.len() == ccargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, type_slots, const_slots, mode);
                }
                for (&p, &c) in pcargs.iter().zip(ccargs.iter()) {
                    unify_const_pattern(p, c, const_slots);
                }
            }
            Ty::Struct(cid, cargs, ccargs)
                if mode.is_erased()
                    && pid == cid
                    && pargs.len() == cargs.len()
                    && pcargs.len() == ccargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, type_slots, const_slots, mode);
                }
                for (&p, &c) in pcargs.iter().zip(ccargs.iter()) {
                    unify_const_pattern(p, c, const_slots);
                }
            }
            _ => {}
        },
        Ty::Enum(pid, pargs, pcargs) => match concrete {
            Ty::Enum(cid, cargs, ccargs)
                if pid == cid && pargs.len() == cargs.len() && pcargs.len() == ccargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, type_slots, const_slots, mode);
                }
                for (&p, &c) in pcargs.iter().zip(ccargs.iter()) {
                    unify_const_pattern(p, c, const_slots);
                }
            }
            Ty::EnumView(cid, cargs, ccargs)
                if mode.is_erased()
                    && pid == cid
                    && pargs.len() == cargs.len()
                    && pcargs.len() == ccargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, type_slots, const_slots, mode);
                }
                for (&p, &c) in pcargs.iter().zip(ccargs.iter()) {
                    unify_const_pattern(p, c, const_slots);
                }
            }
            _ => {}
        },
        Ty::EnumView(pid, pargs, pcargs) => match concrete {
            Ty::EnumView(cid, cargs, ccargs)
                if pid == cid && pargs.len() == cargs.len() && pcargs.len() == ccargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, type_slots, const_slots, mode);
                }
                for (&p, &c) in pcargs.iter().zip(ccargs.iter()) {
                    unify_const_pattern(p, c, const_slots);
                }
            }
            Ty::Enum(cid, cargs, ccargs)
                if mode.is_erased()
                    && pid == cid
                    && pargs.len() == cargs.len()
                    && pcargs.len() == ccargs.len() =>
            {
                for (p, c) in pargs.iter().zip(cargs.iter()) {
                    unify_param_pattern(p, c, type_slots, const_slots, mode);
                }
                for (&p, &c) in pcargs.iter().zip(ccargs.iter()) {
                    unify_const_pattern(p, c, const_slots);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn partial_subst_const(cv: ConstVal, const_slots: &[Option<ConstVal>]) -> Option<ConstVal> {
    match cv {
        ConstVal::Param { index, .. } => const_slots.get(index as usize).copied().flatten(),
        other => Some(other),
    }
}

/// Substitute `ty` using `type_slots` and `const_slots` only if EVERY `Ty::Param` and
/// `ConstVal::Param` referenced inside `ty` has already been resolved to `Some(...)`,
/// preventing callee params from colliding with caller params.
pub(super) fn partial_subst(
    ty: &Ty,
    type_slots: &[Option<Ty>],
    const_slots: &[Option<ConstVal>],
) -> Option<Ty> {
    match ty {
        Ty::Param { index, .. } => type_slots.get(*index as usize).and_then(|s| s.clone()),
        Ty::Seq(e) => Some(Ty::Seq(Box::new(partial_subst(
            e,
            type_slots,
            const_slots,
        )?))),
        Ty::Array(e, n) => Some(Ty::Array(
            Box::new(partial_subst(e, type_slots, const_slots)?),
            partial_subst_const(*n, const_slots)?,
        )),
        Ty::Slice(e) => Some(Ty::Slice(Box::new(partial_subst(
            e,
            type_slots,
            const_slots,
        )?))),
        Ty::Ref { is_mut, inner } => Some(Ty::Ref {
            is_mut: *is_mut,
            inner: Box::new(partial_subst(inner, type_slots, const_slots)?),
        }),
        Ty::RawPtr { is_mut, inner } => Some(Ty::RawPtr {
            is_mut: *is_mut,
            inner: Box::new(partial_subst(inner, type_slots, const_slots)?),
        }),
        Ty::Tuple(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(partial_subst(e, type_slots, const_slots)?);
            }
            Some(Ty::Tuple(out))
        }
        Ty::Struct(id, args, cargs) => {
            let mut out_t = Vec::with_capacity(args.len());
            for a in args {
                out_t.push(partial_subst(a, type_slots, const_slots)?);
            }
            let mut out_c = Vec::with_capacity(cargs.len());
            for &c in cargs {
                out_c.push(partial_subst_const(c, const_slots)?);
            }
            Some(Ty::Struct(*id, out_t, out_c))
        }
        Ty::StructView(id, args, cargs) => {
            let mut out_t = Vec::with_capacity(args.len());
            for a in args {
                out_t.push(partial_subst(a, type_slots, const_slots)?);
            }
            let mut out_c = Vec::with_capacity(cargs.len());
            for &c in cargs {
                out_c.push(partial_subst_const(c, const_slots)?);
            }
            Some(Ty::StructView(*id, out_t, out_c))
        }
        Ty::Enum(id, args, cargs) => {
            let mut out_t = Vec::with_capacity(args.len());
            for a in args {
                out_t.push(partial_subst(a, type_slots, const_slots)?);
            }
            let mut out_c = Vec::with_capacity(cargs.len());
            for &c in cargs {
                out_c.push(partial_subst_const(c, const_slots)?);
            }
            Some(Ty::Enum(*id, out_t, out_c))
        }
        Ty::EnumView(id, args, cargs) => {
            let mut out_t = Vec::with_capacity(args.len());
            for a in args {
                out_t.push(partial_subst(a, type_slots, const_slots)?);
            }
            let mut out_c = Vec::with_capacity(cargs.len());
            for &c in cargs {
                out_c.push(partial_subst_const(c, const_slots)?);
            }
            Some(Ty::EnumView(*id, out_t, out_c))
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
        Ty::Struct(id, args, cargs) => Ty::Struct(
            *id,
            args.iter()
                .map(|a| default_int_vars(a, default_int))
                .collect(),
            cargs.clone(),
        ),
        Ty::StructView(id, args, cargs) => Ty::StructView(
            *id,
            args.iter()
                .map(|a| default_int_vars(a, default_int))
                .collect(),
            cargs.clone(),
        ),
        Ty::Enum(id, args, cargs) => Ty::Enum(
            *id,
            args.iter()
                .map(|a| default_int_vars(a, default_int))
                .collect(),
            cargs.clone(),
        ),
        Ty::EnumView(id, args, cargs) => Ty::EnumView(
            *id,
            args.iter()
                .map(|a| default_int_vars(a, default_int))
                .collect(),
            cargs.clone(),
        ),
        _ => ty.clone(),
    }
}
