use diagnostics::{Diagnostic, Span};
use lexer::IntSuffix;
use parser::{BinOp, Expr, GenericArg, TypeExpr, UnaryOp};

use crate::symbols::{DefId, ResolvedPath, TypeParamDef, resolve_generic_args, strip_int_suffix};
use crate::ty::{IntWidth, Mode, Signedness, Ty};

use super::Checker;

impl<'a> Checker<'a> {
    pub(super) fn seed_explicit_type_args(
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

    pub(super) fn finalize_type_args(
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

pub(super) fn refine_int_vars(existing: &Ty, concrete: &Ty) -> Option<Ty> {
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

pub(super) fn unify_param_pattern(
    pattern: &Ty,
    concrete: &Ty,
    slots: &mut [Option<Ty>],
    mode: Mode,
) {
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
pub(super) fn partial_subst(ty: &Ty, slots: &[Option<Ty>]) -> Option<Ty> {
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
