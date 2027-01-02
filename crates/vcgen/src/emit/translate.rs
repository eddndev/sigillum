use std::collections::HashMap;

use lexer::Symbol;
use parser::{
    BinOp, Block, ElseBranch, Expr, ExprId, FnKind, GenericArg, MatchArm, Pattern, QuantBinder,
    QuantifierKind, Stmt, TypeExpr, UnaryOp,
};
use sema::{
    ConstParamDef, ConstVal, DefId, FnId, ResolvedTraitImpl, SemaResult, TraitId, Ty, TypeParamDef,
};

use super::adts::{lean_field_name, tuple_ctor_lean, tuple_pat_lean, tuple_proj_lean};
use super::match_vc::parse_int_pattern_lean;
use super::traits::lean_trait_method_field;
use super::{
    TranslateEnv, VcGen, byte_string_lean_term, conjoin_props, parse_int_lit_decimal, unwrap_ref_ty,
};

impl<'a> VcGen<'a> {
    pub(super) fn target_len_term(&self, target: &Expr) -> Option<String> {
        let env = self.current_env(None);
        self.target_len_term_in(target, &env, false)
    }

    fn target_len_term_in(
        &self,
        target: &Expr,
        env: &TranslateEnv<'_>,
        use_old: bool,
    ) -> Option<String> {
        if let Some(seq_t) = self.translate_term_in(target, env, use_old) {
            return Some(format!("({seq_t}).len"));
        }
        match target {
            Expr::View { expr, .. }
            | Expr::Unary {
                op: UnaryOp::Ref | UnaryOp::RefMut | UnaryOp::Deref,
                operand: expr,
                ..
            } => self.target_len_term_in(expr, env, use_old),
            Expr::Old { expr, .. } => self.target_len_term_in(expr, env, true),
            _ => match self.sema.expr_types.get(&target.id()) {
                Some(Ty::Array(_, cv)) => self.const_val_lean_term(cv, env.const_subst),
                Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                    Ty::Array(_, cv) => self.const_val_lean_term(cv, env.const_subst),
                    _ => None,
                },
                _ => None,
            },
        }
    }

    // ========================================================================
    // Spec Expression -> Lean 4 Prop / Term Translator
    // ========================================================================

    fn resolve_quant_const_in(
        &self,
        expr: &Expr,
        active_const_params: &[ConstParamDef],
        const_subst: &[ConstVal],
    ) -> Option<ConstVal> {
        if let Some(n) = self.array_repeat_const_len(expr) {
            return Some(ConstVal::Value(n));
        }
        if let Expr::Path { segments, .. } = expr
            && segments.len() == 1
        {
            if let Some(idx) = active_const_params
                .iter()
                .position(|cp| cp.name == segments[0])
            {
                return Some(
                    ConstVal::Param {
                        index: idx as u32,
                        name: segments[0],
                    }
                    .subst(const_subst),
                );
            }
            if let Some((DefId::Const(cid), _)) = self.sema.symbols.top_level.get(&segments[0])
                && let Some(Some(n)) = self.sema.symbols.const_usize_values.get(cid.0 as usize)
            {
                return Some(ConstVal::Value(*n));
            }
        }
        None
    }

    pub(super) fn resolve_quant_ty_in(
        &self,
        ty_expr: &TypeExpr,
        active_type_params: &[TypeParamDef],
        active_const_params: &[ConstParamDef],
        type_subst: &[Ty],
        const_subst: &[ConstVal],
    ) -> Option<Ty> {
        match ty_expr {
            TypeExpr::Primitive { prim, .. } => Some(Ty::from_prim(*prim)),
            TypeExpr::Unit { .. } => Some(Ty::Unit),
            TypeExpr::Seq { elem, .. } => Some(Ty::Seq(Box::new(self.resolve_quant_ty_in(
                elem,
                active_type_params,
                active_const_params,
                type_subst,
                const_subst,
            )?))),
            TypeExpr::Slice { elem, .. } => Some(Ty::Slice(Box::new(self.resolve_quant_ty_in(
                elem,
                active_type_params,
                active_const_params,
                type_subst,
                const_subst,
            )?))),
            TypeExpr::Ref { is_mut, inner, .. } => Some(Ty::Ref {
                is_mut: *is_mut,
                inner: Box::new(self.resolve_quant_ty_in(
                    inner,
                    active_type_params,
                    active_const_params,
                    type_subst,
                    const_subst,
                )?),
            }),
            TypeExpr::Tuple { elems, .. } => {
                let mut resolved = Vec::with_capacity(elems.len());
                for e in elems {
                    resolved.push(self.resolve_quant_ty_in(
                        e,
                        active_type_params,
                        active_const_params,
                        type_subst,
                        const_subst,
                    )?);
                }
                Some(Ty::Tuple(resolved))
            }
            TypeExpr::Array { elem, len, .. } => {
                let elem_ty = self.resolve_quant_ty_in(
                    elem,
                    active_type_params,
                    active_const_params,
                    type_subst,
                    const_subst,
                )?;
                let cv = self.resolve_quant_const_in(len, active_const_params, const_subst)?;
                Some(Ty::Array(Box::new(elem_ty), cv))
            }
            TypeExpr::Path {
                segments, generics, ..
            } if segments.len() == 1 => {
                if generics.is_empty()
                    && let Some(idx) = active_type_params
                        .iter()
                        .position(|tp| tp.name == segments[0])
                {
                    let param_ty = Ty::Param {
                        index: idx as u32,
                        name: segments[0],
                    };
                    return Some(param_ty.subst(type_subst, const_subst));
                }
                let def = self.sema.symbols.top_level.get(&segments[0])?.0;
                let mut resolved_args = Vec::new();
                let mut resolved_cargs = Vec::new();
                for g in generics {
                    match g {
                        GenericArg::Type(te) => {
                            resolved_args.push(self.resolve_quant_ty_in(
                                te,
                                active_type_params,
                                active_const_params,
                                type_subst,
                                const_subst,
                            )?);
                        }
                        GenericArg::Lifetime { .. } => {}
                        GenericArg::Const(ce) => {
                            resolved_cargs.push(self.resolve_quant_const_in(
                                ce,
                                active_const_params,
                                const_subst,
                            )?);
                        }
                    }
                }
                match def {
                    DefId::Struct(sid) => {
                        let sdef = self.sema.symbols.structs.get(sid.0 as usize)?;
                        if resolved_args.len() != sdef.type_params.len()
                            || resolved_cargs.len() != sdef.const_params.len()
                        {
                            return None;
                        }
                        Some(Ty::Struct(sid, resolved_args, resolved_cargs))
                    }
                    DefId::Enum(eid) => {
                        let edef = self.sema.symbols.enums.get(eid.0 as usize)?;
                        if resolved_args.len() != edef.type_params.len()
                            || resolved_cargs.len() != edef.const_params.len()
                        {
                            return None;
                        }
                        Some(Ty::Enum(eid, resolved_args, resolved_cargs))
                    }
                    DefId::TypeAlias(aid) => {
                        let adef = self.sema.symbols.type_aliases.get(aid.0 as usize)?;
                        if resolved_args.len() != adef.type_params.len()
                            || resolved_cargs.len() != adef.const_params.len()
                        {
                            return None;
                        }
                        Some(adef.ty.subst(&resolved_args, &resolved_cargs))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn quant_binder_lean_ty_and_guard_in(
        &self,
        binder: &QuantBinder,
        qname: &str,
        active_type_params: &[TypeParamDef],
        active_const_params: &[ConstParamDef],
        type_subst: &[Ty],
        const_subst: &[ConstVal],
    ) -> Option<(String, Option<String>)> {
        let ty = if let Some(raw_ty) = self.sema.quant_binder_types.get(&binder.span) {
            if type_subst.is_empty() && const_subst.is_empty() {
                raw_ty.clone()
            } else {
                raw_ty.subst(type_subst, const_subst)
            }
        } else {
            self.resolve_quant_ty_in(
                &binder.ty,
                active_type_params,
                active_const_params,
                type_subst,
                const_subst,
            )?
        };
        let lean_ty = self.lean_type_for(&ty)?;
        if lean_ty == "Prop" {
            return None;
        }
        let mut bounds = Vec::new();
        self.collect_type_bounds(&ty, qname, &mut bounds);
        let guard = if bounds.is_empty() {
            None
        } else {
            Some(conjoin_props(&bounds))
        };
        Some((lean_ty, guard))
    }

    pub(super) fn translate_prop(&self, expr: &Expr, result_term: Option<&str>) -> Option<String> {
        let env = self.current_env(result_term);
        self.translate_prop_in(expr, &env)
    }

    pub(super) fn translate_spec_block_prop(
        &self,
        block: &Block,
        env: &TranslateEnv<'_>,
    ) -> Option<String> {
        let mut ext_vars = env.var_expr.clone();
        let mut ext_old = env.old_expr.clone();
        let mut lets: Vec<(String, String)> = Vec::new();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let {
                    name, value, span, ..
                } => {
                    let cur_env = TranslateEnv {
                        var_expr: &ext_vars,
                        old_expr: &ext_old,
                        result_term: env.result_term,
                        type_subst: env.type_subst,
                        const_subst: env.const_subst,
                        active_type_params: env.active_type_params,
                        active_const_params: env.active_const_params,
                    };
                    let val_ty = self.expr_ty_in(value, &cur_env);
                    let val_str = if val_ty == Ty::Prop {
                        self.translate_prop_in(value, &cur_env)?
                    } else {
                        self.translate_term_in(value, &cur_env, false)?
                    };
                    if let Some(sym) = name {
                        let lname = format!("l_{}_{}", self.interner.resolve(*sym), span.start);
                        lets.push((lname.clone(), val_str));
                        ext_vars.insert(*sym, lname.clone());
                        ext_old.insert(*sym, lname);
                    }
                }
                _ => return None,
            }
        }
        let tail = block.tail.as_deref()?;
        let cur_env = TranslateEnv {
            var_expr: &ext_vars,
            old_expr: &ext_old,
            result_term: env.result_term,
            type_subst: env.type_subst,
            const_subst: env.const_subst,
            active_type_params: env.active_type_params,
            active_const_params: env.active_const_params,
        };
        let mut acc = self.translate_prop_in(tail, &cur_env)?;
        for (lname, val_str) in lets.into_iter().rev() {
            acc = format!("(let {lname} := ({val_str}); {acc})");
        }
        Some(acc)
    }

    pub(super) fn translate_spec_block_term(
        &self,
        block: &Block,
        env: &TranslateEnv<'_>,
        use_old: bool,
    ) -> Option<String> {
        let mut ext_vars = env.var_expr.clone();
        let mut ext_old = env.old_expr.clone();
        let mut lets: Vec<(String, String)> = Vec::new();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let {
                    name, value, span, ..
                } => {
                    let cur_env = TranslateEnv {
                        var_expr: &ext_vars,
                        old_expr: &ext_old,
                        result_term: env.result_term,
                        type_subst: env.type_subst,
                        const_subst: env.const_subst,
                        active_type_params: env.active_type_params,
                        active_const_params: env.active_const_params,
                    };
                    let val_ty = self.expr_ty_in(value, &cur_env);
                    let val_str = if val_ty == Ty::Prop {
                        self.translate_prop_in(value, &cur_env)?
                    } else {
                        self.translate_term_in(value, &cur_env, use_old)?
                    };
                    if let Some(sym) = name {
                        let lname = format!("l_{}_{}", self.interner.resolve(*sym), span.start);
                        lets.push((lname.clone(), val_str));
                        ext_vars.insert(*sym, lname.clone());
                        ext_old.insert(*sym, lname);
                    }
                }
                _ => return None,
            }
        }
        let tail = block.tail.as_deref()?;
        let cur_env = TranslateEnv {
            var_expr: &ext_vars,
            old_expr: &ext_old,
            result_term: env.result_term,
            type_subst: env.type_subst,
            const_subst: env.const_subst,
            active_type_params: env.active_type_params,
            active_const_params: env.active_const_params,
        };
        let mut acc = self.translate_term_in(tail, &cur_env, use_old)?;
        for (lname, val_str) in lets.into_iter().rev() {
            acc = format!("(let {lname} := ({val_str}); {acc})");
        }
        Some(acc)
    }

    fn translate_spec_fn_call(
        &self,
        call_id: ExprId,
        callee_id: Option<ExprId>,
        fid: FnId,
        args: &[&Expr],
        env: &TranslateEnv<'_>,
        use_old: bool,
    ) -> Option<(String, Ty)> {
        if !self.translated_spec_fns.contains(&fid) {
            return None;
        }
        let callee_sig = &self.sema.symbols.fns[fid.0 as usize];
        let spec_name = self.spec_fn_lean_names[fid.0 as usize].clone();

        let raw_targs: &[Ty] = self
            .sema
            .expr_type_args
            .get(&call_id)
            .or_else(|| callee_id.and_then(|cid| self.sema.expr_type_args.get(&cid)))
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if raw_targs.len() != callee_sig.type_params.len() {
            return None;
        }
        let raw_cargs: &[ConstVal] = self
            .sema
            .expr_const_args
            .get(&call_id)
            .or_else(|| callee_id.and_then(|cid| self.sema.expr_const_args.get(&cid)))
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if raw_cargs.len() != callee_sig.const_params.len() {
            return None;
        }

        let inst_targs: Vec<Ty> = raw_targs
            .iter()
            .map(|t| t.subst(env.type_subst, env.const_subst))
            .collect();
        let inst_cargs: Vec<ConstVal> =
            raw_cargs.iter().map(|c| c.subst(env.const_subst)).collect();

        let has_trait_bounds = callee_sig
            .type_params
            .iter()
            .any(|tp| !tp.bounds.is_empty());

        let mut translated_args =
            Vec::with_capacity(inst_targs.len() * 2 + inst_cargs.len() + args.len());
        for targ in &inst_targs {
            let lt = self.lean_type_for(targ)?;
            if lt == "Prop" {
                return None;
            }
            translated_args.push(lt);
            if has_trait_bounds {
                translated_args.push("inferInstance".into());
            }
        }
        for carg in &inst_cargs {
            let ct = self.const_val_lean_term(carg, &[])?;
            translated_args.push(format!("({ct})"));
        }
        if has_trait_bounds {
            for (tp, targ) in callee_sig.type_params.iter().zip(inst_targs.iter()) {
                for &tid in &tp.bounds {
                    let dict = self.lean_trait_dict_term(targ, tid, &[])?;
                    translated_args.push(dict);
                }
            }
        }
        for (i, a) in args.iter().enumerate() {
            let inst_p_ty = callee_sig
                .params
                .get(i)
                .map(|p| p.ty.subst(&inst_targs, &inst_cargs));
            let is_prop = inst_p_ty.as_ref() == Some(&Ty::Prop);
            let t = if is_prop {
                self.translate_prop_in(a, env)?
            } else {
                self.translate_term_in(a, env, use_old)?
            };
            translated_args.push(format!("({t})"));
        }
        let call_str = if has_trait_bounds {
            format!("(@{spec_name} {})", translated_args.join(" "))
        } else if translated_args.is_empty() {
            spec_name
        } else {
            format!("({spec_name} {})", translated_args.join(" "))
        };
        let inst_ret = callee_sig.ret.subst(&inst_targs, &inst_cargs);
        Some((call_str, inst_ret))
    }

    #[allow(clippy::too_many_arguments)]
    fn translate_trait_method_call(
        &self,
        call_id: ExprId,
        callee_id: Option<ExprId>,
        tid: TraitId,
        midx: u32,
        args: &[&Expr],
        env: &TranslateEnv<'_>,
        use_old: bool,
    ) -> Option<(String, Ty)> {
        if !self.emitted_traits.contains(&tid) && self.in_trait_class_def != Some(tid) {
            return None;
        }
        let tdef = self.sema.symbols.traits.get(tid.0 as usize)?;
        let tm_sig = tdef.methods.get(midx as usize)?;
        if tm_sig.kind != FnKind::Spec {
            return None;
        }

        let raw_self_ty = self
            .sema
            .expr_type_args
            .get(&call_id)
            .or_else(|| callee_id.and_then(|cid| self.sema.expr_type_args.get(&cid)))
            .and_then(|v| v.first())?;
        let inst_self_ty = raw_self_ty.subst(env.type_subst, env.const_subst);
        let subst_self = [inst_self_ty.clone()];

        let mut val_args = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let inst_p_ty = tm_sig.params.get(i).map(|p| p.ty.subst(&subst_self, &[]));
            let is_prop = inst_p_ty.as_ref() == Some(&Ty::Prop);
            let t = if is_prop {
                self.translate_prop_in(a, env)?
            } else {
                self.translate_term_in(a, env, use_old)?
            };
            val_args.push(format!("({t})"));
        }
        let inst_ret = tm_sig.ret.subst(&subst_self, &[]);
        let mfield = lean_trait_method_field(self.interner.resolve(tm_sig.name));

        // Case 1: Inside `class trait_<T> (T_0 : Type) where` itself.
        if self.in_trait_class_def == Some(tid)
            && matches!(inst_self_ty, Ty::Param { index: 0, .. })
        {
            let call_str = if val_args.is_empty() {
                mfield
            } else {
                format!("({mfield} {})", val_args.join(" "))
            };
            return Some((call_str, inst_ret));
        }

        let trait_lean = self.trait_lean_names.get(tid.0 as usize)?;

        // Case 2: Inside `law_helper_<T>_<law>` + its `grind_pattern`.
        if self.in_trait_law_helper == Some(tid)
            && matches!(inst_self_ty, Ty::Param { index: 0, .. })
        {
            let call_str = if val_args.is_empty() {
                format!("(@{trait_lean}.{mfield} T_0 inst)")
            } else {
                format!("(@{trait_lean}.{mfield} T_0 inst {})", val_args.join(" "))
            };
            return Some((call_str, inst_ret));
        }

        // Case 3: Normal call — use explicit dictionary if param bound or already-emitted impl.
        if let Some(dict) = self.lean_trait_dict_term(&inst_self_ty, tid, &[]) {
            let lean_self = self.lean_type_for(&inst_self_ty)?;
            if lean_self == "Prop" {
                return None;
            }
            let call_str = if val_args.is_empty() {
                format!("(@{trait_lean}.{mfield} {lean_self} {dict})")
            } else {
                format!(
                    "(@{trait_lean}.{mfield} {lean_self} {dict} {})",
                    val_args.join(" ")
                )
            };
            return Some((call_str, inst_ret));
        }

        // Case 4: Pre-dictionary direct call to the impl's concrete `spec fn` (e.g. inside the
        // impl's own law VCs before `inst_...` exists, or inside a `spec fn` in `module_decls`).
        if let Some(ResolvedTraitImpl::Concrete {
            impl_id,
            type_args,
            const_args,
        }) = self.sema.symbols.resolve_trait_impl_in_bounds(
            &inst_self_ty,
            tid,
            &self.current_type_params,
        ) {
            let imp = self.sema.symbols.trait_impls.get(impl_id.0 as usize)?;
            let impl_fid = imp.methods.get(midx as usize).copied().flatten()?;
            if !self.translated_spec_fns.contains(&impl_fid) {
                return None;
            }
            let impl_sig = &self.sema.symbols.fns[impl_fid.0 as usize];
            let spec_name = &self.spec_fn_lean_names[impl_fid.0 as usize];
            let has_trait_bounds = impl_sig.type_params.iter().any(|tp| !tp.bounds.is_empty());

            let mut parts = Vec::new();
            for targ in &type_args {
                let lt = self.lean_type_for(targ)?;
                if lt == "Prop" {
                    return None;
                }
                parts.push(lt);
                if has_trait_bounds {
                    parts.push("inferInstance".into());
                }
            }
            for carg in &const_args {
                let ct = self.const_val_lean_term(carg, &[])?;
                parts.push(format!("({ct})"));
            }
            if has_trait_bounds {
                for (tp, targ) in impl_sig.type_params.iter().zip(type_args.iter()) {
                    for &req_tid in &tp.bounds {
                        let sub_dict = self.lean_trait_dict_term(targ, req_tid, &[])?;
                        parts.push(sub_dict);
                    }
                }
            }
            parts.extend(val_args);
            let call_str = if has_trait_bounds {
                format!("(@{spec_name} {})", parts.join(" "))
            } else if parts.is_empty() {
                spec_name.clone()
            } else {
                format!("({spec_name} {})", parts.join(" "))
            };
            return Some((call_str, inst_ret));
        }

        None
    }

    fn translate_spec_call(
        &self,
        call_expr: &Expr,
        callee: &Expr,
        args: &[Expr],
        env: &TranslateEnv<'_>,
        use_old: bool,
    ) -> Option<(String, Ty)> {
        let arg_refs: Vec<&Expr> = args.iter().collect();
        match self.sema.expr_defs.get(&callee.id()) {
            Some(&DefId::Fn(fid)) => self.translate_spec_fn_call(
                call_expr.id(),
                Some(callee.id()),
                fid,
                &arg_refs,
                env,
                use_old,
            ),
            Some(&DefId::TraitMethod(tid, midx)) => self.translate_trait_method_call(
                call_expr.id(),
                Some(callee.id()),
                tid,
                midx,
                &arg_refs,
                env,
                use_old,
            ),
            _ => None,
        }
    }

    pub(super) fn translate_prop_in(&self, expr: &Expr, env: &TranslateEnv<'_>) -> Option<String> {
        match expr {
            Expr::BoolLit { value, .. } => Some(if *value {
                "True".into()
            } else {
                "False".into()
            }),
            Expr::View { expr: inner, .. } => self.translate_prop_in(inner, env),
            Expr::Old { expr: inner, .. } => {
                let old_env = TranslateEnv {
                    var_expr: env.old_expr,
                    old_expr: env.old_expr,
                    result_term: env.result_term,
                    type_subst: env.type_subst,
                    const_subst: env.const_subst,
                    active_type_params: env.active_type_params,
                    active_const_params: env.active_const_params,
                };
                self.translate_prop_in(inner, &old_env)
            }
            Expr::Path { id, segments, .. } => {
                if let Some(&DefId::Const(cid)) = self.sema.expr_defs.get(id) {
                    if self.expr_ty_in(expr, env) == Ty::Bool {
                        let t = self.translate_const_term(cid)?;
                        Some(format!("(({t}) = true)"))
                    } else {
                        None
                    }
                } else if segments.len() == 1 {
                    match self.expr_ty_in(expr, env) {
                        Ty::Bool => {
                            let v = env.var_expr.get(&segments[0])?;
                            Some(format!("(({v}) = true)"))
                        }
                        Ty::Prop => env.var_expr.get(&segments[0]).cloned(),
                        _ => None,
                    }
                } else {
                    None
                }
            }
            Expr::Result { .. } => {
                if self.expr_ty_in(expr, env) == Ty::Bool {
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
                BinOp::And => {
                    let l = self.translate_prop_in(lhs, env)?;
                    let r = self.translate_prop_in(rhs, env)?;
                    if let Some(rec_fid) = self.active_rec_spec_fn
                        && expr_calls_fn(rhs, rec_fid, self.sema)
                    {
                        Some(format!("(if ({l}) then ({r}) else False)"))
                    } else {
                        Some(format!("(({l}) ∧ ({r}))"))
                    }
                }
                BinOp::Or => {
                    let l = self.translate_prop_in(lhs, env)?;
                    let r = self.translate_prop_in(rhs, env)?;
                    if let Some(rec_fid) = self.active_rec_spec_fn
                        && expr_calls_fn(rhs, rec_fid, self.sema)
                    {
                        Some(format!("(if ({l}) then True else ({r}))"))
                    } else {
                        Some(format!("(({l}) ∨ ({r}))"))
                    }
                }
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
                let mut ext_old = env.old_expr.clone();
                let mut lean_binders: Vec<(String, String, Option<String>)> =
                    Vec::with_capacity(binders.len());

                for b in binders {
                    let qname = format!("q_{}_{}", self.interner.resolve(b.name), b.span.start);
                    let (lean_ty, guard) = self.quant_binder_lean_ty_and_guard_in(
                        b,
                        &qname,
                        env.active_type_params,
                        env.active_const_params,
                        env.type_subst,
                        env.const_subst,
                    )?;
                    ext_vars.insert(b.name, qname.clone());
                    ext_old.insert(b.name, qname.clone());
                    lean_binders.push((qname, lean_ty, guard));
                }

                let ext_env = TranslateEnv {
                    var_expr: &ext_vars,
                    old_expr: &ext_old,
                    result_term: env.result_term,
                    type_subst: env.type_subst,
                    const_subst: env.const_subst,
                    active_type_params: env.active_type_params,
                    active_const_params: env.active_const_params,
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
            Expr::Call { callee, args, .. } => {
                let (call_str, ret_ty) =
                    self.translate_spec_call(expr, callee, args, env, false)?;
                if ret_ty == Ty::Prop {
                    Some(call_str)
                } else if ret_ty == Ty::Bool {
                    Some(format!("(({call_str}) = true)"))
                } else {
                    None
                }
            }
            Expr::MethodCall {
                id, receiver, args, ..
            } => {
                if let Some(&DefId::Fn(fid)) = self.sema.expr_defs.get(id) {
                    let mut all_args = Vec::with_capacity(1 + args.len());
                    all_args.push(receiver.as_ref());
                    all_args.extend(args.iter());
                    let (call_str, ret_ty) =
                        self.translate_spec_fn_call(*id, None, fid, &all_args, env, false)?;
                    if ret_ty == Ty::Prop {
                        Some(call_str)
                    } else if ret_ty == Ty::Bool {
                        Some(format!("(({call_str}) = true)"))
                    } else {
                        None
                    }
                } else if let Some(&DefId::TraitMethod(tid, midx)) = self.sema.expr_defs.get(id) {
                    let mut all_args = Vec::with_capacity(1 + args.len());
                    all_args.push(receiver.as_ref());
                    all_args.extend(args.iter());
                    let (call_str, ret_ty) = self
                        .translate_trait_method_call(*id, None, tid, midx, &all_args, env, false)?;
                    if ret_ty == Ty::Prop {
                        Some(call_str)
                    } else if ret_ty == Ty::Bool {
                        Some(format!("(({call_str}) = true)"))
                    } else {
                        None
                    }
                } else if self.expr_ty_in(expr, env) == Ty::Bool {
                    let b_term = self.translate_term_in(expr, env, false)?;
                    Some(format!("(({b_term}) = true)"))
                } else {
                    None
                }
            }
            Expr::If {
                cond,
                then_block,
                else_branch: Some(else_br),
                ..
            } => {
                let cond_p = self.translate_prop_in(cond, env)?;
                let then_p = self.translate_spec_block_prop(then_block, env)?;
                let else_p = match else_br {
                    ElseBranch::Block(b) => self.translate_spec_block_prop(b, env)?,
                    ElseBranch::If(e) => self.translate_prop_in(e, env)?,
                };
                Some(format!("(if ({cond_p}) then ({then_p}) else ({else_p}))"))
            }
            Expr::Block { block, .. } => self.translate_spec_block_prop(block, env),
            Expr::Match {
                scrutinee, arms, ..
            } => self.translate_spec_match(scrutinee, arms, env, false, true),
            // General `Bool`-as-`Prop` fallback (e.g. `result.1`, `flags@[k]`, etc.).
            _ => {
                if self.expr_ty_in(expr, env) == Ty::Bool {
                    let b_term = self.translate_term_in(expr, env, false)?;
                    Some(format!("(({b_term}) = true)"))
                } else {
                    None
                }
            }
        }
    }

    pub(super) fn translate_term(
        &self,
        expr: &Expr,
        result_term: Option<&str>,
        use_old: bool,
    ) -> Option<String> {
        let env = self.current_env(result_term);
        self.translate_term_in(expr, &env, use_old)
    }

    pub(super) fn translate_term_in(
        &self,
        expr: &Expr,
        env: &TranslateEnv<'_>,
        use_old: bool,
    ) -> Option<String> {
        match expr {
            Expr::IntLit { base, span, .. } => {
                Some(parse_int_lit_decimal(self.sources, *span, *base))
            }
            Expr::ByteLit { value, .. } => Some(value.to_string()),
            Expr::ByteStringLit { span, .. } => {
                let bytes = lexer::decode_byte_string_lit(self.sources.slice_span(*span));
                Some(byte_string_lean_term(&bytes))
            }
            Expr::BoolLit { value, .. } => Some(if *value {
                "true".into()
            } else {
                "false".into()
            }),
            Expr::Unit { .. } => Some("()".into()),
            Expr::Result { .. } => env.result_term.map(|s| s.to_string()),
            Expr::Old { expr: inner, .. } => self.translate_term_in(inner, env, true),
            Expr::View { expr: inner, .. } => self.translate_term_in(inner, env, use_old),
            Expr::Cast { expr: inner, .. } => {
                if self.expr_ty_in(inner, env).is_any_int() {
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
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
                ..
            } => {
                if self.expr_ty_in(expr, env) == Ty::Bool {
                    self.translate_term_in(operand, env, use_old)
                        .map(|t| format!("(!({t}))"))
                } else {
                    None
                }
            }
            Expr::Path { id, segments, .. } => {
                if let Some(&DefId::ConstParam(idx)) = self.sema.expr_defs.get(id) {
                    let name = segments.first().copied().unwrap_or(Symbol(0));
                    self.const_val_lean_term(&ConstVal::Param { index: idx, name }, env.const_subst)
                } else if let Some(&DefId::Const(cid)) = self.sema.expr_defs.get(id) {
                    self.translate_const_term(cid)
                } else if let Some((eid, v_idx)) = self.resolve_variant_expr(expr) {
                    let targs = self.expr_type_args_for(expr, env.type_subst, env.const_subst);
                    self.lean_variant_ctor_app(eid, v_idx, &targs, &[])
                } else if segments.len() == 1 {
                    let map = if use_old { env.old_expr } else { env.var_expr };
                    if let Some(v) = map.get(&segments[0]) {
                        Some(v.clone())
                    } else if self.expr_ty_in(expr, env) == Ty::Unit {
                        Some("()".into())
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            Expr::Index { target, index, .. } => {
                // Reject sub-slicing (`s[lo..hi]`) so callers receive strict `E0501`.
                if matches!(index.as_ref(), Expr::Range { .. }) {
                    return None;
                }
                let seq_t = self.translate_term_in(target, env, use_old)?;
                let idx_t = self.translate_term_in(index, env, use_old)?;
                Some(format!("(Seq.get ({seq_t}) ({idx_t}))"))
            }
            Expr::Tuple { elems, .. } => {
                let mut terms = Vec::with_capacity(elems.len());
                for e in elems {
                    terms.push(self.translate_term_in(e, env, use_old)?);
                }
                Some(tuple_ctor_lean(&terms))
            }
            Expr::TupleIndex { target, index, .. } => {
                let t = self.translate_term_in(target, env, use_old)?;
                let arity = self.expr_tuple_arity_in(target, env.type_subst, env.const_subst)?;
                if (*index as usize) >= arity {
                    return None;
                }
                Some(tuple_proj_lean(&t, *index as usize, arity))
            }
            Expr::StructLit { id, fields, .. } => {
                let &DefId::Struct(sid) = self.sema.expr_defs.get(id)? else {
                    return None;
                };
                if !self.emitted_structs.contains(&sid) {
                    return None;
                }
                let sdef = self.sema.symbols.structs.get(sid.0 as usize)?;
                let mut ordered_terms = Vec::with_capacity(sdef.fields.len());
                for decl_field in &sdef.fields {
                    let init_expr = fields
                        .iter()
                        .find(|f| f.name == decl_field.name)
                        .map(|f| &f.value)?;
                    let t = self.translate_term_in(init_expr, env, use_old)?;
                    ordered_terms.push(t);
                }
                let targs = self.expr_type_args_for(expr, env.type_subst, env.const_subst);
                self.lean_struct_ctor_app(sid, &targs, &ordered_terms)
            }
            Expr::FieldAccess { target, field, .. } => {
                let t_term = self.translate_term_in(target, env, use_old)?;
                let sid = self.expr_struct_id_in(target, env.type_subst, env.const_subst)?;
                if !self.emitted_structs.contains(&sid) {
                    return None;
                }
                let fname = lean_field_name(self.interner.resolve(*field));
                Some(format!("({t_term}).{fname}"))
            }
            Expr::MethodCall {
                id,
                receiver,
                method,
                args,
                ..
            } => {
                if let Some(&DefId::Fn(fid)) = self.sema.expr_defs.get(id) {
                    let mut all_args = Vec::with_capacity(1 + args.len());
                    all_args.push(receiver.as_ref());
                    all_args.extend(args.iter());
                    let (call_str, ret_ty) =
                        self.translate_spec_fn_call(*id, None, fid, &all_args, env, use_old)?;
                    if ret_ty == Ty::Prop {
                        return None;
                    }
                    return Some(call_str);
                }
                if let Some(&DefId::TraitMethod(tid, midx)) = self.sema.expr_defs.get(id) {
                    let mut all_args = Vec::with_capacity(1 + args.len());
                    all_args.push(receiver.as_ref());
                    all_args.extend(args.iter());
                    let (call_str, ret_ty) = self.translate_trait_method_call(
                        *id, None, tid, midx, &all_args, env, use_old,
                    )?;
                    if ret_ty == Ty::Prop {
                        return None;
                    }
                    return Some(call_str);
                }
                let m = self.interner.resolve(*method);
                if m == "len" && args.is_empty() {
                    self.target_len_term_in(receiver, env, use_old)
                } else if m == "as_nat" && args.is_empty() {
                    self.translate_term_in(receiver, env, use_old)
                } else {
                    None
                }
            }
            Expr::Call { callee, args, .. } => {
                if let Some((eid, v_idx)) = self.resolve_variant_call(expr, callee) {
                    let mut arg_strs = Vec::with_capacity(args.len());
                    for a in args {
                        let t = self.translate_term_in(a, env, use_old)?;
                        arg_strs.push(t);
                    }
                    let mut targs = self.expr_type_args_for(expr, env.type_subst, env.const_subst);
                    if targs.is_empty() {
                        targs = self.expr_type_args_for(callee, env.type_subst, env.const_subst);
                    }
                    self.lean_variant_ctor_app(eid, v_idx, &targs, &arg_strs)
                } else {
                    let (call_str, ret_ty) =
                        self.translate_spec_call(expr, callee, args, env, use_old)?;
                    if ret_ty == Ty::Prop {
                        None
                    } else {
                        Some(call_str)
                    }
                }
            }
            Expr::If {
                cond,
                then_block,
                else_branch: Some(else_br),
                ..
            } => {
                let cond_p = self.translate_prop_in(cond, env)?;
                let then_t = self.translate_spec_block_term(then_block, env, use_old)?;
                let else_t = match else_br {
                    ElseBranch::Block(b) => self.translate_spec_block_term(b, env, use_old)?,
                    ElseBranch::If(e) => self.translate_term_in(e, env, use_old)?,
                };
                Some(format!("(if ({cond_p}) then ({then_t}) else ({else_t}))"))
            }
            Expr::Block { block, .. } => self.translate_spec_block_term(block, env, use_old),
            Expr::Match {
                scrutinee, arms, ..
            } => self.translate_spec_match(scrutinee, arms, env, use_old, false),
            Expr::Binary { op, lhs, rhs, .. } => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    let l = self.translate_term_in(lhs, env, use_old)?;
                    let r = self.translate_term_in(rhs, env, use_old)?;
                    match op {
                        BinOp::Add => Some(format!("(({l}) + ({r}))")),
                        BinOp::Sub => Some(format!("(({l}) - ({r}))")),
                        BinOp::Mul => Some(format!("(({l}) * ({r}))")),
                        BinOp::Div => Some(format!("(Int.tdiv ({l}) ({r}))")),
                        BinOp::Rem => Some(format!("(Int.tmod ({l}) ({r}))")),
                        _ => unreachable!(),
                    }
                }
                BinOp::And | BinOp::Or => {
                    if self.expr_ty_in(expr, env) == Ty::Bool {
                        let l = self.translate_term_in(lhs, env, use_old)?;
                        let r = self.translate_term_in(rhs, env, use_old)?;
                        if let Some(rec_fid) = self.active_rec_spec_fn
                            && expr_calls_fn(rhs, rec_fid, self.sema)
                        {
                            if *op == BinOp::And {
                                Some(format!("(if (({l}) = true) then ({r}) else false)"))
                            } else {
                                Some(format!("(if (({l}) = true) then true else ({r}))"))
                            }
                        } else {
                            let sym = if *op == BinOp::And { "&&" } else { "||" };
                            Some(format!("(({l}) {sym} ({r}))"))
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn translate_spec_match(
        &self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        env: &TranslateEnv<'_>,
        use_old: bool,
        as_prop: bool,
    ) -> Option<String> {
        if arms.is_empty() {
            return None;
        }
        let scrut_t = self.translate_term_in(scrutinee, env, use_old)?;
        let raw_scrut_ty = self.expr_ty_in(scrutinee, env);
        let scrut_ty = unwrap_ref_ty(&raw_scrut_ty);
        let lean_scrut_ty = self.lean_type_for(&scrut_ty)?;
        if lean_scrut_ty == "Prop" {
            return None;
        }

        let translate_body = |body: &Expr, arm_env: &TranslateEnv<'_>| -> Option<String> {
            if as_prop {
                self.translate_prop_in(body, arm_env)
            } else {
                self.translate_term_in(body, arm_env, use_old)
            }
        };

        // Integer scrutinees lower to chained `(if (({s}) = ({lit})) then ({r}) else ...)`.
        if scrut_ty.is_any_int() {
            let last = arms.last()?;
            let mut acc = match &last.pat {
                Pattern::Wildcard { .. } => translate_body(&last.body, env)?,
                Pattern::Ident { name, .. } => {
                    let mut ext_vars = env.var_expr.clone();
                    ext_vars.insert(*name, scrut_t.clone());
                    let arm_env = TranslateEnv {
                        var_expr: &ext_vars,
                        old_expr: env.old_expr,
                        result_term: env.result_term,
                        type_subst: env.type_subst,
                        const_subst: env.const_subst,
                        active_type_params: env.active_type_params,
                        active_const_params: env.active_const_params,
                    };
                    translate_body(&last.body, &arm_env)?
                }
                _ => return None,
            };

            for arm in arms[..arms.len() - 1].iter().rev() {
                match &arm.pat {
                    Pattern::IntLit {
                        base, neg, span, ..
                    } => {
                        let lit = parse_int_pattern_lean(self.sources, *span, *base, *neg);
                        let arm_res = translate_body(&arm.body, env)?;
                        acc = format!("(if (({scrut_t}) = ({lit})) then ({arm_res}) else ({acc}))");
                    }
                    Pattern::Wildcard { .. } => {
                        acc = translate_body(&arm.body, env)?;
                    }
                    Pattern::Ident { name, .. } => {
                        let mut ext_vars = env.var_expr.clone();
                        ext_vars.insert(*name, scrut_t.clone());
                        let arm_env = TranslateEnv {
                            var_expr: &ext_vars,
                            old_expr: env.old_expr,
                            result_term: env.result_term,
                            type_subst: env.type_subst,
                            const_subst: env.const_subst,
                            active_type_params: env.active_type_params,
                            active_const_params: env.active_const_params,
                        };
                        acc = translate_body(&arm.body, &arm_env)?;
                    }
                    _ => return None,
                }
            }
            return Some(acc);
        }

        // Inductive / Bool / Tuple / Unit scrutinees emit single-line `(match ({scrut_t}) with | ... => (...))`.
        let mut arm_strs = Vec::with_capacity(arms.len());
        for arm in arms {
            let mut ext_vars = env.var_expr.clone();
            let mut ext_old = env.old_expr.clone();
            let pat_str = self.translate_spec_pattern(&arm.pat, &mut ext_vars, &mut ext_old)?;
            let arm_env = TranslateEnv {
                var_expr: &ext_vars,
                old_expr: &ext_old,
                result_term: env.result_term,
                type_subst: env.type_subst,
                const_subst: env.const_subst,
                active_type_params: env.active_type_params,
                active_const_params: env.active_const_params,
            };
            let body_str = translate_body(&arm.body, &arm_env)?;
            arm_strs.push(format!("| {pat_str} => ({body_str})"));
        }
        Some(format!(
            "(match (generalizing := false) ({scrut_t}) with {})",
            arm_strs.join(" ")
        ))
    }

    fn translate_spec_pattern(
        &self,
        pat: &Pattern,
        env_vars: &mut HashMap<Symbol, String>,
        env_old: &mut HashMap<Symbol, String>,
    ) -> Option<String> {
        match pat {
            Pattern::Wildcard { .. } => Some("_".into()),
            Pattern::Ident { name, span } => {
                let bname = format!("p_{}_{}", self.interner.resolve(*name), span.start);
                env_vars.insert(*name, bname.clone());
                env_old.insert(*name, bname.clone());
                Some(bname)
            }
            Pattern::BoolLit { value, .. } => Some(if *value {
                "true".into()
            } else {
                "false".into()
            }),
            // Reject nested `IntLit` inside constructor/tuple patterns strictly (E0501).
            Pattern::IntLit { .. } => None,
            Pattern::Tuple { elems, .. } => {
                if elems.is_empty() {
                    Some("()".into())
                } else if elems.len() == 1 {
                    self.translate_spec_pattern(&elems[0], env_vars, env_old)
                } else {
                    let mut sub = Vec::with_capacity(elems.len());
                    for e in elems {
                        sub.push(self.translate_spec_pattern(e, env_vars, env_old)?);
                    }
                    Some(tuple_pat_lean(&sub))
                }
            }
            Pattern::Variant { fields, span, .. } => {
                let &(eid, v_idx) = self.sema.pat_variants.get(span)?;
                let ctor = self.lean_variant_ctor(eid, v_idx)?;
                if fields.is_empty() {
                    Some(ctor)
                } else {
                    let mut sub = Vec::with_capacity(fields.len());
                    for f in fields {
                        sub.push(self.translate_spec_pattern(f, env_vars, env_old)?);
                    }
                    Some(format!("({ctor} {})", sub.join(" ")))
                }
            }
        }
    }
}

fn block_calls_fn(block: &Block, target: FnId, sema: &SemaResult) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => {
                if expr_calls_fn(value, target, sema) {
                    return true;
                }
            }
            Stmt::Expr { expr, .. } | Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } => {
                if expr_calls_fn(expr, target, sema) {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } if expr_calls_fn(v, target, sema) => {
                return true;
            }
            _ => {}
        }
    }
    block
        .tail
        .as_deref()
        .is_some_and(|t| expr_calls_fn(t, target, sema))
}

fn expr_calls_fn(expr: &Expr, target: FnId, sema: &SemaResult) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            if sema.expr_defs.get(&callee.id()) == Some(&DefId::Fn(target)) {
                return true;
            }
            expr_calls_fn(callee, target, sema)
                || args.iter().any(|a| expr_calls_fn(a, target, sema))
        }
        Expr::MethodCall {
            id, receiver, args, ..
        } => {
            if sema.expr_defs.get(id) == Some(&DefId::Fn(target)) {
                return true;
            }
            expr_calls_fn(receiver, target, sema)
                || args.iter().any(|a| expr_calls_fn(a, target, sema))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_calls_fn(lhs, target, sema) || expr_calls_fn(rhs, target, sema)
        }
        Expr::Assign {
            target: t, value, ..
        } => expr_calls_fn(t, target, sema) || expr_calls_fn(value, target, sema),
        Expr::Unary { operand, .. }
        | Expr::View { expr: operand, .. }
        | Expr::Old { expr: operand, .. }
        | Expr::Cast { expr: operand, .. }
        | Expr::FieldAccess {
            target: operand, ..
        }
        | Expr::TupleIndex {
            target: operand, ..
        } => expr_calls_fn(operand, target, sema),
        Expr::Index {
            target: t, index, ..
        } => expr_calls_fn(t, target, sema) || expr_calls_fn(index, target, sema),
        Expr::Quantifier { body, .. } => expr_calls_fn(body, target, sema),
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            expr_calls_fn(cond, target, sema)
                || block_calls_fn(then_block, target, sema)
                || match else_branch {
                    Some(ElseBranch::Block(b)) => block_calls_fn(b, target, sema),
                    Some(ElseBranch::If(e)) => expr_calls_fn(e, target, sema),
                    None => false,
                }
        }
        Expr::Block { block, .. }
        | Expr::ProofBlock { block, .. }
        | Expr::UnsafeBlock { block, .. } => block_calls_fn(block, target, sema),
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            elems.iter().any(|e| expr_calls_fn(e, target, sema))
        }
        Expr::ArrayRepeat { value, count, .. } => {
            expr_calls_fn(value, target, sema) || expr_calls_fn(count, target, sema)
        }
        Expr::StructLit { fields, .. } => {
            fields.iter().any(|f| expr_calls_fn(&f.value, target, sema))
        }
        Expr::Range { start, end, .. } => {
            start
                .as_deref()
                .is_some_and(|s| expr_calls_fn(s, target, sema))
                || end
                    .as_deref()
                    .is_some_and(|e| expr_calls_fn(e, target, sema))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_calls_fn(scrutinee, target, sema)
                || arms
                    .iter()
                    .any(|arm| expr_calls_fn(&arm.body, target, sema))
        }
        _ => false,
    }
}
