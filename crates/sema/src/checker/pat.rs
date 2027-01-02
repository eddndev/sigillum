use std::collections::{HashMap, HashSet};

use diagnostics::{Diagnostic, SourceProvider, Span};
use lexer::{IntBase, Symbol};
use parser::{Expr, GenericArg, MatchArm, Pattern};

use crate::symbols::{resolve_generic_args_for, strip_int_suffix};
use crate::ty::{ConstVal, EnumId, IntWidth, Mode, PtrWidth, Signedness, Ty};

use super::Checker;
use super::generics::const_vals_compatible;
use super::loans::PermState;

impl<'a> Checker<'a> {
    // ========================================================================
    // `match` Expressions, Pattern Typing & Exhaustiveness / Unreachability
    // ========================================================================

    pub(super) fn check_match(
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
                let (is_view, enum_args, enum_cargs) = match expected {
                    Ty::Enum(exp_eid, args, cargs) if *exp_eid == eid => {
                        (false, args.clone(), cargs.clone())
                    }
                    Ty::EnumView(exp_eid, args, cargs) if *exp_eid == eid => {
                        (true, args.clone(), cargs.clone())
                    }
                    Ty::Error => (
                        false,
                        vec![Ty::Error; edef.type_params.len()],
                        vec![ConstVal::Error; edef.const_params.len()],
                    ),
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
                        (
                            false,
                            vec![Ty::Error; edef.type_params.len()],
                            vec![ConstVal::Error; edef.const_params.len()],
                        )
                    }
                };

                // Validate explicit turbofish or preset type alias / `Self` args against scrutinee args.
                let has_non_lt = generics
                    .iter()
                    .any(|ga| !matches!(ga, GenericArg::Lifetime { .. }));
                let explicit_args = if has_non_lt {
                    let enum_disp = self.symbols.enum_display_name(eid, self.interner);
                    let (targs, cargs, ok) = resolve_generic_args_for(
                        generics,
                        &edef.param_order,
                        edef.type_params.len(),
                        edef.const_params.len(),
                        &enum_disp,
                        *span,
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
                        Some((targs, cargs))
                    } else {
                        *has_error = true;
                        None
                    }
                } else {
                    preset_args
                };
                if let Some((exp_targs, exp_cargs)) = explicit_args {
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
                    for (&pat_c, &scrut_c) in exp_cargs.iter().zip(enum_cargs.iter()) {
                        if !const_vals_compatible(scrut_c, pat_c) {
                            self.diags.push(
                                Diagnostic::error(
                                    format!(
                                        "const generic mismatch in pattern: expected `{}`, found `{}`",
                                        scrut_c.display_with(&|s| self.interner.resolve(s).to_string()),
                                        pat_c.display_with(&|s| self.interner.resolve(s).to_string()),
                                    ),
                                    *span,
                                )
                                .with_code("E0310"),
                            );
                            *has_error = true;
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
                    let subst_fty = fty.subst(&enum_args, &enum_cargs);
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
            (Ctor::Variant(eid, v_idx), Ty::Enum(_, args, cargs)) => {
                self.symbols.enums[eid.0 as usize].variants[*v_idx as usize]
                    .fields
                    .iter()
                    .map(|f| f.subst(args, cargs))
                    .collect()
            }
            (Ctor::Variant(eid, v_idx), Ty::EnumView(_, args, cargs)) => {
                self.symbols.enums[eid.0 as usize].variants[*v_idx as usize]
                    .fields
                    .iter()
                    .map(|f| f.subst(args, cargs).view_sort())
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
            Ty::Enum(eid, _, _) | Ty::EnumView(eid, _, _) => {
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
