use std::collections::HashMap;

use diagnostics::{SourceProvider, Span};
use lexer::{IntBase, Symbol};
use parser::{Expr, MatchArm, Pattern};
use sema::Ty;

use super::adts::{tuple_ctor_lean, tuple_pat_lean};
use super::exec::expr_always_returns;
use super::{VcGen, conjoin_props, disjoin_props, unwrap_ref_ty};

impl<'a> VcGen<'a> {
    fn compile_exec_pattern_rec(
        &mut self,
        pat: &Pattern,
        pat_ty: &Ty,
        scrut_term: &str,
        top_level: bool,
    ) -> Option<CompiledExecPat> {
        let pat_ty = unwrap_ref_ty(pat_ty);
        match pat {
            Pattern::Wildcard { .. } => {
                if top_level || matches!(pat_ty, Ty::Unit) {
                    return Some(CompiledExecPat {
                        pat_term: if top_level {
                            scrut_term.to_string()
                        } else {
                            "()".into()
                        },
                        skel_pat: "_".into(),
                        skel_irrefutable: true,
                        wit_eqs: Vec::new(),
                        bindings: Vec::new(),
                        has_uninhabited_binder: false,
                    });
                }
                if matches!(pat_ty, Ty::Never) {
                    return Some(CompiledExecPat {
                        pat_term: "()".into(),
                        skel_pat: "_".into(),
                        skel_irrefutable: true,
                        wit_eqs: Vec::new(),
                        bindings: Vec::new(),
                        has_uninhabited_binder: true,
                    });
                }
                let lean_ty = self.lean_type_for(&pat_ty)?;
                if lean_ty == "Prop" {
                    return None;
                }
                let w = self.fresh_name("pw");
                self.binders.push((w.clone(), lean_ty));
                self.push_type_bounds(&pat_ty, &w);
                let m = self.fresh_name("pm");
                let has_uninhabited_binder = !self.ty_is_inhabited(&pat_ty);
                Some(CompiledExecPat {
                    pat_term: w.clone(),
                    skel_pat: m.clone(),
                    skel_irrefutable: true,
                    wit_eqs: vec![format!("({w} = {m})")],
                    bindings: Vec::new(),
                    has_uninhabited_binder,
                })
            }

            Pattern::Ident { name, .. } => {
                if matches!(pat_ty, Ty::Unit) {
                    return Some(CompiledExecPat {
                        pat_term: "()".into(),
                        skel_pat: "_".into(),
                        skel_irrefutable: true,
                        wit_eqs: Vec::new(),
                        bindings: vec![(*name, "()".into(), Ty::Unit)],
                        has_uninhabited_binder: false,
                    });
                }
                if matches!(pat_ty, Ty::Never) {
                    return Some(CompiledExecPat {
                        pat_term: "()".into(),
                        skel_pat: "_".into(),
                        skel_irrefutable: true,
                        wit_eqs: Vec::new(),
                        bindings: Vec::new(),
                        has_uninhabited_binder: true,
                    });
                }
                let lean_ty = self.lean_type_for(&pat_ty)?;
                if lean_ty == "Prop" {
                    return None;
                }
                let v = self.fresh_name(self.interner.resolve(*name));
                self.binders.push((v.clone(), lean_ty));
                self.push_type_bounds(&pat_ty, &v);
                let has_uninhabited_binder = !self.ty_is_inhabited(&pat_ty);
                if top_level {
                    Some(CompiledExecPat {
                        pat_term: v.clone(),
                        skel_pat: "_".into(),
                        skel_irrefutable: true,
                        wit_eqs: vec![format!("({v} = ({scrut_term}))")],
                        bindings: vec![(*name, v, pat_ty)],
                        has_uninhabited_binder,
                    })
                } else {
                    let m = self.fresh_name("pm");
                    Some(CompiledExecPat {
                        pat_term: v.clone(),
                        skel_pat: m.clone(),
                        skel_irrefutable: true,
                        wit_eqs: vec![format!("({v} = {m})")],
                        bindings: vec![(*name, v, pat_ty)],
                        has_uninhabited_binder,
                    })
                }
            }

            Pattern::BoolLit { value, .. } => {
                let lit = if *value { "true" } else { "false" };
                Some(CompiledExecPat {
                    pat_term: lit.into(),
                    skel_pat: lit.into(),
                    skel_irrefutable: false,
                    wit_eqs: Vec::new(),
                    bindings: Vec::new(),
                    has_uninhabited_binder: false,
                })
            }

            Pattern::IntLit {
                base, neg, span, ..
            } => {
                let lit = parse_int_pattern_lean(self.sources, *span, *base, *neg);
                Some(CompiledExecPat {
                    pat_term: lit,
                    skel_pat: "_".into(),
                    skel_irrefutable: true,
                    wit_eqs: Vec::new(),
                    bindings: Vec::new(),
                    has_uninhabited_binder: false,
                })
            }

            Pattern::Tuple { elems, .. } => {
                if elems.is_empty() {
                    return Some(CompiledExecPat {
                        pat_term: "()".into(),
                        skel_pat: "()".into(),
                        skel_irrefutable: true,
                        wit_eqs: Vec::new(),
                        bindings: Vec::new(),
                        has_uninhabited_binder: false,
                    });
                }
                if elems.len() == 1 {
                    let elem_ty = match &pat_ty {
                        Ty::Tuple(ts) if ts.len() == 1 => ts[0].clone(),
                        _ => pat_ty,
                    };
                    return self
                        .compile_exec_pattern_rec(&elems[0], &elem_ty, scrut_term, top_level);
                }
                let Ty::Tuple(ts) = &pat_ty else {
                    return None;
                };
                if ts.len() != elems.len() {
                    return None;
                }
                let mut child_terms = Vec::with_capacity(elems.len());
                let mut child_skels = Vec::with_capacity(elems.len());
                let mut skel_irrefutable = true;
                let mut wit_eqs = Vec::new();
                let mut bindings = Vec::new();
                let mut has_uninhabited_binder = false;
                for (ep, et) in elems.iter().zip(ts.iter()) {
                    let c = self.compile_exec_pattern_rec(ep, et, scrut_term, false)?;
                    child_terms.push(c.pat_term);
                    child_skels.push(c.skel_pat);
                    skel_irrefutable &= c.skel_irrefutable;
                    wit_eqs.extend(c.wit_eqs);
                    bindings.extend(c.bindings);
                    has_uninhabited_binder |= c.has_uninhabited_binder;
                }
                Some(CompiledExecPat {
                    pat_term: tuple_ctor_lean(&child_terms),
                    skel_pat: tuple_pat_lean(&child_skels),
                    skel_irrefutable,
                    wit_eqs,
                    bindings,
                    has_uninhabited_binder,
                })
            }

            Pattern::Variant { fields, span, .. } => {
                let &(eid, v_idx) = self.sema.pat_variants.get(span)?;
                let ctor = self.lean_variant_ctor(eid, v_idx)?;
                let edef = self.sema.symbols.enums.get(eid.0 as usize)?;
                let vdef = edef.variants.get(v_idx as usize)?;
                if fields.len() != vdef.fields.len() {
                    return None;
                }
                let (is_view, enum_args, enum_cargs) = match &pat_ty {
                    Ty::Enum(_, args, cargs) => (false, args.as_slice(), cargs.as_slice()),
                    Ty::EnumView(_, args, cargs) => (true, args.as_slice(), cargs.as_slice()),
                    _ => return None,
                };
                let is_single_variant = edef.variants.len() == 1;
                let field_tys: Vec<Ty> = vdef
                    .fields
                    .iter()
                    .map(|fty| {
                        let sub = fty.subst(enum_args, enum_cargs);
                        if is_view { sub.view_sort() } else { sub }
                    })
                    .collect();
                let mut child_terms = Vec::with_capacity(fields.len());
                let mut child_skels = Vec::with_capacity(fields.len());
                let mut skel_irrefutable = is_single_variant;
                let mut wit_eqs = Vec::new();
                let mut bindings = Vec::new();
                let mut has_uninhabited_binder = false;
                for (fp, fty) in fields.iter().zip(field_tys.iter()) {
                    let c = self.compile_exec_pattern_rec(fp, fty, scrut_term, false)?;
                    child_terms.push(c.pat_term);
                    child_skels.push(c.skel_pat);
                    skel_irrefutable &= c.skel_irrefutable;
                    wit_eqs.extend(c.wit_eqs);
                    bindings.extend(c.bindings);
                    has_uninhabited_binder |= c.has_uninhabited_binder;
                }
                let pat_term = self.lean_variant_ctor_app(eid, v_idx, enum_args, &child_terms)?;
                let skel_pat = if child_skels.is_empty() {
                    ctor
                } else {
                    format!("({ctor} {})", child_skels.join(" "))
                };
                Some(CompiledExecPat {
                    pat_term,
                    skel_pat,
                    skel_irrefutable,
                    wit_eqs,
                    bindings,
                    has_uninhabited_binder,
                })
            }
        }
    }

    pub(super) fn compile_exec_pattern(
        &mut self,
        pat: &Pattern,
        scrut_ty: &Ty,
        scrut_term: &str,
    ) -> Option<PreparedExecArm> {
        let compiled = self.compile_exec_pattern_rec(pat, scrut_ty, scrut_term, true)?;
        let wit_hyp = if compiled.wit_eqs.is_empty() {
            None
        } else if matches!(pat, Pattern::Ident { .. }) {
            Some(compiled.wit_eqs[0].clone())
        } else {
            let eqs = conjoin_props(&compiled.wit_eqs);
            if compiled.skel_irrefutable {
                Some(format!(
                    "(match (generalizing := false) ({scrut_term}) with | {} => ({eqs}))",
                    compiled.skel_pat
                ))
            } else {
                Some(format!(
                    "(match (generalizing := false) ({scrut_term}) with | {} => ({eqs}) | _ => True)",
                    compiled.skel_pat
                ))
            }
        };
        let raw_cond = if matches!(pat, Pattern::Wildcard { .. } | Pattern::Ident { .. }) {
            "True".to_string()
        } else {
            format!("(({scrut_term}) = ({}))", compiled.pat_term)
        };
        Some(PreparedExecArm {
            wit_hyp,
            raw_cond,
            bindings: compiled.bindings,
            has_uninhabited_binder: compiled.has_uninhabited_binder,
        })
    }

    pub(super) fn gen_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        match_ty: &Ty,
        ensures: &[(&Expr, Span)],
    ) -> Option<String> {
        let scrut_term = self.gen_expr(scrutinee, ensures);
        let raw_scrut_ty = self
            .sema
            .expr_types
            .get(&scrutinee.id())
            .cloned()
            .unwrap_or(Ty::Error);
        let scrut_ty = unwrap_ref_ty(&raw_scrut_ty);
        let mut scrut_supported =
            scrut_term.is_some() && self.lean_type_for(&scrut_ty).is_some_and(|lt| lt != "Prop");

        let saved_vars = self.var_expr.clone();
        let saved_var_types = self.var_types.clone();

        struct SurvivingArm {
            eff_cond: String,
            new_hyps: Vec<String>,
            vars: HashMap<Symbol, String>,
            val: Option<String>,
        }

        let mut prior_neg_conds: Vec<String> = Vec::new();
        let mut surviving_arms: Vec<SurvivingArm> = Vec::new();
        let mut any_arm_modified_vars: Vec<Symbol> = Vec::new();

        for arm in arms {
            let arm_binders_len = self.binders.len();
            let pre_wit_hyps_len = self.hyps.len();

            self.var_expr = saved_vars.clone();
            self.var_types = saved_var_types.clone();

            let mut prepared = None;
            if scrut_supported && let Some(st) = scrut_term.as_deref() {
                if let Some(p) = self.compile_exec_pattern(&arm.pat, &scrut_ty, st) {
                    prepared = Some(p);
                } else {
                    self.binders.truncate(arm_binders_len);
                    self.hyps.truncate(pre_wit_hyps_len);
                    scrut_supported = false;
                }
            }

            let has_uninhabited = prepared.as_ref().is_some_and(|p| p.has_uninhabited_binder);

            // Push witness hypothesis before arm branching (kept across arms if binders are inhabited).
            if let Some(prep) = &prepared
                && let Some(wh) = &prep.wit_hyp
            {
                self.hyps.push(wh.clone());
            }
            let arm_base_hyps_len = if has_uninhabited {
                pre_wit_hyps_len
            } else {
                self.hyps.len()
            };

            let eff_cond = if let Some(prep) = &prepared {
                let mut parts = prior_neg_conds.clone();
                if prep.raw_cond != "True" {
                    parts.push(prep.raw_cond.clone());
                }
                conjoin_props(&parts)
            } else {
                "True".to_string()
            };

            if prepared.is_some() && eff_cond != "True" {
                self.hyps.push(eff_cond.clone());
            }

            // Bind pattern variables (or shadow outer names when unsupported so arm doesn't read outer var).
            if let Some(prep) = &prepared {
                for (sym, lean_v, bty) in &prep.bindings {
                    self.var_types.insert(*sym, bty.clone());
                    self.var_expr.insert(*sym, lean_v.clone());
                }
            } else {
                let mut pat_syms = Vec::new();
                collect_pattern_bound_syms(&arm.pat, &mut pat_syms);
                for sym in pat_syms {
                    self.var_expr.remove(&sym);
                }
            }

            let arm_hyp_start = self.hyps.len();
            let arm_val = self.gen_expr(&arm.body, ensures);
            let arm_new_hyps: Vec<String> = self.hyps.drain(arm_hyp_start..).collect();
            self.hyps.truncate(arm_base_hyps_len);

            let arm_vars = self.var_expr.clone();
            let arm_returns = expr_always_returns(&arm.body);

            if has_uninhabited {
                self.binders.truncate(arm_binders_len);
                self.hyps.truncate(pre_wit_hyps_len);
            } else if let Some(prep) = &prepared {
                if prep.raw_cond == "True" {
                    prior_neg_conds.push("False".into());
                } else {
                    prior_neg_conds.push(format!("(¬({}))", prep.raw_cond));
                }
            }

            if !arm_returns && !has_uninhabited {
                for (&sym, old_v) in &saved_vars {
                    if arm_vars.get(&sym) != Some(old_v) && !any_arm_modified_vars.contains(&sym) {
                        any_arm_modified_vars.push(sym);
                    }
                }
                surviving_arms.push(SurvivingArm {
                    eff_cond,
                    new_hyps: arm_new_hyps,
                    vars: arm_vars,
                    val: arm_val,
                });
            }
        }

        // Restore outer `var_types` and `var_expr` before applying join.
        self.var_types = saved_var_types;
        self.var_expr = saved_vars.clone();

        // 0 surviving arms: control never reaches post-match point.
        if surviving_arms.is_empty() {
            return None;
        }

        // Unsupported scrutinee: drop all modified outer vars and return `None` (strict E0501).
        if !scrut_supported {
            for sym in any_arm_modified_vars {
                self.var_expr.remove(&sym);
            }
            return None;
        }

        // 1 surviving arm: direct guard-clause propagation!
        if surviving_arms.len() == 1 {
            let arm = surviving_arms.pop().unwrap();
            if arm.eff_cond != "True" {
                self.hyps.push(arm.eff_cond);
            }
            self.hyps.extend(arm.new_hyps);
            for (&sym, old_v) in &saved_vars {
                if arm.vars.get(&sym) != Some(old_v) {
                    if let Some(av) = arm.vars.get(&sym) {
                        self.var_expr.insert(sym, av.clone());
                    } else {
                        self.var_expr.remove(&sym);
                    }
                }
            }
            return arm.val;
        }

        // >= 2 surviving arms: push surviving-arms disjunction, lift arm hypotheses,
        // and join modified outer variables & match result value via guarded implications.
        let surv_conds: Vec<String> = surviving_arms.iter().map(|a| a.eff_cond.clone()).collect();
        self.hyps.push(disjoin_props(&surv_conds));

        for arm in &surviving_arms {
            for h in &arm.new_hyps {
                self.hyps.push(format!("(({}) → ({h}))", arm.eff_cond));
            }
        }

        let mut join_vars: Vec<(Symbol, String)> = saved_vars
            .iter()
            .map(|(&sym, old_v)| (sym, old_v.clone()))
            .collect();
        join_vars.sort_unstable_by(|(a, _), (b, _)| {
            self.interner.resolve(*a).cmp(self.interner.resolve(*b))
        });
        for (sym, old_v) in join_vars {
            let modified = surviving_arms
                .iter()
                .any(|a| a.vars.get(&sym) != Some(&old_v));
            if modified {
                let ty = self.var_types.get(&sym).cloned().unwrap_or(Ty::Error);
                if let Some(lean_ty) = self.lean_type_for(&ty)
                    && lean_ty != "Prop"
                    && !matches!(ty, Ty::Unit | Ty::Never)
                {
                    let joined = self.fresh_name(self.interner.resolve(sym));
                    self.binders.push((joined.clone(), lean_ty));
                    self.push_type_bounds(&ty, &joined);
                    for arm in &surviving_arms {
                        if let Some(av) = arm.vars.get(&sym) {
                            self.hyps
                                .push(format!("(({}) → ({joined} = ({av})))", arm.eff_cond));
                        }
                    }
                    self.var_expr.insert(sym, joined);
                } else {
                    self.var_expr.remove(&sym);
                }
            }
        }

        if let Some(joined_val) = self.fresh_bounded_binder("match_val", match_ty) {
            for arm in &surviving_arms {
                if let Some(av) = &arm.val {
                    self.hyps
                        .push(format!("(({}) → ({joined_val} = ({av})))", arm.eff_cond));
                }
            }
            return Some(joined_val);
        }

        if matches!(match_ty, Ty::Unit) {
            return Some("()".into());
        }

        None
    }
}

struct CompiledExecPat {
    pat_term: String,
    skel_pat: String,
    skel_irrefutable: bool,
    wit_eqs: Vec<String>,
    bindings: Vec<(Symbol, String, Ty)>,
    has_uninhabited_binder: bool,
}

pub(super) struct PreparedExecArm {
    pub(super) wit_hyp: Option<String>,
    pub(super) raw_cond: String,
    pub(super) bindings: Vec<(Symbol, String, Ty)>,
    pub(super) has_uninhabited_binder: bool,
}

pub(super) fn collect_pattern_bound_syms(pat: &Pattern, out: &mut Vec<Symbol>) {
    match pat {
        Pattern::Ident { name, .. } => {
            if !out.contains(name) {
                out.push(*name);
            }
        }
        Pattern::Variant { fields, .. } => {
            for f in fields {
                collect_pattern_bound_syms(f, out);
            }
        }
        Pattern::Tuple { elems, .. } => {
            for e in elems {
                collect_pattern_bound_syms(e, out);
            }
        }
        Pattern::Wildcard { .. } | Pattern::BoolLit { .. } | Pattern::IntLit { .. } => {}
    }
}

pub(super) fn parse_int_pattern_lean(
    sources: &dyn SourceProvider,
    span: Span,
    base: IntBase,
    neg: bool,
) -> String {
    let raw = sources.slice_span(span);
    let without_neg = if neg {
        raw.trim_start()
            .strip_prefix('-')
            .unwrap_or(raw)
            .trim_start()
    } else {
        raw.trim()
    };
    let mut stripped = without_neg;
    for suf in [
        "usize", "isize", "u64", "u32", "u16", "u8", "i64", "i32", "i16", "i8", "int", "nat",
    ] {
        if let Some(p) = stripped.strip_suffix(suf) {
            stripped = p.trim_end_matches('_');
            break;
        }
    }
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
    let mag = u128::from_str_radix(&digits, base as u32).unwrap_or(0);
    if neg && mag != 0 {
        format!("(-({mag}))")
    } else {
        mag.to_string()
    }
}
