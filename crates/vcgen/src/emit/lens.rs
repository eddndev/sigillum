use diagnostics::Span;
use lexer::Symbol;
use parser::{AssignOp, Expr, UnaryOp};
use sema::{Signedness, StructId, Ty};

use super::adts::{lean_field_name, tuple_ctor_lean, tuple_proj_lean};
use super::{VcGen, VcKind, int_range_strings, is_seq_like, unwrap_ref_ty};

impl<'a> VcGen<'a> {
    pub(super) fn eval_place_lens(
        &mut self,
        place: &Expr,
        ensures: &[(&Expr, Span)],
    ) -> Option<EvaluatedPlace> {
        enum RawStep<'e> {
            Field(Symbol),
            TupleIdx(u32),
            Index(&'e Expr, Span),
        }

        let mut raw_steps = Vec::new();
        let mut cur = place;
        let root_sym = loop {
            match cur {
                Expr::Unary {
                    op: UnaryOp::Deref,
                    operand,
                    ..
                } => {
                    if matches!(
                        self.sema.expr_types.get(&operand.id()),
                        Some(Ty::RawPtr { .. })
                    ) || matches!(self.place_ty_expr(operand), Ty::RawPtr { .. })
                    {
                        return None;
                    }
                    cur = operand;
                }
                Expr::FieldAccess { target, field, .. } => {
                    raw_steps.push(RawStep::Field(*field));
                    cur = target;
                }
                Expr::TupleIndex { target, index, .. } => {
                    raw_steps.push(RawStep::TupleIdx(*index));
                    cur = target;
                }
                Expr::Index {
                    target,
                    index,
                    span,
                    ..
                } => {
                    raw_steps.push(RawStep::Index(index, *span));
                    cur = target;
                }
                Expr::Path { segments, .. } if segments.len() == 1 => break segments[0],
                _ => return None,
            }
        };
        raw_steps.reverse();

        let mut cur_term = self.var_expr.get(&root_sym).cloned();
        let mut cur_ty = self.var_types.get(&root_sym).cloned().unwrap_or(Ty::Error);
        let mut exact =
            cur_term.is_some() && self.lean_type_for(&cur_ty).is_some_and(|lt| lt != "Prop");
        let mut steps = Vec::with_capacity(raw_steps.len());

        for step in raw_steps {
            match step {
                RawStep::Field(field) => {
                    let unwrapped = unwrap_ref_ty(&cur_ty);
                    let (is_view, sid_opt, args, cargs) = match &unwrapped {
                        Ty::Struct(sid, args, cargs) => {
                            (false, Some(*sid), args.as_slice(), cargs.as_slice())
                        }
                        Ty::StructView(sid, args, cargs) => {
                            (true, Some(*sid), args.as_slice(), cargs.as_slice())
                        }
                        _ => (false, None, &[][..], &[][..]),
                    };
                    let lean_field = lean_field_name(self.interner.resolve(field));
                    if let Some(sid) = sid_opt
                        && self.emitted_structs.contains(&sid)
                        && let Some(lean_struct_ty) = self.lean_type_for(&unwrapped)
                        && let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize)
                        && let Some(fdef) = sdef.fields.iter().find(|f| f.name == field)
                    {
                        let sub = fdef.ty.subst(args, cargs);
                        cur_ty = if is_view { sub.view_sort() } else { sub };
                        cur_term = cur_term.map(|ct| format!("({ct}).{lean_field}"));
                        if cur_term.is_none() {
                            exact = false;
                        }
                        steps.push(LensStep::Field {
                            struct_id: sid,
                            lean_struct_ty,
                            lean_field,
                        });
                    } else {
                        exact = false;
                        cur_term = None;
                        cur_ty = Ty::Error;
                        steps.push(LensStep::Opaque);
                    }
                }
                RawStep::TupleIdx(index) => {
                    let unwrapped = unwrap_ref_ty(&cur_ty);
                    if let Ty::Tuple(elems) = unwrapped
                        && (index as usize) < elems.len()
                    {
                        let arity = elems.len();
                        cur_ty = elems[index as usize].clone();
                        cur_term = cur_term.map(|ct| tuple_proj_lean(&ct, index as usize, arity));
                        if cur_term.is_none() {
                            exact = false;
                        }
                        steps.push(LensStep::TupleIdx {
                            index: index as usize,
                            arity,
                        });
                    } else {
                        exact = false;
                        cur_term = None;
                        cur_ty = Ty::Error;
                        steps.push(LensStep::Opaque);
                    }
                }
                RawStep::Index(index_expr, idx_span) => {
                    if let Expr::Range {
                        start,
                        end,
                        inclusive,
                        ..
                    } = index_expr
                    {
                        let lo_term = match start {
                            Some(s) => self.gen_expr(s, ensures),
                            None => Some("0".into()),
                        };
                        let hi_term = match end {
                            Some(e) => self.gen_expr(e, ensures).map(|e_t| {
                                if *inclusive {
                                    format!("(({e_t}) + 1)")
                                } else {
                                    e_t
                                }
                            }),
                            None => cur_term.as_ref().map(|seq_t| format!("({seq_t}).len")),
                        };
                        cur_ty = match unwrap_ref_ty(&cur_ty) {
                            Ty::Slice(elem) | Ty::Array(elem, _) | Ty::Seq(elem) => Ty::Slice(elem),
                            _ => Ty::Error,
                        };
                        if let (Some(seq_t), Some(lo_t), Some(hi_t)) =
                            (cur_term.take(), lo_term, hi_term)
                        {
                            self.push_vc(
                                VcKind::SliceBounds,
                                "sub-slice range within slice/array bounds",
                                idx_span,
                                format!(
                                    "(0 <= ({lo_t}) ∧ ({lo_t}) <= ({hi_t}) ∧ ({hi_t}) <= ({seq_t}).len)"
                                ),
                            );
                            if let Some(fresh) = self.fresh_bounded_binder("subslice", &cur_ty) {
                                self.hyps.push(format!(
                                    "({fresh} = (Seq.subslice ({seq_t}) ({lo_t}) ({hi_t})))"
                                ));
                                cur_term = Some(fresh);
                            } else {
                                cur_term = None;
                            }
                        } else {
                            self.push_unsupported(
                                VcKind::SliceBounds,
                                "sub-slice range within slice/array bounds",
                                idx_span,
                                "cannot translate slice/array or sub-slice bounds into Lean 4 term",
                            );
                            cur_term = self.fresh_bounded_binder("subslice", &cur_ty);
                        }
                        exact = false;
                        steps.push(LensStep::Opaque);
                    } else {
                        let idx_term = self.gen_expr(index_expr, ensures);
                        if let (Some(seq_t), Some(idx_t)) = (&cur_term, &idx_term) {
                            self.push_vc(
                                VcKind::SliceBounds,
                                "store index within slice/array bounds",
                                idx_span,
                                format!("(0 <= ({idx_t}) ∧ ({idx_t}) < ({seq_t}).len)"),
                            );
                        } else {
                            self.push_unsupported(
                                VcKind::SliceBounds,
                                "store index within slice/array bounds",
                                idx_span,
                                "cannot translate slice/array or index into Lean 4 term",
                            );
                        }
                        cur_ty = match unwrap_ref_ty(&cur_ty) {
                            Ty::Slice(elem) | Ty::Array(elem, _) | Ty::Seq(elem) => *elem,
                            _ => Ty::Error,
                        };
                        if let (Some(seq_t), Some(idx_t)) = (&cur_term, &idx_term) {
                            cur_term = Some(format!("(Seq.get ({seq_t}) ({idx_t}))"));
                        } else {
                            exact = false;
                            cur_term = None;
                        }
                        steps.push(LensStep::Index { idx_term });
                    }
                }
            }
        }

        Some(EvaluatedPlace {
            root_sym,
            steps,
            leaf_term: cur_term,
            exact,
        })
    }

    fn rebuild_updated_root(
        &self,
        root_sym: Symbol,
        steps: &[LensStep],
        new_leaf: &str,
    ) -> Option<String> {
        let mut containers = Vec::with_capacity(steps.len());
        let mut cur = self.var_expr.get(&root_sym)?.clone();
        for step in steps {
            containers.push(cur.clone());
            cur = match step {
                LensStep::Field {
                    struct_id,
                    lean_field,
                    ..
                } => {
                    if !self.emitted_structs.contains(struct_id) {
                        return None;
                    }
                    format!("({cur}).{lean_field}")
                }
                LensStep::TupleIdx { index, arity } => tuple_proj_lean(&cur, *index, *arity),
                LensStep::Index { idx_term } => {
                    let idx_t = idx_term.as_deref()?;
                    format!("(Seq.get ({cur}) ({idx_t}))")
                }
                LensStep::Opaque => return None,
            };
        }

        let mut cur_new = new_leaf.to_string();
        for (step, container) in steps.iter().zip(containers.iter()).rev() {
            match step {
                LensStep::Field {
                    lean_struct_ty,
                    lean_field,
                    ..
                } => {
                    cur_new = format!(
                        "({{ ({container}) with {lean_field} := ({cur_new}) : {lean_struct_ty} }})"
                    );
                }
                LensStep::TupleIdx { index, arity } => {
                    if *arity > 1 {
                        let mut elems = Vec::with_capacity(*arity);
                        for j in 0..*arity {
                            if j == *index {
                                elems.push(cur_new.clone());
                            } else {
                                elems.push(tuple_proj_lean(container, j, *arity));
                            }
                        }
                        cur_new = tuple_ctor_lean(&elems);
                    }
                }
                LensStep::Index { idx_term } => {
                    let idx_t = idx_term.as_deref()?;
                    cur_new = format!("(Seq.set ({container}) ({idx_t}) ({cur_new}))");
                }
                LensStep::Opaque => return None,
            }
        }
        Some(cur_new)
    }

    pub(super) fn commit_place_update(&mut self, place: &EvaluatedPlace, new_leaf: Option<String>) {
        let root_sym = place.root_sym;
        let root_ty = self.var_types.get(&root_sym).cloned().unwrap_or(Ty::Error);
        if place.steps.is_empty() {
            if let Some(lean_ty) = self.lean_type_for(&root_ty)
                && lean_ty != "Prop"
                && !matches!(root_ty, Ty::Unit | Ty::Never)
            {
                let old_expr = self.var_expr.get(&root_sym).cloned();
                let fresh = self.fresh_name(self.interner.resolve(root_sym));
                self.binders.push((fresh.clone(), lean_ty));
                if let Some(t) = new_leaf {
                    self.hyps.push(format!("({fresh} = ({t}))"));
                } else if is_seq_like(&root_ty)
                    && let Some(old_s) = old_expr
                {
                    self.hyps.push(format!("(({fresh}).len = ({old_s}).len)"));
                }
                self.push_type_bounds(&root_ty, &fresh);
                self.var_expr.insert(root_sym, fresh);
            } else {
                self.var_expr.remove(&root_sym);
            }
            return;
        }

        if place.exact
            && let Some(nl) = new_leaf.as_deref()
            && let Some(rebuilt) = self.rebuild_updated_root(root_sym, &place.steps, nl)
            && let Some(lean_ty) = self.lean_type_for(&root_ty)
            && lean_ty != "Prop"
            && !matches!(root_ty, Ty::Unit | Ty::Never)
        {
            let fresh = self.fresh_name(self.interner.resolve(root_sym));
            self.binders.push((fresh.clone(), lean_ty));
            self.hyps.push(format!("({fresh} = ({rebuilt}))"));
            self.push_type_bounds(&root_ty, &fresh);
            self.var_expr.insert(root_sym, fresh);
        } else {
            self.havoc_var(root_sym);
        }
    }

    pub(super) fn flush_reborrow_entries(&mut self, entries: &[ReborrowEntry]) {
        for entry in entries.iter().rev() {
            if let Some(target) = &entry.target {
                let final_val = self.var_expr.get(&entry.local_sym).cloned();
                let place = EvaluatedPlace {
                    root_sym: target.root_sym,
                    steps: target.steps.clone(),
                    leaf_term: None,
                    exact: true,
                };
                self.commit_place_update(&place, final_val);
            } else {
                for &root in &entry.havoc_roots {
                    self.havoc_var(root);
                }
            }
        }
    }

    pub(super) fn gen_assign(
        &mut self,
        op: AssignOp,
        target: &Expr,
        value: &Expr,
        span: Span,
        ensures: &[(&Expr, Span)],
    ) {
        // Detect direct reassignment of a tracked local `&mut` reborrow variable (`m = &mut other`),
        // invalidating exact write-back so all borrowed targets are soundly havoc'd on scope exit.
        if let Expr::Path { segments, .. } = target
            && segments.len() == 1
        {
            let sym = segments[0];
            let new_root = extract_mut_arg_root_var(value);
            for scope in self.reborrow_scopes.iter_mut().rev() {
                if let Some(entry) = scope.iter_mut().rev().find(|e| e.local_sym == sym) {
                    entry.target = None;
                    if let Some(nr) = new_root
                        && !entry.havoc_roots.contains(&nr)
                    {
                        entry.havoc_roots.push(nr);
                    }
                    break;
                }
            }
        }

        let target_ty = self.place_ty_expr(target);

        if let Some(place) = self.eval_place_lens(target, ensures) {
            let val_term = self.gen_expr(value, ensures);
            let new_leaf = if op == AssignOp::Assign {
                val_term
            } else {
                let has_index_step = place
                    .steps
                    .iter()
                    .any(|s| matches!(s, LensStep::Index { .. }));
                let cur_leaf = if has_index_step {
                    if let Some(lt) = &place.leaf_term {
                        if let Some(fresh) = self.fresh_bounded_binder("elem", &target_ty) {
                            self.hyps.push(format!("({fresh} = ({lt}))"));
                            Some(fresh)
                        } else {
                            Some(lt.clone())
                        }
                    } else {
                        None
                    }
                } else {
                    place.leaf_term.clone()
                };
                self.check_compound_assign_op(op, &target_ty, cur_leaf, val_term, span)
            };
            self.commit_place_update(&place, new_leaf);
        } else {
            // Non-local place (e.g. arbitrary deref): evaluate subexpressions, check compound VCs, havoc root.
            let _ = self.gen_expr(target, ensures);
            let val_term = self.gen_expr(value, ensures);
            if op != AssignOp::Assign {
                let cur = self.fresh_bounded_binder("place", &target_ty);
                let _ = self.check_compound_assign_op(op, &target_ty, cur, val_term, span);
            }
            if self.place_derefs_raw_ptr(target) {
                self.havoc_all_mut_vars();
            } else if let Some(root_sym) = extract_assigned_root_var(target) {
                self.havoc_var(root_sym);
            }
        }
    }

    pub(super) fn place_derefs_raw_ptr(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Unary {
                op: UnaryOp::Deref,
                operand,
                ..
            } => {
                matches!(
                    self.sema.expr_types.get(&operand.id()),
                    Some(Ty::RawPtr { .. })
                ) || matches!(self.place_ty_expr(operand), Ty::RawPtr { .. })
                    || self.place_derefs_raw_ptr(operand)
            }
            Expr::FieldAccess { target, .. }
            | Expr::TupleIndex { target, .. }
            | Expr::Index { target, .. } => self.place_derefs_raw_ptr(target),
            _ => false,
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
                    return self.fresh_bounded_binder("shift", target_ty);
                }
                None
            }
            AssignOp::BitAndAssign | AssignOp::BitOrAssign | AssignOp::BitXorAssign => {
                if target_ty.is_machine_int() {
                    self.fresh_bounded_binder("bitop", target_ty)
                } else {
                    None
                }
            }
            AssignOp::Assign => val,
        }
    }
}

#[derive(Clone)]
pub(super) enum LensStep {
    Field {
        struct_id: StructId,
        lean_struct_ty: String,
        lean_field: String,
    },
    TupleIdx {
        index: usize,
        arity: usize,
    },
    Index {
        idx_term: Option<String>,
    },
    Opaque,
}

pub(super) struct EvaluatedPlace {
    pub(super) root_sym: Symbol,
    pub(super) steps: Vec<LensStep>,
    pub(super) leaf_term: Option<String>,
    pub(super) exact: bool,
}

#[derive(Clone)]
pub(super) struct ReborrowTarget {
    pub(super) root_sym: Symbol,
    pub(super) steps: Vec<LensStep>,
}

#[derive(Clone)]
pub(super) struct ReborrowEntry {
    pub(super) local_sym: Symbol,
    pub(super) target: Option<ReborrowTarget>,
    pub(super) havoc_roots: Vec<Symbol>,
}

pub(super) fn extract_assigned_root_var(target: &Expr) -> Option<Symbol> {
    match target {
        Expr::Path { segments, .. } if segments.len() == 1 => Some(segments[0]),
        Expr::Unary {
            op: UnaryOp::Deref,
            operand,
            ..
        }
        | Expr::Index {
            target: operand, ..
        }
        | Expr::FieldAccess {
            target: operand, ..
        }
        | Expr::TupleIndex {
            target: operand, ..
        } => extract_assigned_root_var(operand),
        _ => None,
    }
}

pub(super) fn extract_mut_arg_root_var(expr: &Expr) -> Option<Symbol> {
    match expr {
        Expr::Path { segments, .. } if segments.len() == 1 => Some(segments[0]),
        Expr::Unary {
            op: UnaryOp::RefMut | UnaryOp::Deref,
            operand,
            ..
        }
        | Expr::FieldAccess {
            target: operand, ..
        }
        | Expr::TupleIndex {
            target: operand, ..
        }
        | Expr::Index {
            target: operand, ..
        } => extract_mut_arg_root_var(operand),
        _ => None,
    }
}
