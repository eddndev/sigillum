//! Verification Condition (VC) representation and generation from checked AST.

mod adts;
mod calls;
mod exec;
mod lens;
mod match_vc;
mod proof;
mod spec;
mod traits;
mod translate;

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use diagnostics::{SourceProvider, Span};
use lexer::{IntBase, Interner, Symbol};
use parser::{
    AxiomDecl, Block, ConstDecl, ElseBranch, Expr, ExternFnDecl, FnDecl, FnKind, Item, Program,
    Stmt, StructDecl, TheoremDecl, TraitDecl, UnaryOp,
};
use sema::{
    AxiomId, ConstId, ConstParamDef, ConstVal, DefId, EnumId, FnId, IntWidth, PtrWidth,
    ResolvedTraitImpl, SemaResult, Signedness, StructId, TheoremId, TraitId, TraitImplId, Ty,
    TypeParamDef,
};

use adts::{lean_field_name, lean_variant_name, precompute_lean_names, tuple_proj_lean};
use lens::ReborrowEntry;
use proof::collect_theorem_calls_in_block;

/// Category of a static verification obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcKind {
    ArithOverflow,
    DivByZero,
    ShiftBounds,
    CastRange,
    SliceBounds,
    Assert,
    Postcondition,
    CallPrecondition,
    CallDecreasesNonNeg,
    CallDecreasesStrict,
    LoopInvariantInit,
    LoopInvariantPreserve,
    LoopDecreasesNonNeg,
    LoopDecreasesStrict,
    TypeInvariant,
    TraitLaw,
}

/// A top-level Lean 4 declaration emitted once per module before VC theorems
/// (such as a `spec fn` definition + `grind_pattern` elimination lemma, or an `axiom`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanDecl {
    pub code: String,
    pub unfold_in_goal: Option<String>,
    pub is_recursive_spec: bool,
    pub error_anchor: Option<(String, Span)>,
}

/// A single self-contained verification condition emitted for Lean 4 discharge.
#[derive(Clone, Debug)]
pub struct Vc {
    pub id: usize,
    pub fn_name: String,
    pub kind: VcKind,
    pub label: String,
    pub span: Span,
    /// Lean 4 universally quantified variables `(name, LeanType)`.
    pub binders: Vec<(String, String)>,
    /// Logical hypotheses (`Prop` expressions in Lean 4).
    pub hypotheses: Vec<String>,
    /// Target goal (`Prop` expression in Lean 4).
    pub goal: String,
    /// If `Some(reason)`, this obligation could not be faithfully translated
    /// into the supported Lean 4 fragment and must be rejected with `E0501`
    /// rather than silently skipped.
    pub unsupported_reason: Option<String>,
    /// Shared module-level Lean declarations (`spec fn`s, `grind_pattern`s, `axiom`s).
    pub module_decls: Arc<Vec<LeanDecl>>,
    /// Extra Lean declarations emitted immediately after `theorem vc_{id}` (e.g., zero-axiom
    /// `@[instance_reducible]` trait dictionaries depending on proven law VCs).
    pub post_decls: Vec<LeanDecl>,
}

/// Generate all static verification conditions for a semantically checked program.
pub fn generate_vcs<S: SourceProvider + ?Sized>(
    program: &Program,
    sema: &SemaResult,
    sources: &S,
    interner: &Interner,
    ptr_width: PtrWidth,
) -> Vec<Vc> {
    let provider: &dyn SourceProvider = &sources;
    let fn_decls = program.collect_fn_decls();
    let extern_fn_decls: Vec<&ExternFnDecl> = program
        .collect_extern_fn_decls()
        .into_iter()
        .map(|(_, f)| f)
        .collect();
    let theorem_decls = program.collect_theorem_decls();
    let axiom_decls = program.collect_axiom_decls();
    let const_decls = program.collect_const_decls();
    let mut struct_decls = Vec::new();
    let mut trait_decls = Vec::new();
    program.visit_items(&mut |item| match item {
        Item::Struct(s) => struct_decls.push(s),
        Item::Trait(t) => trait_decls.push(t),
        _ => {}
    });

    let impl_law_proof_theorems: HashSet<TheoremId> = sema
        .symbols
        .trait_impls
        .iter()
        .flat_map(|imp| imp.law_proofs.iter().copied().flatten())
        .collect();

    let lean_names = precompute_lean_names(sema, interner);

    let mut theorem_deps: Vec<Vec<TheoremId>> = Vec::with_capacity(theorem_decls.len());
    for t in &theorem_decls {
        let mut called = Vec::new();
        collect_theorem_calls_in_block(&t.body, sema, &mut called);
        theorem_deps.push(called);
    }

    let mut runtime_indices = Vec::new();
    let mut runtime_deps: HashMap<usize, Vec<usize>> = HashMap::new();
    for (idx, f) in fn_decls.iter().enumerate() {
        if f.kind != FnKind::Spec {
            runtime_indices.push(idx);
            let mut called = Vec::new();
            let active_tps = &sema.symbols.fns[idx].type_params;
            collect_runtime_calls_in_block(&f.body, active_tps, sema, &mut called);
            runtime_deps.insert(idx, called);
        }
    }
    let mut runtime_scc_of = HashMap::new();
    if !runtime_indices.is_empty() {
        for (scc_id, comp) in tarjan_scc(&runtime_indices, &runtime_deps)
            .into_iter()
            .enumerate()
        {
            for u in comp {
                runtime_scc_of.insert(u, scc_id);
            }
        }
    }

    let mut vcgen = VcGen {
        fn_decls,
        extern_fn_decls,
        theorem_decls,
        axiom_decls,
        const_decls,
        struct_decls,
        trait_decls,
        struct_lean_names: lean_names.structs,
        enum_lean_names: lean_names.enums,
        trait_lean_names: lean_names.traits,
        trait_impl_lean_names: lean_names.trait_impls,
        spec_fn_lean_names: lean_names.spec_fns,
        axiom_lean_names: lean_names.axioms,
        struct_inv_lean_names: lean_names.struct_invs,
        theorem_deps,
        sema,
        sources: provider,
        interner,
        ptr_width,
        vcs: Vec::new(),
        module_decls: Vec::new(),
        shared_module_decls: Arc::new(Vec::new()),
        emit_decls_to_post_vc: false,
        emitted_structs: HashSet::new(),
        emitted_struct_order: Vec::new(),
        dec_eq_structs: HashSet::new(),
        inhabited_structs: HashSet::new(),
        emitted_enums: HashSet::new(),
        dec_eq_enums: HashSet::new(),
        inhabited_enums: HashSet::new(),
        emitted_traits: HashSet::new(),
        emitted_trait_impls: HashSet::new(),
        in_trait_class_def: None,
        in_trait_law_helper: None,
        emitted_inv_structs: HashSet::new(),
        untranslatable_inv_structs: HashSet::new(),
        translated_spec_fns: HashSet::new(),
        translated_axioms: HashSet::new(),
        active_rec_spec_fn: None,
        runtime_scc_of,
        current_fn_idx: None,
        current_fn_decreases: None,
        current_inherited_ensures: None,
        current_theorem_id: None,
        current_type_params: Vec::new(),
        current_const_params: Vec::new(),
        fn_name: String::new(),
        binders: Vec::new(),
        hyps: Vec::new(),
        var_expr: HashMap::new(),
        var_types: HashMap::new(),
        old_expr: HashMap::new(),
        mut_vars: HashSet::new(),
        reborrow_scopes: Vec::new(),
        loop_modified_stack: Vec::new(),
        fresh_counter: 0,
        const_depth: Cell::new(0),
    };

    // Pass 0: Emit acyclic supported `struct` and `enum` declarations in unified topological order.
    vcgen.emit_all_adts();

    // Pass 1a-pre: Emit standalone non-trait `spec fn` declarations before trait classes.
    let (mut deferred_rec_spec_fns, remaining_spec_sccs) = vcgen.emit_spec_fns_pre_traits();

    // Pass 1b-traits: Emit trait `class` declarations, `law_helper` theorems, and `grind_pattern`s.
    vcgen.emit_all_trait_classes();

    // Pass 1a-post: Emit trait-using & impl `spec fn` declarations (deferring any that need
    // concrete with-law trait impl dictionaries until after Pass 2b).
    let (more_rec, deferred_post_impl_sccs) = vcgen.emit_spec_fns_post_traits(remaining_spec_sccs);
    deferred_rec_spec_fns.extend(more_rec);

    // Pass 1c: Emit struct representation invariant predicates (`spec_inv_<S>`) in topological struct order.
    vcgen.emit_all_struct_invariants();

    // Pass 2a: Emit `axiom` declarations not needing concrete with-law trait impl dictionaries.
    let mut deferred_post_impl_axioms = Vec::new();
    for ax_idx in 0..vcgen.axiom_decls.len() {
        if vcgen.axiom_needs_post_impl(ax_idx) {
            deferred_post_impl_axioms.push(ax_idx);
        } else {
            vcgen.emit_axiom(ax_idx);
        }
    }

    // Pass 2b: Emit trait `impl` law VCs (`VcKind::TraitLaw`) and zero-axiom
    // `@[instance_reducible]` dictionaries (in `post_decls` of each impl's last law VC,
    // or `module_decls` for 0-law traits).
    vcgen.emit_all_trait_impls();

    // Pass 2c: Emit any `spec fn`s or `axiom`s that referenced concrete with-law trait impls.
    if !deferred_post_impl_sccs.is_empty() || !deferred_post_impl_axioms.is_empty() {
        vcgen.emit_decls_to_post_vc = true;
        let post_rec = vcgen.emit_spec_fn_sccs(deferred_post_impl_sccs);
        deferred_rec_spec_fns.extend(post_rec);
        for ax_idx in deferred_post_impl_axioms {
            vcgen.emit_axiom(ax_idx);
        }
        vcgen.emit_decls_to_post_vc = false;
    }

    // Freeze shared module declarations so every emitted VC shares a single `Arc`.
    let shared_decls = Arc::new(std::mem::take(&mut vcgen.module_decls));
    vcgen.shared_module_decls = Arc::clone(&shared_decls);

    // Pass 1d: Generate deferred termination VCs for recursive `spec fn`s.
    for (fn_idx, dec_expr, dec_str) in deferred_rec_spec_fns {
        vcgen.gen_spec_fn_termination_vcs(fn_idx, dec_expr, &dec_str);
    }

    // Pass 3: Prove every top-level `theorem`'s `ensures` clauses (skipping trait impl law proofs
    // which were already proven and bound into their dictionaries in Pass 2b).
    for thm_idx in 0..vcgen.theorem_decls.len() {
        if !impl_law_proof_theorems.contains(&TheoremId(thm_idx as u32)) {
            vcgen.gen_theorem(thm_idx);
        }
    }

    // Pass 4: Generate VCs for every runtime (`Exec` / `Sealed`) function.
    for fn_idx in 0..vcgen.fn_decls.len() {
        if vcgen.fn_decls[fn_idx].kind != FnKind::Spec {
            vcgen.gen_fn(fn_idx);
        }
    }

    // Ensure VCs pushed during pre-passes also carry the finalized `module_decls`.
    for vc in &mut vcgen.vcs {
        vc.module_decls = Arc::clone(&shared_decls);
    }

    vcgen.vcs
}

struct TranslateEnv<'a> {
    var_expr: &'a HashMap<Symbol, String>,
    old_expr: &'a HashMap<Symbol, String>,
    result_term: Option<&'a str>,
    type_subst: &'a [Ty],
    const_subst: &'a [ConstVal],
    active_type_params: &'a [TypeParamDef],
    active_const_params: &'a [ConstParamDef],
}

#[derive(Clone)]
pub(super) struct InheritedTraitEnsures {
    pub(super) trait_id: TraitId,
    pub(super) method_idx: u32,
    pub(super) target_ty: Ty,
    pub(super) param_map: Vec<(Symbol, Symbol)>,
}

struct VcGen<'a> {
    fn_decls: Vec<&'a FnDecl>,
    extern_fn_decls: Vec<&'a ExternFnDecl>,
    theorem_decls: Vec<&'a TheoremDecl>,
    axiom_decls: Vec<&'a AxiomDecl>,
    const_decls: Vec<&'a ConstDecl>,
    struct_decls: Vec<&'a StructDecl>,
    trait_decls: Vec<&'a TraitDecl>,
    struct_lean_names: Vec<String>,
    enum_lean_names: Vec<String>,
    trait_lean_names: Vec<String>,
    trait_impl_lean_names: Vec<String>,
    spec_fn_lean_names: Vec<String>,
    axiom_lean_names: Vec<String>,
    struct_inv_lean_names: Vec<String>,
    theorem_deps: Vec<Vec<TheoremId>>,
    sema: &'a SemaResult,
    sources: &'a dyn SourceProvider,
    interner: &'a Interner,
    ptr_width: PtrWidth,
    vcs: Vec<Vc>,
    module_decls: Vec<LeanDecl>,
    shared_module_decls: Arc<Vec<LeanDecl>>,
    emit_decls_to_post_vc: bool,
    emitted_structs: HashSet<StructId>,
    emitted_struct_order: Vec<StructId>,
    dec_eq_structs: HashSet<StructId>,
    inhabited_structs: HashSet<StructId>,
    emitted_enums: HashSet<EnumId>,
    dec_eq_enums: HashSet<EnumId>,
    inhabited_enums: HashSet<EnumId>,
    emitted_traits: HashSet<TraitId>,
    emitted_trait_impls: HashSet<TraitImplId>,
    in_trait_class_def: Option<TraitId>,
    in_trait_law_helper: Option<TraitId>,
    emitted_inv_structs: HashSet<StructId>,
    untranslatable_inv_structs: HashSet<StructId>,
    translated_spec_fns: HashSet<FnId>,
    translated_axioms: HashSet<AxiomId>,
    active_rec_spec_fn: Option<FnId>,
    runtime_scc_of: HashMap<usize, usize>,
    current_fn_idx: Option<usize>,
    current_fn_decreases: Option<Option<String>>,
    current_inherited_ensures: Option<InheritedTraitEnsures>,
    current_theorem_id: Option<TheoremId>,
    current_type_params: Vec<TypeParamDef>,
    current_const_params: Vec<ConstParamDef>,
    fn_name: String,
    binders: Vec<(String, String)>,
    hyps: Vec<String>,
    /// Current symbolic Lean term for each runtime/spec variable name.
    var_expr: HashMap<Symbol, String>,
    /// Underlying value type for each variable (for `&mut T`, stores `T`).
    var_types: HashMap<Symbol, Ty>,
    /// Entry-state symbolic Lean term for `old(...)`.
    old_expr: HashMap<Symbol, String>,
    /// All mutable (`mut`) locals and `&mut` parameters of the current function,
    /// used to soundly havoc potentially aliased state across raw `*mut` writes/calls.
    mut_vars: HashSet<Symbol>,
    /// Active block-scoped `&mut` reborrows whose mutations flush back into their target on exit.
    reborrow_scopes: Vec<Vec<ReborrowEntry>>,
    /// Active loop modified variables with representation invariants (checked on `break`/`continue`).
    loop_modified_stack: Vec<Vec<Symbol>>,
    fresh_counter: usize,
    const_depth: Cell<usize>,
}

impl<'a> VcGen<'a> {
    fn translate_const_term(&self, cid: ConstId) -> Option<String> {
        let depth = self.const_depth.get();
        if depth >= 16 {
            return None;
        }
        let cdecl = self.const_decls.get(cid.0 as usize)?;
        let empty_vars = HashMap::new();
        let empty_env = TranslateEnv {
            var_expr: &empty_vars,
            old_expr: &empty_vars,
            result_term: None,
            type_subst: &[],
            const_subst: &[],
            active_type_params: &[],
            active_const_params: &[],
        };
        self.const_depth.set(depth + 1);
        let res = self.translate_term_in(&cdecl.value, &empty_env, false);
        self.const_depth.set(depth);
        res
    }

    fn const_val_lean_term(&self, cv: &ConstVal, const_subst: &[ConstVal]) -> Option<String> {
        match cv.subst(const_subst) {
            ConstVal::Value(n) => Some(n.to_string()),
            ConstVal::Param { index, .. } => Some(format!("c_{index}")),
            ConstVal::Error => None,
        }
    }

    fn fresh_name(&mut self, prefix: &str) -> String {
        let n = self.fresh_counter;
        self.fresh_counter += 1;
        format!("_{prefix}_{n}")
    }

    fn current_env<'b>(&'b self, result_term: Option<&'b str>) -> TranslateEnv<'b> {
        TranslateEnv {
            var_expr: &self.var_expr,
            old_expr: &self.old_expr,
            result_term,
            type_subst: &[],
            const_subst: &[],
            active_type_params: &self.current_type_params,
            active_const_params: &self.current_const_params,
        }
    }

    fn push_emitted_decl(&mut self, decl: LeanDecl) {
        if self.emit_decls_to_post_vc
            && let Some(last_vc) = self
                .vcs
                .iter_mut()
                .rev()
                .find(|vc| vc.unsupported_reason.is_none())
        {
            last_vc.post_decls.push(decl);
        } else {
            self.module_decls.push(decl);
        }
    }

    fn push_type_param_binders(&mut self, type_params: &[TypeParamDef]) {
        for i in 0..type_params.len() {
            self.binders.push((format!("T_{i}"), "Type".into()));
            self.binders
                .push((String::new(), format!("Inhabited T_{i}")));
        }
    }

    fn push_trait_bound_binders(&mut self, type_params: &[TypeParamDef]) {
        for (i, tp) in type_params.iter().enumerate() {
            for &tid in &tp.bounds {
                if self.emitted_traits.contains(&tid)
                    && let Some(trait_lean) = self.trait_lean_names.get(tid.0 as usize)
                {
                    self.binders.push((
                        String::new(),
                        format!("inst_T_{i}_{} : {trait_lean} T_{i}", tid.0),
                    ));
                }
            }
        }
    }

    fn push_const_param_binders(&mut self, const_params: &[ConstParamDef]) {
        let (min_s, max_s) = int_range_strings(Signedness::Unsigned, IntWidth::Ptr, self.ptr_width);
        for j in 0..const_params.len() {
            let cname = format!("c_{j}");
            self.binders.push((cname.clone(), "Int".into()));
            self.hyps
                .push(format!("({min_s} <= ({cname}) ∧ ({cname}) <= {max_s})"));
        }
    }

    fn expr_ty_in(&self, expr: &Expr, env: &TranslateEnv<'_>) -> Ty {
        let raw = self
            .sema
            .expr_types
            .get(&expr.id())
            .cloned()
            .unwrap_or(Ty::Error);
        if env.type_subst.is_empty() && env.const_subst.is_empty() {
            raw
        } else {
            raw.subst(env.type_subst, env.const_subst)
        }
    }

    fn expr_type_args_for(
        &self,
        expr: &Expr,
        type_subst: &[Ty],
        const_subst: &[ConstVal],
    ) -> Vec<Ty> {
        let raw = if let Some(args) = self.sema.expr_type_args.get(&expr.id()) {
            args.clone()
        } else if let Some(ty) = self.sema.expr_types.get(&expr.id()) {
            match unwrap_ref_ty(ty) {
                Ty::Struct(_, args, _)
                | Ty::StructView(_, args, _)
                | Ty::Enum(_, args, _)
                | Ty::EnumView(_, args, _) => args,
                _ => Vec::new(),
            }
        } else {
            Vec::new()
        };
        if type_subst.is_empty() && const_subst.is_empty() {
            raw
        } else {
            raw.into_iter()
                .map(|t| t.subst(type_subst, const_subst))
                .collect()
        }
    }

    fn expr_const_args_for(&self, expr: &Expr, const_subst: &[ConstVal]) -> Vec<ConstVal> {
        let raw = if let Some(args) = self.sema.expr_const_args.get(&expr.id()) {
            args.clone()
        } else if let Some(ty) = self.sema.expr_types.get(&expr.id()) {
            match unwrap_ref_ty(ty) {
                Ty::Struct(_, _, cargs)
                | Ty::StructView(_, _, cargs)
                | Ty::Enum(_, _, cargs)
                | Ty::EnumView(_, _, cargs) => cargs,
                _ => Vec::new(),
            }
        } else {
            Vec::new()
        };
        if const_subst.is_empty() {
            raw
        } else {
            raw.into_iter().map(|c| c.subst(const_subst)).collect()
        }
    }

    fn push_vc(&mut self, kind: VcKind, label: impl Into<String>, span: Span, goal: String) {
        let id = self.vcs.len();
        self.vcs.push(Vc {
            id,
            fn_name: self.fn_name.clone(),
            kind,
            label: label.into(),
            span,
            binders: self.binders.clone(),
            hypotheses: self.hyps.clone(),
            goal,
            unsupported_reason: None,
            module_decls: Arc::clone(&self.shared_module_decls),
            post_decls: Vec::new(),
        });
    }

    fn push_unsupported(
        &mut self,
        kind: VcKind,
        label: impl Into<String>,
        span: Span,
        reason: impl Into<String>,
    ) {
        let id = self.vcs.len();
        self.vcs.push(Vc {
            id,
            fn_name: self.fn_name.clone(),
            kind,
            label: label.into(),
            span,
            binders: self.binders.clone(),
            hypotheses: self.hyps.clone(),
            goal: "False".into(),
            unsupported_reason: Some(reason.into()),
            module_decls: Arc::clone(&self.shared_module_decls),
            post_decls: Vec::new(),
        });
    }

    fn int_bounds_prop(&self, ty: &Ty, term: &str) -> Option<String> {
        let Ty::Int(sign, width) = ty else {
            return None;
        };
        let (min_s, max_s) = int_range_strings(*sign, *width, self.ptr_width);
        Some(format!("({min_s} <= ({term}) ∧ ({term}) <= {max_s})"))
    }

    /// Map a Sigillum [`Ty`] to its Lean 4 representation, unwrapping references.
    ///
    /// Returns `None` for types outside the supported fragment (raw pointers,
    /// cyclic ADTs, chars, strings, etc.) or ill-kinded composites containing `Prop`.
    fn lean_type_for(&self, ty: &Ty) -> Option<String> {
        match ty {
            Ty::Int(_, _) | Ty::IntVar | Ty::MathInt | Ty::MathNat => Some("Int".into()),
            Ty::Bool => Some("Bool".into()),
            Ty::Unit | Ty::Never => Some("Unit".into()),
            Ty::Prop => Some("Prop".into()),
            Ty::Seq(elem) | Ty::Slice(elem) | Ty::Array(elem, _) => {
                if matches!(elem.as_ref(), Ty::Prop) {
                    return None;
                }
                let elem_lean = self.lean_type_for(elem)?;
                if elem_lean == "Prop" {
                    return None;
                }
                Some(format!("(Seq {elem_lean})"))
            }
            Ty::Tuple(elems) => {
                if elems.is_empty() {
                    Some("Unit".into())
                } else if elems.len() == 1 {
                    let t = self.lean_type_for(&elems[0])?;
                    if t == "Prop" { None } else { Some(t) }
                } else {
                    let mut parts = Vec::with_capacity(elems.len());
                    for e in elems {
                        let t = self.lean_type_for(e)?;
                        if t == "Prop" {
                            return None;
                        }
                        parts.push(t);
                    }
                    let mut acc = parts.last().unwrap().clone();
                    for p in parts[..parts.len() - 1].iter().rev() {
                        acc = format!("({p} × {acc})");
                    }
                    Some(acc)
                }
            }
            Ty::Param { index, .. } => Some(format!("T_{index}")),
            Ty::Struct(sid, args, _) | Ty::StructView(sid, args, _) => {
                if !self.emitted_structs.contains(sid) {
                    return None;
                }
                let sdef = self.sema.symbols.structs.get(sid.0 as usize)?;
                if args.len() != sdef.type_params.len() {
                    return None;
                }
                let lean_struct = self.struct_lean_names.get(sid.0 as usize)?;
                if args.is_empty() {
                    Some(lean_struct.clone())
                } else {
                    let mut lean_args = Vec::with_capacity(args.len());
                    for a in args {
                        let lt = self.lean_type_for(a)?;
                        if lt == "Prop" {
                            return None;
                        }
                        lean_args.push(lt);
                    }
                    Some(format!("({lean_struct} {})", lean_args.join(" ")))
                }
            }
            Ty::Enum(eid, args, _) | Ty::EnumView(eid, args, _) => {
                if !self.emitted_enums.contains(eid) {
                    return None;
                }
                let edef = self.sema.symbols.enums.get(eid.0 as usize)?;
                if args.len() != edef.type_params.len() {
                    return None;
                }
                let lean_enum = self.enum_lean_names.get(eid.0 as usize)?;
                if args.is_empty() {
                    Some(lean_enum.clone())
                } else {
                    let mut lean_args = Vec::with_capacity(args.len());
                    for a in args {
                        let lt = self.lean_type_for(a)?;
                        if lt == "Prop" {
                            return None;
                        }
                        lean_args.push(lt);
                    }
                    Some(format!("({lean_enum} {})", lean_args.join(" ")))
                }
            }
            Ty::Ref { inner, .. } => self.lean_type_for(inner),
            _ => None,
        }
    }

    fn ty_supports_dec_eq(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Int(_, _)
            | Ty::IntVar
            | Ty::MathInt
            | Ty::MathNat
            | Ty::Bool
            | Ty::Unit
            | Ty::Never
            | Ty::Param { .. } => true,
            Ty::Seq(_) | Ty::Slice(_) | Ty::Array(_, _) => false,
            Ty::Tuple(elems) => elems.iter().all(|e| self.ty_supports_dec_eq(e)),
            Ty::Struct(sid, args, _) | Ty::StructView(sid, args, _) => {
                self.dec_eq_structs.contains(sid) && args.iter().all(|a| self.ty_supports_dec_eq(a))
            }
            Ty::Enum(eid, args, _) | Ty::EnumView(eid, args, _) => {
                self.dec_eq_enums.contains(eid) && args.iter().all(|a| self.ty_supports_dec_eq(a))
            }
            Ty::Ref { inner, .. } => self.ty_supports_dec_eq(inner),
            _ => false,
        }
    }

    fn ty_is_inhabited(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Int(_, _)
            | Ty::IntVar
            | Ty::MathInt
            | Ty::MathNat
            | Ty::Bool
            | Ty::Unit
            | Ty::Param { .. } => true,
            Ty::Never => false,
            Ty::Seq(elem) | Ty::Slice(elem) | Ty::Array(elem, _) => self.ty_is_inhabited(elem),
            Ty::Tuple(elems) => elems.iter().all(|e| self.ty_is_inhabited(e)),
            Ty::Struct(sid, args, cargs) | Ty::StructView(sid, args, cargs) => {
                if !self.inhabited_structs.contains(sid) {
                    return false;
                }
                if args.is_empty() && cargs.is_empty() {
                    return true;
                }
                let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize) else {
                    return false;
                };
                sdef.fields
                    .iter()
                    .all(|f| self.ty_is_inhabited(&f.ty.subst(args, cargs)))
            }
            Ty::Enum(eid, args, cargs) | Ty::EnumView(eid, args, cargs) => {
                if !self.inhabited_enums.contains(eid) {
                    return false;
                }
                if args.is_empty() && cargs.is_empty() {
                    return true;
                }
                let Some(edef) = self.sema.symbols.enums.get(eid.0 as usize) else {
                    return false;
                };
                edef.variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .all(|fty| self.ty_is_inhabited(&fty.subst(args, cargs)))
                })
            }
            Ty::Ref { inner, .. } => self.ty_is_inhabited(inner),
            _ => false,
        }
    }

    /// Collect all recursive type-invariant hypotheses (integer ranges, `Seq.len`
    /// bounds, `Seq.elemsInRange` / `Seq.allElems`, tuple component bounds, struct
    /// field bounds, and enum variant payload bounds) for `term : ty`.
    fn collect_type_bounds(&self, ty: &Ty, term: &str, out: &mut Vec<String>) {
        self.collect_type_bounds_at(ty, term, 0, out);
    }

    fn collect_type_bounds_at(&self, ty: &Ty, term: &str, depth: usize, out: &mut Vec<String>) {
        match ty {
            Ty::Int(_, _) => {
                if let Some(b) = self.int_bounds_prop(ty, term) {
                    out.push(b);
                }
            }
            Ty::MathNat => {
                out.push(format!("(0 <= ({term}))"));
            }
            Ty::Ref { inner, .. } => {
                self.collect_type_bounds_at(inner, term, depth, out);
            }
            Ty::Slice(elem) => {
                let max_usize =
                    int_range_strings(Signedness::Unsigned, IntWidth::Ptr, self.ptr_width).1;
                out.push(format!("(0 <= ({term}).len ∧ ({term}).len <= {max_usize})"));
                self.collect_seq_elem_bounds(elem, term, depth, out);
            }
            Ty::Array(elem, cv) => {
                if let Some(n_term) = self.const_val_lean_term(cv, &[]) {
                    out.push(format!("(({term}).len = ({n_term}))"));
                }
                self.collect_seq_elem_bounds(elem, term, depth, out);
            }
            Ty::Seq(elem) => {
                out.push(format!("(0 <= ({term}).len)"));
                self.collect_seq_elem_bounds(elem, term, depth, out);
            }
            Ty::Tuple(elems) => {
                let arity = elems.len();
                if arity == 1 {
                    self.collect_type_bounds_at(&elems[0], term, depth, out);
                } else if arity >= 2 {
                    for (idx, elem_ty) in elems.iter().enumerate() {
                        let proj = tuple_proj_lean(term, idx, arity);
                        self.collect_type_bounds_at(elem_ty, &proj, depth, out);
                    }
                }
            }
            Ty::Struct(sid, args, cargs) | Ty::StructView(sid, args, cargs) => {
                if !self.emitted_structs.contains(sid) {
                    return;
                }
                let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize) else {
                    return;
                };
                for f in &sdef.fields {
                    let fname = lean_field_name(self.interner.resolve(f.name));
                    let proj = format!("({term}).{fname}");
                    let fty = f.ty.subst(args, cargs);
                    self.collect_type_bounds_at(&fty, &proj, depth + 1, out);
                }
            }
            Ty::Enum(eid, args, cargs) | Ty::EnumView(eid, args, cargs) => {
                if !self.emitted_enums.contains(eid) {
                    return;
                }
                let Some(edef) = self.sema.symbols.enums.get(eid.0 as usize) else {
                    return;
                };
                if edef.variants.is_empty() {
                    return;
                }
                let Some(lean_enum) = self.enum_lean_names.get(eid.0 as usize) else {
                    return;
                };
                let mut any_nontrivial = false;
                let mut arms = Vec::with_capacity(edef.variants.len());
                for v in &edef.variants {
                    let vname = lean_variant_name(self.interner.resolve(v.name));
                    let ctor = format!("{lean_enum}.{vname}");
                    if v.fields.is_empty() {
                        arms.push(format!("| {ctor} => (True)"));
                    } else {
                        let mut field_names = Vec::with_capacity(v.fields.len());
                        let mut field_bounds = Vec::new();
                        for (j, fty) in v.fields.iter().enumerate() {
                            let fname = format!("_f{depth}_{j}");
                            let sub_fty = fty.subst(args, cargs);
                            self.collect_type_bounds_at(
                                &sub_fty,
                                &fname,
                                depth + 1,
                                &mut field_bounds,
                            );
                            field_names.push(fname);
                        }
                        if !field_bounds.is_empty() {
                            any_nontrivial = true;
                        }
                        let body = conjoin_props(&field_bounds);
                        arms.push(format!("| {ctor} {} => ({body})", field_names.join(" ")));
                    }
                }
                if any_nontrivial {
                    out.push(format!(
                        "(match (generalizing := false) ({term}) with {})",
                        arms.join(" ")
                    ));
                }
            }
            Ty::Param { index, .. } => {
                if let Some(tp) = self.current_type_params.get(*index as usize) {
                    for &tid in &tp.bounds {
                        if self.in_trait_class_def == Some(tid) && *index == 0 {
                            out.push(format!("(wf ({term}))"));
                        } else if self.in_trait_law_helper == Some(tid) && *index == 0 {
                            if let Some(trait_lean) = self.trait_lean_names.get(tid.0 as usize) {
                                out.push(format!("(@{trait_lean}.wf T_0 inst ({term}))"));
                            }
                        } else if self.emitted_traits.contains(&tid)
                            && let Some(trait_lean) = self.trait_lean_names.get(tid.0 as usize)
                        {
                            out.push(format!(
                                "(@{trait_lean}.wf T_{index} inst_T_{index}_{} ({term}))",
                                tid.0
                            ));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_seq_elem_bounds(
        &self,
        elem: &Ty,
        seq_term: &str,
        depth: usize,
        out: &mut Vec<String>,
    ) {
        if let Ty::Int(sign, width) = elem {
            let (min_s, max_s) = int_range_strings(*sign, *width, self.ptr_width);
            out.push(format!(
                "(Seq.elemsInRange ({seq_term}) ({min_s}) ({max_s}))"
            ));
            return;
        }
        let Some(elem_lean) = self.lean_type_for(elem) else {
            return;
        };
        if elem_lean == "Prop" {
            return;
        }
        let elem_var = format!("_el_{depth}");
        let mut elem_bounds = Vec::new();
        self.collect_type_bounds_at(elem, &elem_var, depth + 1, &mut elem_bounds);
        if !elem_bounds.is_empty() {
            let body = conjoin_props(&elem_bounds);
            out.push(format!(
                "(Seq.allElems ({seq_term}) (fun ({elem_var} : {elem_lean}) => ({body})))"
            ));
        }
    }

    fn push_type_bounds(&mut self, ty: &Ty, term: &str) {
        let mut bounds = Vec::new();
        self.collect_type_bounds(ty, term, &mut bounds);
        self.hyps.extend(bounds);
    }

    /// Returns `true` if `ty` transitively mentions any `struct` with representation
    /// invariants (whether successfully emitted or untranslatable).
    pub(super) fn ty_has_any_invariant(&self, ty: &Ty) -> bool {
        if self.emitted_inv_structs.is_empty() && self.untranslatable_inv_structs.is_empty() {
            return false;
        }
        let mut seen_structs = HashSet::new();
        let mut seen_enums = HashSet::new();
        self.ty_has_any_invariant_rec(ty, &mut seen_structs, &mut seen_enums)
    }

    fn ty_has_any_invariant_rec(
        &self,
        ty: &Ty,
        seen_structs: &mut HashSet<StructId>,
        seen_enums: &mut HashSet<EnumId>,
    ) -> bool {
        match ty {
            Ty::Ref { inner, .. } | Ty::Seq(inner) | Ty::Slice(inner) | Ty::Array(inner, _) => {
                self.ty_has_any_invariant_rec(inner, seen_structs, seen_enums)
            }
            Ty::Tuple(elems) => elems
                .iter()
                .any(|e| self.ty_has_any_invariant_rec(e, seen_structs, seen_enums)),
            Ty::Struct(sid, args, cargs) | Ty::StructView(sid, args, cargs) => {
                if self.emitted_inv_structs.contains(sid)
                    || self.untranslatable_inv_structs.contains(sid)
                {
                    return true;
                }
                if args
                    .iter()
                    .any(|a| self.ty_has_any_invariant_rec(a, seen_structs, seen_enums))
                {
                    return true;
                }
                if !seen_structs.insert(*sid) {
                    return false;
                }
                let found = self
                    .sema
                    .symbols
                    .structs
                    .get(sid.0 as usize)
                    .is_some_and(|sdef| {
                        sdef.fields.iter().any(|f| {
                            let fty = f.ty.subst(args, cargs);
                            self.ty_has_any_invariant_rec(&fty, seen_structs, seen_enums)
                        })
                    });
                seen_structs.remove(sid);
                found
            }
            Ty::Enum(eid, args, cargs) | Ty::EnumView(eid, args, cargs) => {
                if args
                    .iter()
                    .any(|a| self.ty_has_any_invariant_rec(a, seen_structs, seen_enums))
                {
                    return true;
                }
                if !seen_enums.insert(*eid) {
                    return false;
                }
                let found = self
                    .sema
                    .symbols
                    .enums
                    .get(eid.0 as usize)
                    .is_some_and(|edef| {
                        edef.variants.iter().any(|v| {
                            v.fields.iter().any(|fty| {
                                let sub = fty.subst(args, cargs);
                                self.ty_has_any_invariant_rec(&sub, seen_structs, seen_enums)
                            })
                        })
                    });
                seen_enums.remove(eid);
                found
            }
            _ => false,
        }
    }

    /// Collect all recursive struct representation invariants (`spec_inv_<S>`) for `term : ty`.
    ///
    /// NEVER call this from `collect_type_bounds` or `if`/`match` joins: struct invariants are
    /// enforced strictly at the 6 semantic boundaries so intermediate multi-field mutations remain sound.
    pub(super) fn collect_type_invariants(
        &self,
        ty: &Ty,
        term: &str,
        const_subst: &[ConstVal],
        out: &mut Vec<String>,
    ) -> Result<(), String> {
        let substituted: Cow<'_, Ty> = if const_subst.is_empty() {
            Cow::Borrowed(ty)
        } else {
            Cow::Owned(ty.subst(&[], const_subst))
        };
        self.collect_type_invariants_at(&substituted, term, 0, out)
    }

    fn collect_type_invariants_at(
        &self,
        ty: &Ty,
        term: &str,
        depth: usize,
        out: &mut Vec<String>,
    ) -> Result<(), String> {
        match ty {
            Ty::Ref { inner, .. } => self.collect_type_invariants_at(inner, term, depth, out),
            Ty::Tuple(elems) => {
                let arity = elems.len();
                if arity == 1 {
                    self.collect_type_invariants_at(&elems[0], term, depth, out)?;
                } else if arity >= 2 {
                    for (idx, elem_ty) in elems.iter().enumerate() {
                        let proj = tuple_proj_lean(term, idx, arity);
                        self.collect_type_invariants_at(elem_ty, &proj, depth, out)?;
                    }
                }
                Ok(())
            }
            Ty::Struct(sid, args, cargs) | Ty::StructView(sid, args, cargs) => {
                if self.untranslatable_inv_structs.contains(sid) {
                    return Err(format!(
                        "representation invariant of `{}` cannot be translated into Lean 4",
                        self.sema.symbols.struct_display_name(*sid, self.interner)
                    ));
                }
                if !self.emitted_structs.contains(sid) {
                    if self.ty_has_any_invariant(ty) {
                        return Err(format!(
                            "struct `{}` with representation invariant is outside the supported Lean 4 fragment",
                            self.sema.symbols.struct_display_name(*sid, self.interner)
                        ));
                    }
                    return Ok(());
                }
                let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize) else {
                    return Ok(());
                };
                if self.emitted_inv_structs.contains(sid) {
                    if args.len() != sdef.type_params.len()
                        || cargs.len() != sdef.const_params.len()
                    {
                        return Err(format!(
                            "arity mismatch instantiating representation invariant of `{}`",
                            self.sema.symbols.struct_display_name(*sid, self.interner)
                        ));
                    }
                    let inv_name = &self.struct_inv_lean_names[sid.0 as usize];
                    let has_trait_bounds = sdef.type_params.iter().any(|tp| !tp.bounds.is_empty());
                    let mut parts = Vec::with_capacity(args.len() * 2 + cargs.len() + 1);
                    for targ in args {
                        let lt = self.lean_type_for(targ).ok_or_else(|| {
                            format!(
                                "type argument to `{}` invariant is outside the supported Lean 4 fragment",
                                self.sema.symbols.struct_display_name(*sid, self.interner)
                            )
                        })?;
                        if lt == "Prop" {
                            return Err(format!(
                                "type argument to `{}` invariant cannot be `Prop`",
                                self.sema.symbols.struct_display_name(*sid, self.interner)
                            ));
                        }
                        parts.push(lt);
                        if has_trait_bounds {
                            parts.push("inferInstance".into());
                        }
                    }
                    for carg in cargs {
                        let ct = self.const_val_lean_term(carg, &[]).ok_or_else(|| {
                            format!(
                                "const argument to `{}` invariant cannot be translated into Lean 4",
                                self.sema.symbols.struct_display_name(*sid, self.interner)
                            )
                        })?;
                        parts.push(format!("({ct})"));
                    }
                    if has_trait_bounds {
                        for (tp, targ) in sdef.type_params.iter().zip(args.iter()) {
                            for &tid in &tp.bounds {
                                let dict = self.lean_trait_dict_term(targ, tid, &[]).ok_or_else(|| {
                                    format!(
                                        "trait dictionary for `{}` invariant is outside the supported Lean 4 fragment",
                                        self.sema.symbols.struct_display_name(*sid, self.interner)
                                    )
                                })?;
                                parts.push(dict);
                            }
                        }
                    }
                    parts.push(format!("({term})"));
                    if has_trait_bounds {
                        out.push(format!("(@{inv_name} {})", parts.join(" ")));
                    } else {
                        out.push(format!("({inv_name} {})", parts.join(" ")));
                    }
                }
                for f in &sdef.fields {
                    let fname = lean_field_name(self.interner.resolve(f.name));
                    let proj = format!("({term}).{fname}");
                    let fty = f.ty.subst(args, cargs);
                    self.collect_type_invariants_at(&fty, &proj, depth + 1, out)?;
                }
                Ok(())
            }
            Ty::Enum(eid, args, cargs) | Ty::EnumView(eid, args, cargs) => {
                if !self.emitted_enums.contains(eid) {
                    if self.ty_has_any_invariant(ty) {
                        return Err(format!(
                            "enum `{}` containing representation invariant is outside the supported Lean 4 fragment",
                            self.sema.symbols.enum_display_name(*eid, self.interner)
                        ));
                    }
                    return Ok(());
                }
                let Some(edef) = self.sema.symbols.enums.get(eid.0 as usize) else {
                    return Ok(());
                };
                if edef.variants.is_empty() {
                    return Ok(());
                }
                let Some(lean_enum) = self.enum_lean_names.get(eid.0 as usize) else {
                    return Ok(());
                };
                let mut any_nontrivial = false;
                let mut arms = Vec::with_capacity(edef.variants.len());
                for v in &edef.variants {
                    let vname = lean_variant_name(self.interner.resolve(v.name));
                    let ctor = format!("{lean_enum}.{vname}");
                    if v.fields.is_empty() {
                        arms.push(format!("| {ctor} => (True)"));
                    } else {
                        let mut field_names = Vec::with_capacity(v.fields.len());
                        let mut field_invs = Vec::new();
                        for (j, fty) in v.fields.iter().enumerate() {
                            let fname = format!("_if{depth}_{j}");
                            let sub_fty = fty.subst(args, cargs);
                            self.collect_type_invariants_at(
                                &sub_fty,
                                &fname,
                                depth + 1,
                                &mut field_invs,
                            )?;
                            field_names.push(fname);
                        }
                        if !field_invs.is_empty() {
                            any_nontrivial = true;
                        }
                        let body = conjoin_props(&field_invs);
                        arms.push(format!("| {ctor} {} => ({body})", field_names.join(" ")));
                    }
                }
                if any_nontrivial {
                    out.push(format!(
                        "(match (generalizing := false) ({term}) with {})",
                        arms.join(" ")
                    ));
                }
                Ok(())
            }
            Ty::Array(elem, _) | Ty::Slice(elem) | Ty::Seq(elem) => {
                if !self.ty_has_any_invariant(elem) {
                    return Ok(());
                }
                let Some(elem_lean) = self.lean_type_for(elem) else {
                    return Err(
                        "sequence element type with representation invariant is outside the supported Lean 4 fragment"
                            .into(),
                    );
                };
                if elem_lean == "Prop" {
                    return Err(
                        "sequence element type with representation invariant cannot be `Prop`"
                            .into(),
                    );
                }
                let elem_var = format!("_iel_{depth}");
                let mut elem_invs = Vec::new();
                self.collect_type_invariants_at(elem, &elem_var, depth + 1, &mut elem_invs)?;
                if !elem_invs.is_empty() {
                    let body = conjoin_props(&elem_invs);
                    out.push(format!(
                        "(Seq.allElems ({term}) (fun ({elem_var} : {elem_lean}) => ({body})))"
                    ));
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub(super) fn check_type_invariants(
        &mut self,
        ty: &Ty,
        term: Option<&str>,
        label: String,
        span: Span,
    ) {
        if !self.ty_has_any_invariant(ty) {
            return;
        }
        let Some(t) = term else {
            self.push_unsupported(
                VcKind::TypeInvariant,
                label,
                span,
                "cannot translate value to verify representation invariant",
            );
            return;
        };
        let mut invs = Vec::new();
        match self.collect_type_invariants(ty, t, &[], &mut invs) {
            Ok(()) => {
                if !invs.is_empty() {
                    self.push_vc(VcKind::TypeInvariant, label, span, conjoin_props(&invs));
                }
            }
            Err(reason) => {
                self.push_unsupported(VcKind::TypeInvariant, label, span, reason);
            }
        }
    }

    pub(super) fn assume_type_invariants(
        &mut self,
        ty: &Ty,
        term: Option<&str>,
        label: String,
        span: Span,
    ) -> bool {
        if !self.ty_has_any_invariant(ty) {
            return true;
        }
        let Some(t) = term else {
            self.push_unsupported(
                VcKind::TypeInvariant,
                label,
                span,
                "cannot translate value with representation invariant",
            );
            return false;
        };
        let mut invs = Vec::new();
        match self.collect_type_invariants(ty, t, &[], &mut invs) {
            Ok(()) => {
                self.hyps.extend(invs);
                true
            }
            Err(reason) => {
                self.push_unsupported(VcKind::TypeInvariant, label, span, reason);
                false
            }
        }
    }

    fn fresh_bounded_binder(&mut self, prefix: &str, ty: &Ty) -> Option<String> {
        if matches!(ty, Ty::Unit | Ty::Never | Ty::Prop) {
            return None;
        }
        let lean_ty = self.lean_type_for(ty)?;
        if lean_ty == "Prop" {
            return None;
        }
        let fresh = self.fresh_name(prefix);
        self.binders.push((fresh.clone(), lean_ty));
        self.push_type_bounds(ty, &fresh);
        Some(fresh)
    }

    fn havoc_var(&mut self, sym: Symbol) {
        let Some(old_expr) = self.var_expr.get(&sym).cloned() else {
            return;
        };
        let ty = self.var_types.get(&sym).cloned().unwrap_or(Ty::Error);
        let Some(lean_ty) = self.lean_type_for(&ty) else {
            self.var_expr.remove(&sym);
            return;
        };
        if lean_ty == "Prop" || matches!(ty, Ty::Unit | Ty::Never) {
            self.var_expr.remove(&sym);
            return;
        }
        let name = self.interner.resolve(sym);
        let fresh = self.fresh_name(name);
        self.binders.push((fresh.clone(), lean_ty));
        self.push_type_bounds(&ty, &fresh);
        if is_seq_like(&ty) {
            self.hyps
                .push(format!("(({fresh}).len = ({old_expr}).len)"));
        }
        self.var_expr.insert(sym, fresh);
    }

    pub(super) fn havoc_all_mut_vars(&mut self) {
        let mut syms: Vec<Symbol> = self.mut_vars.iter().copied().collect();
        syms.sort_unstable_by_key(|s| s.0);
        for sym in syms {
            self.havoc_var(sym);
        }
    }

    fn place_ty_expr(&self, place: &Expr) -> Ty {
        self.place_ty_expr_in(place, &[], &[])
    }

    fn place_ty_expr_in(&self, place: &Expr, type_subst: &[Ty], const_subst: &[ConstVal]) -> Ty {
        if let Some(ty) = self.sema.expr_types.get(&place.id())
            && *ty != Ty::Error
        {
            return if type_subst.is_empty() && const_subst.is_empty() {
                ty.clone()
            } else {
                ty.subst(type_subst, const_subst)
            };
        }
        match place {
            Expr::Unary {
                op: UnaryOp::Deref,
                operand,
                ..
            } => match self.place_ty_expr_in(operand, type_subst, const_subst) {
                Ty::Ref { inner, .. } | Ty::RawPtr { inner, .. } => *inner,
                other => other,
            },
            Expr::FieldAccess { target, field, .. } => {
                let t = unwrap_ref_ty(&self.place_ty_expr_in(target, type_subst, const_subst));
                let (is_view, sid, args, cargs) = match t {
                    Ty::Struct(sid, args, cargs) => (false, sid, args, cargs),
                    Ty::StructView(sid, args, cargs) => (true, sid, args, cargs),
                    _ => return Ty::Error,
                };
                if let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize)
                    && let Some(fdef) = sdef.fields.iter().find(|f| f.name == *field)
                {
                    let sub = fdef.ty.subst(&args, &cargs);
                    return if is_view { sub.view_sort() } else { sub };
                }
                Ty::Error
            }
            Expr::TupleIndex { target, index, .. } => {
                let t = unwrap_ref_ty(&self.place_ty_expr_in(target, type_subst, const_subst));
                match t {
                    Ty::Tuple(elems) => elems.get(*index as usize).cloned().unwrap_or(Ty::Error),
                    _ => Ty::Error,
                }
            }
            Expr::Index { target, .. } => {
                let t = unwrap_ref_ty(&self.place_ty_expr_in(target, type_subst, const_subst));
                match t {
                    Ty::Slice(elem) | Ty::Array(elem, _) | Ty::Seq(elem) => *elem,
                    _ => Ty::Error,
                }
            }
            Expr::Path { segments, .. } if segments.len() == 1 => {
                let ty = self
                    .var_types
                    .get(&segments[0])
                    .cloned()
                    .unwrap_or(Ty::Error);
                if type_subst.is_empty() && const_subst.is_empty() {
                    ty
                } else {
                    ty.subst(type_subst, const_subst)
                }
            }
            _ => Ty::Error,
        }
    }

    fn expr_struct_id_in(
        &self,
        expr: &Expr,
        type_subst: &[Ty],
        const_subst: &[ConstVal],
    ) -> Option<StructId> {
        let ty = unwrap_ref_ty(&self.place_ty_expr_in(expr, type_subst, const_subst));
        self.lean_type_for(&ty)?;
        match ty {
            Ty::Struct(sid, _, _) | Ty::StructView(sid, _, _) => Some(sid),
            _ => None,
        }
    }

    fn expr_struct_id(&self, expr: &Expr) -> Option<StructId> {
        self.expr_struct_id_in(expr, &[], &[])
    }

    fn expr_tuple_arity_in(
        &self,
        expr: &Expr,
        type_subst: &[Ty],
        const_subst: &[ConstVal],
    ) -> Option<usize> {
        let ty = self.place_ty_expr_in(expr, type_subst, const_subst);
        match unwrap_ref_ty(&ty) {
            Ty::Tuple(elems) => Some(elems.len()),
            _ => None,
        }
    }

    fn expr_tuple_arity(&self, expr: &Expr) -> Option<usize> {
        self.expr_tuple_arity_in(expr, &[], &[])
    }

    fn array_repeat_const_len(&self, count: &Expr) -> Option<u64> {
        if let Expr::IntLit { base, span, .. } = count {
            parse_int_lit_decimal(self.sources, *span, *base)
                .parse()
                .ok()
        } else {
            None
        }
    }
}

fn conjoin_props(props: &[String]) -> String {
    if props.is_empty() {
        return "True".into();
    }
    let mut acc = props.last().unwrap().clone();
    for p in props[..props.len() - 1].iter().rev() {
        acc = format!("(({p}) ∧ ({acc}))");
    }
    acc
}

fn disjoin_props(props: &[String]) -> String {
    if props.is_empty() {
        return "False".into();
    }
    let mut acc = props.last().unwrap().clone();
    for p in props[..props.len() - 1].iter().rev() {
        acc = format!("(({p}) ∨ ({acc}))");
    }
    acc
}

fn unwrap_ref_ty(ty: &Ty) -> Ty {
    match ty {
        Ty::Ref { inner, .. } => unwrap_ref_ty(inner),
        other => other.clone(),
    }
}

fn is_seq_like(ty: &Ty) -> bool {
    match ty {
        Ty::Seq(_) | Ty::Slice(_) | Ty::Array(_, _) => true,
        Ty::Ref { inner, .. } => is_seq_like(inner),
        _ => false,
    }
}

fn tarjan_scc(nodes: &[usize], adj: &HashMap<usize, Vec<usize>>) -> Vec<Vec<usize>> {
    struct State<'a> {
        adj: &'a HashMap<usize, Vec<usize>>,
        node_set: HashSet<usize>,
        index_counter: usize,
        indices: HashMap<usize, usize>,
        lowlink: HashMap<usize, usize>,
        on_stack: HashSet<usize>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        let idx = st.index_counter;
        st.index_counter += 1;
        st.indices.insert(v, idx);
        st.lowlink.insert(v, idx);
        st.stack.push(v);
        st.on_stack.insert(v);

        if let Some(neighbors) = st.adj.get(&v) {
            for &w in neighbors {
                if !st.node_set.contains(&w) {
                    continue;
                }
                if !st.indices.contains_key(&w) {
                    strongconnect(w, st);
                    let lw = st.lowlink[&w];
                    let lv = st.lowlink[&v];
                    if lw < lv {
                        st.lowlink.insert(v, lw);
                    }
                } else if st.on_stack.contains(&w) {
                    let iw = st.indices[&w];
                    let lv = st.lowlink[&v];
                    if iw < lv {
                        st.lowlink.insert(v, iw);
                    }
                }
            }
        }

        if st.lowlink[&v] == st.indices[&v] {
            let mut comp = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(&w);
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort_unstable();
            st.sccs.push(comp);
        }
    }

    let mut st = State {
        adj,
        node_set: nodes.iter().copied().collect(),
        index_counter: 0,
        indices: HashMap::new(),
        lowlink: HashMap::new(),
        on_stack: HashSet::new(),
        stack: Vec::new(),
        sccs: Vec::new(),
    };

    for &v in nodes {
        if !st.indices.contains_key(&v) {
            strongconnect(v, &mut st);
        }
    }

    st.sccs
}

fn collect_runtime_calls_in_block(
    block: &Block,
    active_tps: &[TypeParamDef],
    sema: &SemaResult,
    out: &mut Vec<usize>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let {
                is_ghost: false,
                value,
                ..
            } => collect_runtime_calls_in_expr(value, active_tps, sema, out),
            Stmt::Expr { expr, .. } => collect_runtime_calls_in_expr(expr, active_tps, sema, out),
            Stmt::Return { value: Some(v), .. } => {
                collect_runtime_calls_in_expr(v, active_tps, sema, out);
            }
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_runtime_calls_in_expr(tail, active_tps, sema, out);
    }
}

fn collect_runtime_calls_in_expr(
    expr: &Expr,
    active_tps: &[TypeParamDef],
    sema: &SemaResult,
    out: &mut Vec<usize>,
) {
    match expr {
        Expr::Call { callee, args, .. } => {
            match sema.expr_defs.get(&callee.id()) {
                Some(&DefId::Fn(fid)) => {
                    if sema.symbols.fns[fid.0 as usize].kind != FnKind::Spec
                        && !out.contains(&(fid.0 as usize))
                    {
                        out.push(fid.0 as usize);
                    }
                }
                Some(&DefId::TraitMethod(tid, midx)) => {
                    if let Some(self_ty) = sema
                        .expr_type_args
                        .get(&expr.id())
                        .or_else(|| sema.expr_type_args.get(&callee.id()))
                        .and_then(|v| v.first())
                        && let Some(ResolvedTraitImpl::Concrete { impl_id, .. }) = sema
                            .symbols
                            .resolve_trait_impl_in_bounds(self_ty, tid, active_tps)
                        && let Some(fid) = sema.symbols.trait_impls[impl_id.0 as usize]
                            .methods
                            .get(midx as usize)
                            .copied()
                            .flatten()
                        && sema.symbols.fns[fid.0 as usize].kind != FnKind::Spec
                        && !out.contains(&(fid.0 as usize))
                    {
                        out.push(fid.0 as usize);
                    }
                }
                _ => {}
            }
            collect_runtime_calls_in_expr(callee, active_tps, sema, out);
            for a in args {
                collect_runtime_calls_in_expr(a, active_tps, sema, out);
            }
        }
        Expr::MethodCall {
            id, receiver, args, ..
        } => {
            match sema.expr_defs.get(id) {
                Some(&DefId::Fn(fid)) => {
                    if sema.symbols.fns[fid.0 as usize].kind != FnKind::Spec
                        && !out.contains(&(fid.0 as usize))
                    {
                        out.push(fid.0 as usize);
                    }
                }
                Some(&DefId::TraitMethod(tid, midx)) => {
                    if let Some(self_ty) = sema.expr_type_args.get(id).and_then(|v| v.first())
                        && let Some(ResolvedTraitImpl::Concrete { impl_id, .. }) = sema
                            .symbols
                            .resolve_trait_impl_in_bounds(self_ty, tid, active_tps)
                        && let Some(fid) = sema.symbols.trait_impls[impl_id.0 as usize]
                            .methods
                            .get(midx as usize)
                            .copied()
                            .flatten()
                        && sema.symbols.fns[fid.0 as usize].kind != FnKind::Spec
                        && !out.contains(&(fid.0 as usize))
                    {
                        out.push(fid.0 as usize);
                    }
                }
                _ => {}
            }
            collect_runtime_calls_in_expr(receiver, active_tps, sema, out);
            for a in args {
                collect_runtime_calls_in_expr(a, active_tps, sema, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_runtime_calls_in_expr(lhs, active_tps, sema, out);
            collect_runtime_calls_in_expr(rhs, active_tps, sema, out);
        }
        Expr::Assign { target, value, .. } => {
            collect_runtime_calls_in_expr(target, active_tps, sema, out);
            collect_runtime_calls_in_expr(value, active_tps, sema, out);
        }
        Expr::Unary { operand, .. }
        | Expr::Cast { expr: operand, .. }
        | Expr::FieldAccess {
            target: operand, ..
        }
        | Expr::TupleIndex {
            target: operand, ..
        } => collect_runtime_calls_in_expr(operand, active_tps, sema, out),
        Expr::Index { target, index, .. } => {
            collect_runtime_calls_in_expr(target, active_tps, sema, out);
            collect_runtime_calls_in_expr(index, active_tps, sema, out);
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_runtime_calls_in_expr(s, active_tps, sema, out);
            }
            if let Some(e) = end {
                collect_runtime_calls_in_expr(e, active_tps, sema, out);
            }
        }
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            for e in elems {
                collect_runtime_calls_in_expr(e, active_tps, sema, out);
            }
        }
        Expr::ArrayRepeat { value, count, .. } => {
            collect_runtime_calls_in_expr(value, active_tps, sema, out);
            collect_runtime_calls_in_expr(count, active_tps, sema, out);
        }
        Expr::StructLit { fields, .. } => {
            for f in fields {
                collect_runtime_calls_in_expr(&f.value, active_tps, sema, out);
            }
        }
        Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => {
            collect_runtime_calls_in_block(block, active_tps, sema, out);
        }
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_runtime_calls_in_expr(cond, active_tps, sema, out);
            collect_runtime_calls_in_block(then_block, active_tps, sema, out);
            match else_branch {
                Some(ElseBranch::Block(b)) => {
                    collect_runtime_calls_in_block(b, active_tps, sema, out);
                }
                Some(ElseBranch::If(e)) => {
                    collect_runtime_calls_in_expr(e, active_tps, sema, out);
                }
                None => {}
            }
        }
        Expr::While { cond, body, .. } => {
            collect_runtime_calls_in_expr(cond, active_tps, sema, out);
            collect_runtime_calls_in_block(body, active_tps, sema, out);
        }
        Expr::Loop { body, .. } => {
            collect_runtime_calls_in_block(body, active_tps, sema, out);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_runtime_calls_in_expr(scrutinee, active_tps, sema, out);
            for arm in arms {
                collect_runtime_calls_in_expr(&arm.body, active_tps, sema, out);
            }
        }
        _ => {}
    }
}

pub(super) fn byte_string_lean_term(bytes: &[u8]) -> String {
    use std::fmt::Write as _;

    let mut body = String::new();
    for (i, &b) in bytes.iter().enumerate() {
        let _ = write!(body, "if _k = {i} then {b} else ");
    }
    body.push('0');
    format!("(Seq.mkLit {} (fun _k => {body}))", bytes.len())
}

fn parse_int_lit_decimal(sources: &dyn SourceProvider, span: Span, base: IntBase) -> String {
    let raw = sources.slice_span(span);
    let mut stripped = raw;
    for suf in [
        "usize", "isize", "u64", "u32", "u16", "u8", "i64", "i32", "i16", "i8", "int", "nat",
    ] {
        if let Some(p) = raw.strip_suffix(suf) {
            stripped = p.trim_end_matches('_');
            break;
        }
    }
    let digits: String = stripped
        .trim_start_matches("0x")
        .trim_start_matches("0o")
        .trim_start_matches("0b")
        .chars()
        .filter(|&c| c != '_')
        .collect();
    u128::from_str_radix(&digits, base as u32)
        .map(|v| v.to_string())
        .unwrap_or_else(|_| "0".into())
}

fn int_range_strings(
    sign: Signedness,
    width: IntWidth,
    ptr_width: PtrWidth,
) -> (&'static str, &'static str) {
    let bits = width.bytes(ptr_width) * 8;
    match (sign, bits) {
        (Signedness::Unsigned, 8) => ("0", "255"),
        (Signedness::Unsigned, 16) => ("0", "65535"),
        (Signedness::Unsigned, 32) => ("0", "4294967295"),
        (Signedness::Unsigned, 64) => ("0", "18446744073709551615"),
        (Signedness::Signed, 8) => ("-128", "127"),
        (Signedness::Signed, 16) => ("-32768", "32767"),
        (Signedness::Signed, 32) => ("-2147483648", "2147483647"),
        (Signedness::Signed, 64) => ("-9223372036854775808", "9223372036854775807"),
        _ => ("0", "18446744073709551615"),
    }
}
