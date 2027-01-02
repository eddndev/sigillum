//! Verification Condition (VC) representation and generation from checked AST.

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::sync::Arc;

use diagnostics::{SourceProvider, Span};
use lexer::{IntBase, Interner, Symbol};
use parser::{
    AssignOp, AxiomDecl, BinOp, Block, ConstDecl, ContractClause, ElseBranch, Expr, ExprId, FnDecl,
    FnKind, GenericArg, MatchArm, Pattern, Program, QuantBinder, QuantifierKind, Stmt, TheoremDecl,
    TypeExpr, UnaryOp,
};
use sema::{
    AxiomId, ConstId, DefId, EnumId, FnId, IntWidth, ModuleId, PtrWidth, SemaResult, Signedness,
    StructId, TheoremId, Ty, TypeParamDef,
};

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
    let theorem_decls = program.collect_theorem_decls();
    let axiom_decls = program.collect_axiom_decls();
    let const_decls = program.collect_const_decls();

    let (struct_lean_names, enum_lean_names, spec_fn_lean_names, axiom_lean_names) =
        precompute_lean_names(sema, interner);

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
            collect_runtime_calls_in_block(&f.body, sema, &mut called);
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
        theorem_decls,
        axiom_decls,
        const_decls,
        struct_lean_names,
        enum_lean_names,
        spec_fn_lean_names,
        axiom_lean_names,
        theorem_deps,
        sema,
        sources: provider,
        interner,
        ptr_width,
        vcs: Vec::new(),
        module_decls: Vec::new(),
        shared_module_decls: Arc::new(Vec::new()),
        emitted_structs: HashSet::new(),
        dec_eq_structs: HashSet::new(),
        inhabited_structs: HashSet::new(),
        emitted_enums: HashSet::new(),
        dec_eq_enums: HashSet::new(),
        inhabited_enums: HashSet::new(),
        translated_spec_fns: HashSet::new(),
        translated_axioms: HashSet::new(),
        active_rec_spec_fn: None,
        runtime_scc_of,
        current_fn_idx: None,
        current_fn_decreases: None,
        current_theorem_id: None,
        current_type_params: Vec::new(),
        fn_name: String::new(),
        binders: Vec::new(),
        hyps: Vec::new(),
        var_expr: HashMap::new(),
        var_types: HashMap::new(),
        old_expr: HashMap::new(),
        reborrow_scopes: Vec::new(),
        fresh_counter: 0,
        const_depth: Cell::new(0),
    };

    // Pass 0: Emit acyclic supported `struct` and `enum` declarations in unified topological order.
    vcgen.emit_all_adts();

    // Pass 1: Emit `spec fn` definitions (non-recursive + direct self-recursive with `decreases`).
    vcgen.emit_all_spec_fns();

    // Pass 2: Emit `axiom` declarations into `module_decls` (or `E0501` if untranslatable).
    for ax_idx in 0..vcgen.axiom_decls.len() {
        vcgen.emit_axiom(ax_idx);
    }

    // Freeze shared module declarations so every emitted VC shares a single `Arc`.
    let shared_decls = Arc::new(std::mem::take(&mut vcgen.module_decls));
    vcgen.shared_module_decls = Arc::clone(&shared_decls);

    // Pass 3: Prove every `theorem`'s `ensures` clauses (never assumed without proof).
    for thm_idx in 0..vcgen.theorem_decls.len() {
        vcgen.gen_theorem(thm_idx);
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
    active_type_params: &'a [TypeParamDef],
}

struct VcGen<'a> {
    fn_decls: Vec<&'a FnDecl>,
    theorem_decls: Vec<&'a TheoremDecl>,
    axiom_decls: Vec<&'a AxiomDecl>,
    const_decls: Vec<&'a ConstDecl>,
    struct_lean_names: Vec<String>,
    enum_lean_names: Vec<String>,
    spec_fn_lean_names: Vec<String>,
    axiom_lean_names: Vec<String>,
    theorem_deps: Vec<Vec<TheoremId>>,
    sema: &'a SemaResult,
    sources: &'a dyn SourceProvider,
    interner: &'a Interner,
    ptr_width: PtrWidth,
    vcs: Vec<Vc>,
    module_decls: Vec<LeanDecl>,
    shared_module_decls: Arc<Vec<LeanDecl>>,
    emitted_structs: HashSet<StructId>,
    dec_eq_structs: HashSet<StructId>,
    inhabited_structs: HashSet<StructId>,
    emitted_enums: HashSet<EnumId>,
    dec_eq_enums: HashSet<EnumId>,
    inhabited_enums: HashSet<EnumId>,
    translated_spec_fns: HashSet<FnId>,
    translated_axioms: HashSet<AxiomId>,
    active_rec_spec_fn: Option<FnId>,
    runtime_scc_of: HashMap<usize, usize>,
    current_fn_idx: Option<usize>,
    current_fn_decreases: Option<Option<String>>,
    current_theorem_id: Option<TheoremId>,
    current_type_params: Vec<TypeParamDef>,
    fn_name: String,
    binders: Vec<(String, String)>,
    hyps: Vec<String>,
    /// Current symbolic Lean term for each runtime/spec variable name.
    var_expr: HashMap<Symbol, String>,
    /// Underlying value type for each variable (for `&mut T`, stores `T`).
    var_types: HashMap<Symbol, Ty>,
    /// Entry-state symbolic Lean term for `old(...)`.
    old_expr: HashMap<Symbol, String>,
    /// Active block-scoped `&mut` reborrows whose mutations flush back into their target on exit.
    reborrow_scopes: Vec<Vec<ReborrowEntry>>,
    fresh_counter: usize,
    const_depth: Cell<usize>,
}

impl<'a> VcGen<'a> {
    fn theorem_reaches(&self, start: TheoremId, target: TheoremId) -> bool {
        let mut visited = HashSet::new();
        let mut stack = vec![start];
        while let Some(cur) = stack.pop() {
            if cur == target {
                return true;
            }
            if !visited.insert(cur) {
                continue;
            }
            if let Some(callees) = self.theorem_deps.get(cur.0 as usize) {
                for &next in callees {
                    if !visited.contains(&next) {
                        stack.push(next);
                    }
                }
            }
        }
        false
    }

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
            active_type_params: &[],
        };
        self.const_depth.set(depth + 1);
        let res = self.translate_term_in(&cdecl.value, &empty_env, false);
        self.const_depth.set(depth);
        res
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
            active_type_params: &self.current_type_params,
        }
    }

    fn push_type_param_binders(&mut self, type_params: &[TypeParamDef]) {
        for i in 0..type_params.len() {
            self.binders.push((format!("T_{i}"), "Type".into()));
            self.binders
                .push((String::new(), format!("Inhabited T_{i}")));
        }
    }

    fn expr_ty_in(&self, expr: &Expr, env: &TranslateEnv<'_>) -> Ty {
        let raw = self
            .sema
            .expr_types
            .get(&expr.id())
            .cloned()
            .unwrap_or(Ty::Error);
        if env.type_subst.is_empty() {
            raw
        } else {
            raw.subst(env.type_subst)
        }
    }

    fn expr_type_args_for(&self, expr: &Expr, type_subst: &[Ty]) -> Vec<Ty> {
        let raw = if let Some(args) = self.sema.expr_type_args.get(&expr.id()) {
            args.clone()
        } else if let Some(ty) = self.sema.expr_types.get(&expr.id()) {
            match unwrap_ref_ty(ty) {
                Ty::Struct(_, args)
                | Ty::StructView(_, args)
                | Ty::Enum(_, args)
                | Ty::EnumView(_, args) => args,
                _ => Vec::new(),
            }
        } else {
            Vec::new()
        };
        if type_subst.is_empty() {
            raw
        } else {
            raw.into_iter().map(|t| t.subst(type_subst)).collect()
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
            Ty::Struct(sid, args) | Ty::StructView(sid, args) => {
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
            Ty::Enum(eid, args) | Ty::EnumView(eid, args) => {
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
            Ty::Struct(sid, args) | Ty::StructView(sid, args) => {
                self.dec_eq_structs.contains(sid) && args.iter().all(|a| self.ty_supports_dec_eq(a))
            }
            Ty::Enum(eid, args) | Ty::EnumView(eid, args) => {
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
            Ty::Struct(sid, args) | Ty::StructView(sid, args) => {
                if !self.inhabited_structs.contains(sid) {
                    return false;
                }
                if args.is_empty() {
                    return true;
                }
                let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize) else {
                    return false;
                };
                sdef.fields
                    .iter()
                    .all(|f| self.ty_is_inhabited(&f.ty.subst(args)))
            }
            Ty::Enum(eid, args) | Ty::EnumView(eid, args) => {
                if !self.inhabited_enums.contains(eid) {
                    return false;
                }
                if args.is_empty() {
                    return true;
                }
                let Some(edef) = self.sema.symbols.enums.get(eid.0 as usize) else {
                    return false;
                };
                edef.variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .all(|fty| self.ty_is_inhabited(&fty.subst(args)))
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
            Ty::Array(elem, n) => {
                out.push(format!("(({term}).len = {n})"));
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
            Ty::Struct(sid, args) | Ty::StructView(sid, args) => {
                if !self.emitted_structs.contains(sid) {
                    return;
                }
                let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize) else {
                    return;
                };
                for f in &sdef.fields {
                    let fname = lean_field_name(self.interner.resolve(f.name));
                    let proj = format!("({term}).{fname}");
                    let fty = f.ty.subst(args);
                    self.collect_type_bounds_at(&fty, &proj, depth + 1, out);
                }
            }
            Ty::Enum(eid, args) | Ty::EnumView(eid, args) => {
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
                            let sub_fty = fty.subst(args);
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
            out.push(format!("(Seq.elemsInRange ({seq_term}) {min_s} {max_s})"));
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

    fn place_ty_expr(&self, place: &Expr) -> Ty {
        self.place_ty_expr_in(place, &[])
    }

    fn place_ty_expr_in(&self, place: &Expr, type_subst: &[Ty]) -> Ty {
        if let Some(ty) = self.sema.expr_types.get(&place.id())
            && *ty != Ty::Error
        {
            return if type_subst.is_empty() {
                ty.clone()
            } else {
                ty.subst(type_subst)
            };
        }
        match place {
            Expr::Unary {
                op: UnaryOp::Deref,
                operand,
                ..
            } => match self.place_ty_expr_in(operand, type_subst) {
                Ty::Ref { inner, .. } | Ty::RawPtr { inner, .. } => *inner,
                other => other,
            },
            Expr::FieldAccess { target, field, .. } => {
                let t = unwrap_ref_ty(&self.place_ty_expr_in(target, type_subst));
                let (is_view, sid, args) = match t {
                    Ty::Struct(sid, args) => (false, sid, args),
                    Ty::StructView(sid, args) => (true, sid, args),
                    _ => return Ty::Error,
                };
                if let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize)
                    && let Some(fdef) = sdef.fields.iter().find(|f| f.name == *field)
                {
                    let sub = fdef.ty.subst(&args);
                    return if is_view { sub.view_sort() } else { sub };
                }
                Ty::Error
            }
            Expr::TupleIndex { target, index, .. } => {
                let t = unwrap_ref_ty(&self.place_ty_expr_in(target, type_subst));
                match t {
                    Ty::Tuple(elems) => elems.get(*index as usize).cloned().unwrap_or(Ty::Error),
                    _ => Ty::Error,
                }
            }
            Expr::Index { target, .. } => {
                let t = unwrap_ref_ty(&self.place_ty_expr_in(target, type_subst));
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
                if type_subst.is_empty() {
                    ty
                } else {
                    ty.subst(type_subst)
                }
            }
            _ => Ty::Error,
        }
    }

    fn expr_struct_id_in(&self, expr: &Expr, type_subst: &[Ty]) -> Option<StructId> {
        let ty = unwrap_ref_ty(&self.place_ty_expr_in(expr, type_subst));
        self.lean_type_for(&ty)?;
        match ty {
            Ty::Struct(sid, _) | Ty::StructView(sid, _) => Some(sid),
            _ => None,
        }
    }

    fn expr_struct_id(&self, expr: &Expr) -> Option<StructId> {
        self.expr_struct_id_in(expr, &[])
    }

    fn expr_tuple_arity_in(&self, expr: &Expr, type_subst: &[Ty]) -> Option<usize> {
        let ty = self.place_ty_expr_in(expr, type_subst);
        match unwrap_ref_ty(&ty) {
            Ty::Tuple(elems) => Some(elems.len()),
            _ => None,
        }
    }

    fn expr_tuple_arity(&self, expr: &Expr) -> Option<usize> {
        self.expr_tuple_arity_in(expr, &[])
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

    // ========================================================================
    // Pass 0: Unified `struct` & `enum` ADT Pre-Pass (Acyclic Topological Order)
    // ========================================================================

    fn emit_all_adts(&mut self) {
        let num_structs = self.sema.symbols.structs.len();
        let num_enums = self.sema.symbols.enums.len();
        let total = num_structs + num_enums;
        if total == 0 {
            return;
        }

        // Unified node IDs: `0..num_structs` = StructId, `num_structs..total` = EnumId.
        let mut deps: HashMap<usize, Vec<usize>> = HashMap::new();
        for (s_idx, sdef) in self.sema.symbols.structs.iter().enumerate() {
            let mut adt_deps = Vec::new();
            for f in &sdef.fields {
                collect_adt_deps_in_ty(&f.ty, num_structs, &mut adt_deps);
            }
            deps.insert(s_idx, adt_deps);
        }
        for (e_idx, edef) in self.sema.symbols.enums.iter().enumerate() {
            let mut adt_deps = Vec::new();
            for v in &edef.variants {
                for fty in &v.fields {
                    collect_adt_deps_in_ty(fty, num_structs, &mut adt_deps);
                }
            }
            deps.insert(num_structs + e_idx, adt_deps);
        }

        let mut state: HashMap<usize, u8> = HashMap::new();
        let mut cyclic: HashSet<usize> = HashSet::new();
        let mut topo_order: Vec<usize> = Vec::new();

        for idx in 0..total {
            if *state.get(&idx).unwrap_or(&0) == 0 {
                let mut stack = Vec::new();
                dfs_spec_fn(
                    idx,
                    &deps,
                    &mut state,
                    &mut stack,
                    &mut cyclic,
                    &mut topo_order,
                );
            }
        }

        for idx in topo_order {
            if cyclic.contains(&idx) {
                continue;
            }
            if idx < num_structs {
                let sid = StructId(idx as u32);
                let sdef = &self.sema.symbols.structs[idx];

                let mut field_lean_tys: Vec<(String, String)> =
                    Vec::with_capacity(sdef.fields.len());
                let mut all_supported = true;
                let mut can_derive_dec_eq = true;
                let mut is_inhabited = true;

                for f in &sdef.fields {
                    let Some(lt) = self.lean_type_for(&f.ty) else {
                        all_supported = false;
                        break;
                    };
                    if lt == "Prop" {
                        all_supported = false;
                        break;
                    }
                    if !self.ty_supports_dec_eq(&f.ty) {
                        can_derive_dec_eq = false;
                    }
                    if !self.ty_is_inhabited(&f.ty) {
                        is_inhabited = false;
                    }
                    let fname = lean_field_name(self.interner.resolve(f.name));
                    field_lean_tys.push((fname, lt));
                }

                if !all_supported {
                    continue;
                }

                let lean_struct = self.struct_lean_names[idx].clone();
                let type_param_sig: String = (0..sdef.type_params.len())
                    .map(|i| format!(" (T_{i} : Type)"))
                    .collect();
                let mut code = format!(
                    "@[grind ext, grind cases]\nstructure {lean_struct}{type_param_sig} where\n  «mk ctor» ::"
                );
                for (fname, fty) in &field_lean_tys {
                    let _ = write!(code, "\n  {fname} : {fty}");
                }
                let mut derives = Vec::new();
                if can_derive_dec_eq {
                    derives.push("DecidableEq");
                    self.dec_eq_structs.insert(sid);
                }
                if is_inhabited {
                    derives.push("Inhabited");
                    self.inhabited_structs.insert(sid);
                }
                if !derives.is_empty() {
                    let _ = write!(code, "\n  deriving {}", derives.join(", "));
                }
                self.emitted_structs.insert(sid);
                self.module_decls.push(LeanDecl {
                    code,
                    unfold_in_goal: None,
                    is_recursive_spec: false,
                    error_anchor: None,
                });
            } else {
                let e_idx = idx - num_structs;
                let eid = EnumId(e_idx as u32);
                let edef = &self.sema.symbols.enums[e_idx];

                // Every variant payload field must map to a supported non-Prop Lean type.
                let mut variant_lean_tys: Vec<(String, Vec<String>)> =
                    Vec::with_capacity(edef.variants.len());
                let mut all_supported = true;
                let mut can_derive_dec_eq = true;
                let mut is_inhabited = false;

                for v in &edef.variants {
                    let vname = lean_variant_name(self.interner.resolve(v.name));
                    let mut field_tys = Vec::with_capacity(v.fields.len());
                    let mut variant_inhabited = true;
                    for fty in &v.fields {
                        let Some(lt) = self.lean_type_for(fty) else {
                            all_supported = false;
                            break;
                        };
                        if lt == "Prop" {
                            all_supported = false;
                            break;
                        }
                        if !self.ty_supports_dec_eq(fty) {
                            can_derive_dec_eq = false;
                        }
                        if !self.ty_is_inhabited(fty) {
                            variant_inhabited = false;
                        }
                        field_tys.push(lt);
                    }
                    if !all_supported {
                        break;
                    }
                    if variant_inhabited {
                        is_inhabited = true;
                    }
                    variant_lean_tys.push((vname, field_tys));
                }

                if !all_supported {
                    continue;
                }

                let lean_enum = self.enum_lean_names[e_idx].clone();
                let type_param_sig: String = (0..edef.type_params.len())
                    .map(|i| format!(" (T_{i} : Type)"))
                    .collect();
                let lean_enum_app = if edef.type_params.is_empty() {
                    lean_enum.clone()
                } else {
                    let tnames: Vec<String> = (0..edef.type_params.len())
                        .map(|i| format!("T_{i}"))
                        .collect();
                    format!("{lean_enum} {}", tnames.join(" "))
                };
                let mut code =
                    format!("@[grind cases]\ninductive {lean_enum}{type_param_sig} where");
                for (vname, field_tys) in &variant_lean_tys {
                    if field_tys.is_empty() {
                        let _ = write!(code, "\n  | {vname} : {lean_enum_app}");
                    } else {
                        let _ = write!(
                            code,
                            "\n  | {vname} : {} → {lean_enum_app}",
                            field_tys.join(" → ")
                        );
                    }
                }
                let mut derives = Vec::new();
                if can_derive_dec_eq {
                    derives.push("DecidableEq");
                    self.dec_eq_enums.insert(eid);
                }
                if is_inhabited {
                    derives.push("Inhabited");
                    self.inhabited_enums.insert(eid);
                }
                if !derives.is_empty() {
                    let _ = write!(code, "\n  deriving {}", derives.join(", "));
                }
                self.emitted_enums.insert(eid);
                self.module_decls.push(LeanDecl {
                    code,
                    unfold_in_goal: None,
                    is_recursive_spec: false,
                    error_anchor: None,
                });
            }
        }
    }

    fn resolve_variant_expr(&self, expr: &Expr) -> Option<(EnumId, u32)> {
        if let Some(&DefId::Variant(eid, v_idx)) = self.sema.expr_defs.get(&expr.id()) {
            return Some((eid, v_idx));
        }
        if let Expr::Path { segments, .. } = expr
            && segments.len() == 2
        {
            return self.sema.symbols.lookup_variant(segments[0], segments[1]);
        }
        None
    }

    fn resolve_variant_call(&self, call_expr: &Expr, callee: &Expr) -> Option<(EnumId, u32)> {
        self.resolve_variant_expr(callee)
            .or_else(|| self.resolve_variant_expr(call_expr))
    }

    fn lean_variant_ctor(&self, eid: EnumId, v_idx: u32) -> Option<String> {
        if !self.emitted_enums.contains(&eid) {
            return None;
        }
        let edef = self.sema.symbols.enums.get(eid.0 as usize)?;
        let vdef = edef.variants.get(v_idx as usize)?;
        let lean_enum = self.enum_lean_names.get(eid.0 as usize)?;
        let var_name = lean_variant_name(self.interner.resolve(vdef.name));
        Some(format!("{lean_enum}.{var_name}"))
    }

    fn lean_variant_ctor_app(
        &self,
        eid: EnumId,
        v_idx: u32,
        targs: &[Ty],
        val_args: &[String],
    ) -> Option<String> {
        let ctor = self.lean_variant_ctor(eid, v_idx)?;
        let edef = self.sema.symbols.enums.get(eid.0 as usize)?;
        let k = edef.type_params.len();
        if k == 0 {
            if val_args.is_empty() {
                Some(ctor)
            } else {
                let joined = val_args
                    .iter()
                    .map(|t| format!("({t})"))
                    .collect::<Vec<_>>()
                    .join(" ");
                Some(format!("({ctor} {joined})"))
            }
        } else {
            if targs.len() != k {
                return None;
            }
            let mut parts = Vec::with_capacity(k + val_args.len());
            for targ in targs {
                let lt = self.lean_type_for(targ)?;
                if lt == "Prop" {
                    return None;
                }
                parts.push(lt);
            }
            for v in val_args {
                parts.push(format!("({v})"));
            }
            Some(format!("(@{ctor} {})", parts.join(" ")))
        }
    }

    fn lean_struct_ctor_app(
        &self,
        sid: StructId,
        targs: &[Ty],
        val_args: &[String],
    ) -> Option<String> {
        if !self.emitted_structs.contains(&sid) {
            return None;
        }
        let sdef = self.sema.symbols.structs.get(sid.0 as usize)?;
        let lean_struct = self.struct_lean_names.get(sid.0 as usize)?;
        let ctor = format!("{lean_struct}.«mk ctor»");
        let k = sdef.type_params.len();
        if k == 0 {
            if val_args.is_empty() {
                Some(ctor)
            } else {
                let joined = val_args
                    .iter()
                    .map(|t| format!("({t})"))
                    .collect::<Vec<_>>()
                    .join(" ");
                Some(format!("({ctor} {joined})"))
            }
        } else {
            if targs.len() != k {
                return None;
            }
            let mut parts = Vec::with_capacity(k + val_args.len());
            for targ in targs {
                let lt = self.lean_type_for(targ)?;
                if lt == "Prop" {
                    return None;
                }
                parts.push(lt);
            }
            for v in val_args {
                parts.push(format!("({v})"));
            }
            Some(format!("(@{ctor} {})", parts.join(" ")))
        }
    }

    // ========================================================================
    // Pass 1: `spec fn` Pre-Pass (Tarjan SCC: Acyclic + Self-Recursive `decreases`)
    // ========================================================================

    fn emit_all_spec_fns(&mut self) {
        let mut spec_indices = Vec::new();
        for (idx, f) in self.fn_decls.iter().enumerate() {
            if f.kind == FnKind::Spec {
                spec_indices.push(idx);
            }
        }
        if spec_indices.is_empty() {
            return;
        }

        // Build call graph among `spec fn`s (covering both `f.contracts` and `f.body`).
        let mut deps: HashMap<usize, Vec<usize>> = HashMap::new();
        for &idx in &spec_indices {
            let mut called = Vec::new();
            for clause in &self.fn_decls[idx].contracts {
                if let ContractClause::Decreases { expr, .. } = clause {
                    collect_spec_calls_in_expr(expr, self.sema, &mut called);
                }
            }
            collect_spec_calls_in_block(&self.fn_decls[idx].body, self.sema, &mut called);
            deps.insert(idx, called);
        }

        // Tarjan SCC yields components in reverse topological order (callees before callers).
        let sccs = tarjan_scc(&spec_indices, &deps);

        for comp in sccs {
            if comp.len() > 1 {
                // Mutually recursive `spec fn`s are strictly rejected with `E0501`.
                for idx in comp {
                    let f = self.fn_decls[idx];
                    let name = self.interner.resolve(f.name).to_string();
                    self.fn_name = name.clone();
                    self.binders.clear();
                    self.hyps.clear();
                    self.push_unsupported(
                        VcKind::Postcondition,
                        format!("spec function `{name}`"),
                        f.span,
                        format!(
                            "mutually recursive `spec fn` `{name}` is not supported in Lean 4 VCGen"
                        ),
                    );
                }
            } else {
                let idx = comp[0];
                let is_self_rec = deps.get(&idx).is_some_and(|c| c.contains(&idx));
                if is_self_rec {
                    self.emit_recursive_spec_fn(idx, &deps);
                } else {
                    self.emit_spec_fn(idx);
                }
            }
        }
    }

    fn emit_recursive_spec_fn(&mut self, fn_idx: usize, deps: &HashMap<usize, Vec<usize>>) {
        let f = self.fn_decls[fn_idx];
        let sig = self.sema.symbols.fns[fn_idx].clone();
        let raw_name = self.interner.resolve(f.name).to_string();
        let spec_name = self.spec_fn_lean_names[fn_idx].clone();
        let fid = FnId(fn_idx as u32);

        self.fn_name = raw_name.clone();
        self.current_type_params = sig.type_params.clone();
        self.binders.clear();
        self.hyps.clear();

        // Ensure all non-self callees are already translated.
        if let Some(callees) = deps.get(&fn_idx) {
            for &c_idx in callees {
                if c_idx != fn_idx && !self.translated_spec_fns.contains(&FnId(c_idx as u32)) {
                    self.push_unsupported(
                        VcKind::Postcondition,
                        format!("recursive spec function `{raw_name}`"),
                        f.span,
                        format!(
                            "recursive `spec fn` `{raw_name}` calls untranslatable spec function `{}`",
                            self.interner.resolve(self.fn_decls[c_idx].name)
                        ),
                    );
                    return;
                }
            }
        }

        let Some((dec_expr, dec_span)) = f.contracts.iter().find_map(|c| match c {
            ContractClause::Decreases { expr, span } => Some((expr, *span)),
            _ => None,
        }) else {
            self.push_unsupported(
                VcKind::Postcondition,
                format!("recursive spec function `{raw_name}`"),
                f.span,
                format!("recursive `spec fn` `{raw_name}` is missing a `decreases` clause"),
            );
            return;
        };

        let Some(ret_lean_ty) = self.lean_type_for(&sig.ret) else {
            self.push_unsupported(
                VcKind::Postcondition,
                format!("recursive spec function `{raw_name}`"),
                f.span,
                format!(
                    "return type of recursive `spec fn` `{raw_name}` is outside the supported Lean 4 fragment"
                ),
            );
            return;
        };

        let mut param_vars: HashMap<Symbol, String> = HashMap::new();
        let mut param_decls: Vec<(String, String)> = Vec::with_capacity(sig.params.len());
        let mut param_bounds: Vec<String> = Vec::new();
        for p in &sig.params {
            let Some(pty) = self.lean_type_for(&p.ty) else {
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("recursive spec function `{raw_name}`"),
                    f.span,
                    format!(
                        "parameter `{}` of recursive `spec fn` `{raw_name}` has unsupported type in Lean 4 VCGen",
                        self.interner.resolve(p.name)
                    ),
                );
                return;
            };
            let lean_var = sanitize_lean_ident(self.interner.resolve(p.name));
            self.collect_type_bounds(&p.ty, &lean_var, &mut param_bounds);
            param_vars.insert(p.name, lean_var.clone());
            param_decls.push((lean_var, pty));
        }

        let param_env = TranslateEnv {
            var_expr: &param_vars,
            old_expr: &param_vars,
            result_term: None,
            type_subst: &[],
            active_type_params: &sig.type_params,
        };

        // Translate `decreases` BEFORE adding `fid` to `translated_spec_fns`.
        let Some(dec_str) = self.translate_term_in(dec_expr, &param_env, false) else {
            self.push_unsupported(
                VcKind::Postcondition,
                format!("recursive spec function `{raw_name}`"),
                dec_span,
                format!(
                    "`decreases` measure of recursive `spec fn` `{raw_name}` cannot be translated into Lean 4"
                ),
            );
            return;
        };

        // Pre-insert `fid` and mark `active_rec_spec_fn` while translating the body.
        self.translated_spec_fns.insert(fid);
        self.active_rec_spec_fn = Some(fid);
        let body_str = if sig.ret == Ty::Prop {
            self.translate_spec_block_prop(&f.body, &param_env)
        } else {
            self.translate_spec_block_term(&f.body, &param_env, false)
        };
        self.active_rec_spec_fn = None;

        let Some(body_str) = body_str else {
            self.translated_spec_fns.remove(&fid);
            self.push_unsupported(
                VcKind::Postcondition,
                format!("recursive spec function `{raw_name}`"),
                f.span,
                format!(
                    "body of recursive `spec fn` `{raw_name}` uses constructs outside the supported Lean 4 translation fragment"
                ),
            );
            return;
        };

        let guarded_body = if param_bounds.is_empty() {
            body_str
        } else {
            let Some(default_term) = self.default_lean_term(&sig.ret) else {
                self.translated_spec_fns.remove(&fid);
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("recursive spec function `{raw_name}`"),
                    f.span,
                    format!(
                        "cannot construct default fallback term for return type of recursive `spec fn` `{raw_name}`"
                    ),
                );
                return;
            };
            let bounds_prop = conjoin_props(&param_bounds);
            format!("(if ({bounds_prop}) then ({body_str}) else ({default_term}))")
        };

        let mut param_sig_str = String::new();
        for i in 0..sig.type_params.len() {
            let _ = write!(param_sig_str, " (T_{i} : Type) [Inhabited T_{i}]");
        }
        for (n, t) in &param_decls {
            let _ = write!(param_sig_str, " ({n} : {t})");
        }

        let code = format!(
            "@[grind =] noncomputable def {spec_name}{param_sig_str} : {ret_lean_ty} :=\n  {guarded_body}\ntermination_by (({dec_str}) + 1).toNat\ndecreasing_by all_goals (simp_wf; first | omega | grind)"
        );

        self.module_decls.push(LeanDecl {
            code,
            unfold_in_goal: None,
            is_recursive_spec: true,
            error_anchor: Some((raw_name, dec_span)),
        });

        // Also emit explicit per-call-site domain bound & termination VCs so bad measures produce
        // crisp span-anchored `E0500` diagnostics at the offending recursive call.
        self.gen_spec_fn_termination_vcs(fn_idx, dec_expr, &dec_str);
        self.current_type_params.clear();
    }

    fn default_lean_term(&self, ty: &Ty) -> Option<String> {
        match ty {
            Ty::Int(_, _) | Ty::IntVar | Ty::MathInt | Ty::MathNat => Some("0".into()),
            Ty::Bool => Some("false".into()),
            Ty::Unit | Ty::Never => Some("()".into()),
            Ty::Prop => Some("False".into()),
            Ty::Param { index, .. } => Some(format!("(default : T_{index})")),
            Ty::Seq(elem) | Ty::Slice(elem) | Ty::Array(elem, _) => {
                let elem_lean = self.lean_type_for(elem)?;
                if elem_lean == "Prop" {
                    return None;
                }
                let elem_def = self.default_lean_term(elem)?;
                Some(format!(
                    "({{ len := 0, data := fun (_ : Int) => ({elem_def}) }} : Seq {elem_lean})"
                ))
            }
            Ty::Tuple(elems) => {
                if elems.is_empty() {
                    Some("()".into())
                } else if elems.len() == 1 {
                    self.default_lean_term(&elems[0])
                } else {
                    let mut defs = Vec::with_capacity(elems.len());
                    for e in elems {
                        defs.push(self.default_lean_term(e)?);
                    }
                    Some(tuple_ctor_lean(&defs))
                }
            }
            Ty::Struct(sid, args) | Ty::StructView(sid, args) => {
                if !self.emitted_structs.contains(sid) {
                    return None;
                }
                let sdef = self.sema.symbols.structs.get(sid.0 as usize)?;
                let mut fdefs = Vec::with_capacity(sdef.fields.len());
                for f in &sdef.fields {
                    let fty = f.ty.subst(args);
                    let ft = self.default_lean_term(&fty)?;
                    fdefs.push(ft);
                }
                self.lean_struct_ctor_app(*sid, args, &fdefs)
            }
            Ty::Enum(eid, args) | Ty::EnumView(eid, args) => {
                if !self.emitted_enums.contains(eid) {
                    return None;
                }
                let edef = self.sema.symbols.enums.get(eid.0 as usize)?;
                for (v_idx, vdef) in edef.variants.iter().enumerate() {
                    let mut fdefs = Vec::with_capacity(vdef.fields.len());
                    let mut ok = true;
                    for fty in &vdef.fields {
                        let sub_fty = fty.subst(args);
                        if let Some(ft) = self.default_lean_term(&sub_fty) {
                            fdefs.push(ft);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        return self.lean_variant_ctor_app(*eid, v_idx as u32, args, &fdefs);
                    }
                }
                None
            }
            Ty::Ref { inner, .. } => self.default_lean_term(inner),
            _ => None,
        }
    }

    fn gen_spec_fn_termination_vcs(&mut self, fn_idx: usize, dec_expr: &Expr, dec_str: &str) {
        let f = self.fn_decls[fn_idx];
        let sig = self.sema.symbols.fns[fn_idx].clone();
        let fid = FnId(fn_idx as u32);

        self.fn_name = self.interner.resolve(f.name).to_string();
        self.current_type_params = sig.type_params.clone();
        self.binders.clear();
        self.hyps.clear();
        self.var_expr.clear();
        self.var_types.clear();
        self.old_expr.clear();
        self.reborrow_scopes.clear();
        self.fresh_counter = 0;

        self.push_type_param_binders(&sig.type_params);
        for p in &sig.params {
            let lean_var = sanitize_lean_ident(self.interner.resolve(p.name));
            if let Some(lean_ty) = self.lean_type_for(&p.ty) {
                self.binders.push((lean_var.clone(), lean_ty));
                self.push_type_bounds(&p.ty, &lean_var);
                self.var_expr.insert(p.name, lean_var.clone());
                self.old_expr.insert(p.name, lean_var);
                self.var_types.insert(p.name, p.ty.clone());
            }
        }

        self.walk_spec_block_term_vcs(&f.body, fid, &sig, dec_expr, dec_str);
    }

    fn walk_spec_block_term_vcs(
        &mut self,
        block: &Block,
        fid: FnId,
        sig: &sema::FnSig,
        dec_expr: &Expr,
        dec_str: &str,
    ) {
        let saved_binders_len = self.binders.len();
        let saved_hyps_len = self.hyps.len();
        let saved_vars = self.var_expr.clone();
        let saved_old = self.old_expr.clone();
        let saved_var_types = self.var_types.clone();

        for stmt in &block.stmts {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    self.walk_spec_expr_term_vcs(value, fid, sig, dec_expr, dec_str);
                    if let Some(sym) = *name {
                        let val_ty = self
                            .sema
                            .expr_types
                            .get(&value.id())
                            .cloned()
                            .unwrap_or(Ty::Error);
                        let translated = if val_ty == Ty::Prop {
                            self.translate_prop(value, None)
                        } else {
                            self.translate_term(value, None, false)
                        };
                        self.var_types.insert(sym, val_ty);
                        if let Some(t) = translated {
                            self.var_expr.insert(sym, t.clone());
                            self.old_expr.insert(sym, t);
                        } else {
                            self.var_expr.remove(&sym);
                            self.old_expr.remove(&sym);
                        }
                    }
                }
                Stmt::Expr { expr, .. } => {
                    self.walk_spec_expr_term_vcs(expr, fid, sig, dec_expr, dec_str);
                }
                _ => {}
            }
        }
        if let Some(tail) = &block.tail {
            self.walk_spec_expr_term_vcs(tail, fid, sig, dec_expr, dec_str);
        }

        self.binders.truncate(saved_binders_len);
        self.hyps.truncate(saved_hyps_len);
        self.var_expr = saved_vars;
        self.old_expr = saved_old;
        self.var_types = saved_var_types;
    }

    fn walk_spec_expr_term_vcs(
        &mut self,
        expr: &Expr,
        fid: FnId,
        sig: &sema::FnSig,
        dec_expr: &Expr,
        dec_str: &str,
    ) {
        match expr {
            Expr::Call {
                callee, args, span, ..
            } => {
                for a in args {
                    self.walk_spec_expr_term_vcs(a, fid, sig, dec_expr, dec_str);
                }
                if self.sema.expr_defs.get(&callee.id()) == Some(&DefId::Fn(fid)) {
                    let call_targs: Vec<Ty> = self
                        .sema
                        .expr_type_args
                        .get(&expr.id())
                        .or_else(|| self.sema.expr_type_args.get(&callee.id()))
                        .cloned()
                        .unwrap_or_default();
                    let mut callee_vars: HashMap<Symbol, String> = HashMap::new();
                    let mut all_args_ok = true;
                    for (p, a) in sig.params.iter().zip(args.iter()) {
                        let inst_p_ty = p.ty.subst(&call_targs);
                        let translated = if inst_p_ty == Ty::Prop {
                            self.translate_prop(a, None)
                        } else {
                            self.translate_term(a, None, false)
                        };
                        if let Some(t) = translated {
                            let mut arg_bounds = Vec::new();
                            self.collect_type_bounds(&inst_p_ty, &t, &mut arg_bounds);
                            if !arg_bounds.is_empty() {
                                let pname = self.interner.resolve(p.name);
                                self.push_vc(
                                    VcKind::CallPrecondition,
                                    format!(
                                        "domain bound for argument `{pname}` of `{}`",
                                        self.fn_name
                                    ),
                                    *span,
                                    conjoin_props(&arg_bounds),
                                );
                            }
                            callee_vars.insert(p.name, t);
                        } else {
                            all_args_ok = false;
                        }
                    }

                    self.push_vc(
                        VcKind::CallDecreasesNonNeg,
                        format!("termination measure of `{}` is non-negative", self.fn_name),
                        *span,
                        format!("(0 <= ({dec_str}))"),
                    );

                    let callee_dec = if all_args_ok {
                        let callee_env = TranslateEnv {
                            var_expr: &callee_vars,
                            old_expr: &callee_vars,
                            result_term: None,
                            type_subst: &call_targs,
                            active_type_params: &sig.type_params,
                        };
                        self.translate_term_in(dec_expr, &callee_env, false)
                    } else {
                        None
                    };

                    if let Some(d1) = callee_dec {
                        self.push_vc(
                            VcKind::CallDecreasesStrict,
                            format!(
                                "termination measure of `{}` strictly decreases",
                                self.fn_name
                            ),
                            *span,
                            format!("(({d1}) < ({dec_str}))"),
                        );
                    } else {
                        self.push_unsupported(
                            VcKind::CallDecreasesStrict,
                            format!(
                                "termination measure of `{}` strictly decreases",
                                self.fn_name
                            ),
                            *span,
                            format!(
                                "cannot translate recursive call `decreases` measure in `{}`",
                                self.fn_name
                            ),
                        );
                    }
                }
            }
            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                self.walk_spec_expr_term_vcs(cond, fid, sig, dec_expr, dec_str);
                let cond_prop = self.translate_prop(cond, None);
                let base_hyps_len = self.hyps.len();

                if let Some(cp) = &cond_prop {
                    self.hyps.push(cp.clone());
                }
                self.walk_spec_block_term_vcs(then_block, fid, sig, dec_expr, dec_str);
                self.hyps.truncate(base_hyps_len);

                if let Some(cp) = &cond_prop {
                    self.hyps.push(format!("(¬({cp}))"));
                }
                match else_branch {
                    Some(ElseBranch::Block(b)) => {
                        self.walk_spec_block_term_vcs(b, fid, sig, dec_expr, dec_str);
                    }
                    Some(ElseBranch::If(e)) => {
                        self.walk_spec_expr_term_vcs(e, fid, sig, dec_expr, dec_str);
                    }
                    None => {}
                }
                self.hyps.truncate(base_hyps_len);
            }
            Expr::Binary { op, lhs, rhs, .. } => {
                self.walk_spec_expr_term_vcs(lhs, fid, sig, dec_expr, dec_str);
                match op {
                    BinOp::And | BinOp::Implies => {
                        let base_hyps_len = self.hyps.len();
                        if let Some(lp) = self.translate_prop(lhs, None) {
                            self.hyps.push(lp);
                        }
                        self.walk_spec_expr_term_vcs(rhs, fid, sig, dec_expr, dec_str);
                        self.hyps.truncate(base_hyps_len);
                    }
                    BinOp::Or => {
                        let base_hyps_len = self.hyps.len();
                        if let Some(lp) = self.translate_prop(lhs, None) {
                            self.hyps.push(format!("(¬({lp}))"));
                        }
                        self.walk_spec_expr_term_vcs(rhs, fid, sig, dec_expr, dec_str);
                        self.hyps.truncate(base_hyps_len);
                    }
                    _ => {
                        self.walk_spec_expr_term_vcs(rhs, fid, sig, dec_expr, dec_str);
                    }
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.walk_spec_expr_term_vcs(scrutinee, fid, sig, dec_expr, dec_str);
                let scrut_term = self.translate_term(scrutinee, None, false);
                let raw_scrut_ty = self
                    .sema
                    .expr_types
                    .get(&scrutinee.id())
                    .cloned()
                    .unwrap_or(Ty::Error);
                let scrut_ty = unwrap_ref_ty(&raw_scrut_ty);
                let mut scrut_supported = scrut_term.is_some()
                    && self.lean_type_for(&scrut_ty).is_some_and(|lt| lt != "Prop");

                let match_binders_len = self.binders.len();
                let match_hyps_len = self.hyps.len();
                let saved_vars = self.var_expr.clone();
                let saved_old = self.old_expr.clone();
                let saved_var_types = self.var_types.clone();

                let mut prior_neg_conds: Vec<String> = Vec::new();
                for arm in arms {
                    let arm_binders_len = self.binders.len();
                    let pre_wit_hyps_len = self.hyps.len();

                    self.var_expr = saved_vars.clone();
                    self.old_expr = saved_old.clone();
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

                    let has_uninhabited =
                        prepared.as_ref().is_some_and(|p| p.has_uninhabited_binder);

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

                    if let Some(prep) = &prepared {
                        for (sym, lean_v, bty) in &prep.bindings {
                            self.var_types.insert(*sym, bty.clone());
                            self.var_expr.insert(*sym, lean_v.clone());
                            self.old_expr.insert(*sym, lean_v.clone());
                        }
                    } else {
                        let mut pat_syms = Vec::new();
                        collect_pattern_bound_syms(&arm.pat, &mut pat_syms);
                        for sym in pat_syms {
                            self.var_expr.remove(&sym);
                            self.old_expr.remove(&sym);
                        }
                    }

                    self.walk_spec_expr_term_vcs(&arm.body, fid, sig, dec_expr, dec_str);
                    self.hyps.truncate(arm_base_hyps_len);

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
                }

                self.binders.truncate(match_binders_len);
                self.hyps.truncate(match_hyps_len);
                self.var_expr = saved_vars;
                self.old_expr = saved_old;
                self.var_types = saved_var_types;
            }
            Expr::Quantifier { binders, body, .. } => {
                let saved_binders_len = self.binders.len();
                let saved_hyps_len = self.hyps.len();
                let saved_vars = self.var_expr.clone();
                let saved_old = self.old_expr.clone();
                let saved_var_types = self.var_types.clone();

                for b in binders {
                    let resolved =
                        self.sema
                            .quant_binder_types
                            .get(&b.span)
                            .cloned()
                            .or_else(|| {
                                self.resolve_quant_ty_in(&b.ty, &self.current_type_params, &[])
                            });
                    if let Some(ty) = resolved
                        && let Some(lean_ty) = self.lean_type_for(&ty)
                        && lean_ty != "Prop"
                    {
                        let qname = self.fresh_name(self.interner.resolve(b.name));
                        self.binders.push((qname.clone(), lean_ty));
                        self.push_type_bounds(&ty, &qname);
                        self.var_expr.insert(b.name, qname.clone());
                        self.old_expr.insert(b.name, qname);
                        self.var_types.insert(b.name, ty);
                    } else {
                        self.var_expr.remove(&b.name);
                        self.old_expr.remove(&b.name);
                    }
                }
                self.walk_spec_expr_term_vcs(body, fid, sig, dec_expr, dec_str);

                self.binders.truncate(saved_binders_len);
                self.hyps.truncate(saved_hyps_len);
                self.var_expr = saved_vars;
                self.old_expr = saved_old;
                self.var_types = saved_var_types;
            }
            Expr::Block { block, .. } => {
                self.walk_spec_block_term_vcs(block, fid, sig, dec_expr, dec_str);
            }
            Expr::Unary { operand, .. }
            | Expr::View { expr: operand, .. }
            | Expr::Old { expr: operand, .. }
            | Expr::Cast { expr: operand, .. }
            | Expr::FieldAccess {
                target: operand, ..
            }
            | Expr::TupleIndex {
                target: operand, ..
            } => {
                self.walk_spec_expr_term_vcs(operand, fid, sig, dec_expr, dec_str);
            }
            Expr::Index { target, index, .. } => {
                self.walk_spec_expr_term_vcs(target, fid, sig, dec_expr, dec_str);
                self.walk_spec_expr_term_vcs(index, fid, sig, dec_expr, dec_str);
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.walk_spec_expr_term_vcs(receiver, fid, sig, dec_expr, dec_str);
                for a in args {
                    self.walk_spec_expr_term_vcs(a, fid, sig, dec_expr, dec_str);
                }
            }
            Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
                for e in elems {
                    self.walk_spec_expr_term_vcs(e, fid, sig, dec_expr, dec_str);
                }
            }
            Expr::ArrayRepeat { value, count, .. } => {
                self.walk_spec_expr_term_vcs(value, fid, sig, dec_expr, dec_str);
                self.walk_spec_expr_term_vcs(count, fid, sig, dec_expr, dec_str);
            }
            Expr::StructLit { fields, .. } => {
                for fld in fields {
                    self.walk_spec_expr_term_vcs(&fld.value, fid, sig, dec_expr, dec_str);
                }
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.walk_spec_expr_term_vcs(s, fid, sig, dec_expr, dec_str);
                }
                if let Some(e) = end {
                    self.walk_spec_expr_term_vcs(e, fid, sig, dec_expr, dec_str);
                }
            }
            _ => {}
        }
    }

    fn emit_spec_fn(&mut self, fn_idx: usize) {
        let f = self.fn_decls[fn_idx];
        let sig = self.sema.symbols.fns[fn_idx].clone();
        let spec_name = self.spec_fn_lean_names[fn_idx].clone();

        self.current_type_params = sig.type_params.clone();

        let Some(ret_lean_ty) = self.lean_type_for(&sig.ret) else {
            self.current_type_params.clear();
            return;
        };

        let mut param_vars: HashMap<Symbol, String> = HashMap::new();
        let mut param_decls: Vec<(String, String)> = Vec::with_capacity(sig.params.len());
        let mut param_arg_names: Vec<String> =
            Vec::with_capacity(sig.type_params.len() + sig.params.len());
        let mut param_sig_str = String::new();
        for i in 0..sig.type_params.len() {
            let _ = write!(param_sig_str, " (T_{i} : Type) [Inhabited T_{i}]");
            param_arg_names.push(format!("T_{i}"));
        }
        for p in &sig.params {
            let Some(pty) = self.lean_type_for(&p.ty) else {
                self.current_type_params.clear();
                return;
            };
            let lean_var = sanitize_lean_ident(self.interner.resolve(p.name));
            param_vars.insert(p.name, lean_var.clone());
            param_decls.push((lean_var.clone(), pty));
            param_arg_names.push(lean_var);
        }

        for (n, t) in &param_decls {
            let _ = write!(param_sig_str, " ({n} : {t})");
        }

        // Special case: `spec fn` returning `Prop` whose body is a top-level `forall`.
        if sig.ret == Ty::Prop
            && f.body.stmts.is_empty()
            && let Some(tail) = f.body.tail.as_deref()
            && matches!(
                tail,
                Expr::Quantifier {
                    kind: QuantifierKind::Forall,
                    ..
                }
            )
            && let Some(decl) = self.try_emit_quantified_spec_prop(
                &spec_name,
                &param_sig_str,
                &param_arg_names,
                &param_vars,
                &sig.type_params,
                tail,
            )
        {
            self.module_decls.push(decl);
            self.translated_spec_fns.insert(FnId(fn_idx as u32));
            self.current_type_params.clear();
            return;
        }

        // Standard `spec fn`: emit `@[simp, grind =] noncomputable def spec_<name> ... := <body>`.
        let env = TranslateEnv {
            var_expr: &param_vars,
            old_expr: &param_vars,
            result_term: None,
            type_subst: &[],
            active_type_params: &sig.type_params,
        };
        let body_str = if sig.ret == Ty::Prop {
            self.translate_spec_block_prop(&f.body, &env)
        } else {
            self.translate_spec_block_term(&f.body, &env, false)
        };
        let Some(body_str) = body_str else {
            self.current_type_params.clear();
            return;
        };

        let code = format!(
            "@[simp, grind =] noncomputable def {spec_name}{param_sig_str} : {ret_lean_ty} :=\n  {body_str}"
        );
        self.module_decls.push(LeanDecl {
            code,
            unfold_in_goal: None,
            is_recursive_spec: false,
            error_anchor: None,
        });
        self.translated_spec_fns.insert(FnId(fn_idx as u32));
        self.current_type_params.clear();
    }

    fn try_emit_quantified_spec_prop(
        &self,
        spec_name: &str,
        param_sig_str: &str,
        param_arg_names: &[String],
        param_vars: &HashMap<Symbol, String>,
        type_params: &[TypeParamDef],
        tail: &Expr,
    ) -> Option<LeanDecl> {
        let mut ext_vars = param_vars.clone();
        let mut ext_old = param_vars.clone();
        let mut q_binders: Vec<(Symbol, String, String, Option<String>)> = Vec::new();
        let mut outer_q_syms: HashSet<Symbol> = HashSet::new();

        // Peel all consecutive top-level `forall` quantifiers.
        let mut cur = tail;
        while let Expr::Quantifier {
            kind: QuantifierKind::Forall,
            binders,
            body,
            ..
        } = cur
        {
            for b in binders {
                let qname = format!("q_{}_{}", self.interner.resolve(b.name), b.span.start);
                let (lean_ty, guard) =
                    self.quant_binder_lean_ty_and_guard_in(b, &qname, type_params, &[])?;
                ext_vars.insert(b.name, qname.clone());
                ext_old.insert(b.name, qname.clone());
                outer_q_syms.insert(b.name);
                q_binders.push((b.name, qname, lean_ty, guard));
            }
            cur = body.as_ref();
        }

        if q_binders.is_empty() {
            return None;
        }

        let ext_env = TranslateEnv {
            var_expr: &ext_vars,
            old_expr: &ext_old,
            result_term: None,
            type_subst: &[],
            active_type_params: type_params,
        };
        let inner_prop = self.translate_prop_in(cur, &ext_env)?;

        // Wrap any binder type guards inside all `∀` binders so `h q1 q2 ...` has exact type `guarded_inner`.
        let mut guarded_inner = inner_prop;
        for (_, _, _, guard) in q_binders.iter().rev() {
            if let Some(g) = guard {
                guarded_inner = format!("(({g}) → ({guarded_inner}))");
            }
        }
        let mut full_body = guarded_inner.clone();
        for (_, qname, lean_ty, _) in q_binders.iter().rev() {
            full_body = format!("(∀ ({qname} : {lean_ty}), {full_body})");
        }

        // Extract covering first-order non-arithmetic trigger terms (`Seq.get` first, then `spec_*`).
        let mut seq_get_candidates: Vec<(String, HashSet<Symbol>)> = Vec::new();
        let mut spec_call_candidates: Vec<(String, HashSet<Symbol>)> = Vec::new();
        let mut inner_bound: HashSet<Symbol> = HashSet::new();
        self.collect_trigger_candidates(
            cur,
            &ext_env,
            &outer_q_syms,
            &mut inner_bound,
            &mut seq_get_candidates,
            &mut spec_call_candidates,
        );

        let mut covered: HashSet<Symbol> = HashSet::new();
        let mut chosen_triggers: Vec<String> = Vec::new();
        for (term, syms) in seq_get_candidates.into_iter().chain(spec_call_candidates) {
            if syms.iter().any(|s| !covered.contains(s)) {
                covered.extend(syms);
                if !chosen_triggers.contains(&term) {
                    chosen_triggers.push(term);
                }
            }
            if covered.len() == outer_q_syms.len() {
                break;
            }
        }

        if covered.len() != outer_q_syms.len() {
            // No covering first-order triggers found: fall back to `@[simp, grind =]` def.
            let code = format!(
                "@[simp, grind =] noncomputable def {spec_name}{param_sig_str} : Prop :=\n  {full_body}"
            );
            return Some(LeanDecl {
                code,
                unfold_in_goal: None,
                is_recursive_spec: false,
                error_anchor: None,
            });
        }

        let spec_head = if param_arg_names.is_empty() {
            spec_name.to_string()
        } else {
            format!("{spec_name} {}", param_arg_names.join(" "))
        };
        let q_sig_str: String = q_binders
            .iter()
            .map(|(_, qn, qty, _)| format!(" ({qn} : {qty})"))
            .collect();
        let q_apply_str: String = q_binders
            .iter()
            .map(|(_, qn, _, _)| qn.as_str())
            .collect::<Vec<_>>()
            .join(" ");

        let mut patterns = Vec::with_capacity(1 + chosen_triggers.len());
        patterns.push(spec_head.clone());
        patterns.extend(chosen_triggers);

        let code = format!(
            "noncomputable def {spec_name}{param_sig_str} : Prop :=\n  {full_body}\n\n\
             theorem {spec_name}_elim{param_sig_str}{q_sig_str} (h : {spec_head}) :\n  {guarded_inner} :=\n  h {q_apply_str}\n\n\
             grind_pattern {spec_name}_elim => {}",
            patterns.join(", ")
        );

        Some(LeanDecl {
            code,
            unfold_in_goal: Some(spec_name.to_string()),
            is_recursive_spec: false,
            error_anchor: None,
        })
    }

    fn collect_trigger_candidates(
        &self,
        expr: &Expr,
        env: &TranslateEnv<'_>,
        outer_q: &HashSet<Symbol>,
        inner_bound: &mut HashSet<Symbol>,
        seq_gets: &mut Vec<(String, HashSet<Symbol>)>,
        spec_calls: &mut Vec<(String, HashSet<Symbol>)>,
    ) {
        match expr {
            Expr::Index { target, index, .. } if !matches!(index.as_ref(), Expr::Range { .. }) => {
                let mut syms = HashSet::new();
                if self.trigger_arg_is_clean(target, outer_q, inner_bound, &mut syms)
                    && self.trigger_arg_is_clean(index, outer_q, inner_bound, &mut syms)
                    && !syms.is_empty()
                    && let Some(term) = self.translate_term_in(expr, env, false)
                {
                    seq_gets.push((term, syms));
                }
                self.collect_trigger_candidates(
                    target,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                self.collect_trigger_candidates(
                    index,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
            }
            Expr::Call { callee, args, .. } => {
                if let Some(&DefId::Fn(fid)) = self.sema.expr_defs.get(&callee.id())
                    && self.translated_spec_fns.contains(&fid)
                {
                    let mut syms = HashSet::new();
                    let all_clean = args
                        .iter()
                        .all(|a| self.trigger_arg_is_clean(a, outer_q, inner_bound, &mut syms));
                    if all_clean && !syms.is_empty() {
                        let callee_sig = &self.sema.symbols.fns[fid.0 as usize];
                        let term = if callee_sig.ret == Ty::Prop {
                            self.translate_prop_in(expr, env)
                        } else {
                            self.translate_term_in(expr, env, false)
                        };
                        if let Some(t) = term {
                            spec_calls.push((t, syms));
                        }
                    }
                }
                for a in args {
                    self.collect_trigger_candidates(
                        a,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    );
                }
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.collect_trigger_candidates(
                    lhs,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                self.collect_trigger_candidates(
                    rhs,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
            }
            Expr::Unary { operand, .. }
            | Expr::View { expr: operand, .. }
            | Expr::Old { expr: operand, .. }
            | Expr::Cast { expr: operand, .. }
            | Expr::FieldAccess {
                target: operand, ..
            }
            | Expr::TupleIndex {
                target: operand, ..
            } => {
                self.collect_trigger_candidates(
                    operand,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
            }
            Expr::StructLit { fields, .. } => {
                for f in fields {
                    self.collect_trigger_candidates(
                        &f.value,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    );
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.collect_trigger_candidates(
                    receiver,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                for a in args {
                    self.collect_trigger_candidates(
                        a,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    );
                }
            }
            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                self.collect_trigger_candidates(
                    cond,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                self.collect_trigger_candidates_in_block(
                    then_block,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                match else_branch {
                    Some(ElseBranch::Block(b)) => self.collect_trigger_candidates_in_block(
                        b,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    ),
                    Some(ElseBranch::If(e)) => self.collect_trigger_candidates(
                        e,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    ),
                    None => {}
                }
            }
            Expr::Block { block, .. } => {
                self.collect_trigger_candidates_in_block(
                    block,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
            }
            Expr::Quantifier { binders, body, .. } => {
                let mut added = Vec::new();
                for b in binders {
                    if inner_bound.insert(b.name) {
                        added.push(b.name);
                    }
                }
                self.collect_trigger_candidates(
                    body,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                for s in added {
                    inner_bound.remove(&s);
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.collect_trigger_candidates(
                    scrutinee,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                for arm in arms {
                    let mut pat_syms = Vec::new();
                    collect_pattern_bound_syms(&arm.pat, &mut pat_syms);
                    let mut added = Vec::new();
                    for sym in pat_syms {
                        if inner_bound.insert(sym) {
                            added.push(sym);
                        }
                    }
                    self.collect_trigger_candidates(
                        &arm.body,
                        env,
                        outer_q,
                        inner_bound,
                        seq_gets,
                        spec_calls,
                    );
                    for s in added {
                        inner_bound.remove(&s);
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_trigger_candidates_in_block(
        &self,
        block: &Block,
        env: &TranslateEnv<'_>,
        outer_q: &HashSet<Symbol>,
        inner_bound: &mut HashSet<Symbol>,
        seq_gets: &mut Vec<(String, HashSet<Symbol>)>,
        spec_calls: &mut Vec<(String, HashSet<Symbol>)>,
    ) {
        let mut added = Vec::new();
        for stmt in &block.stmts {
            if let Stmt::Let { name, value, .. } = stmt {
                self.collect_trigger_candidates(
                    value,
                    env,
                    outer_q,
                    inner_bound,
                    seq_gets,
                    spec_calls,
                );
                if let Some(sym) = name
                    && inner_bound.insert(*sym)
                {
                    added.push(*sym);
                }
            }
        }
        if let Some(tail) = &block.tail {
            self.collect_trigger_candidates(tail, env, outer_q, inner_bound, seq_gets, spec_calls);
        }
        for s in added {
            inner_bound.remove(&s);
        }
    }

    /// Returns `true` iff `expr` is a first-order, non-arithmetic term referencing
    /// no inner-bound variables, recording any referenced outer `forall` variables.
    fn trigger_arg_is_clean(
        &self,
        expr: &Expr,
        outer_q: &HashSet<Symbol>,
        inner_bound: &HashSet<Symbol>,
        covered: &mut HashSet<Symbol>,
    ) -> bool {
        match expr {
            Expr::Path { id, segments, .. } => {
                if let Some((eid, _)) = self.resolve_variant_expr(expr) {
                    return self.emitted_enums.contains(&eid);
                }
                if matches!(self.sema.expr_defs.get(id), Some(&DefId::Const(_))) {
                    return true;
                }
                if segments.len() == 1 {
                    let sym = segments[0];
                    if inner_bound.contains(&sym) {
                        return false;
                    }
                    if outer_q.contains(&sym) {
                        covered.insert(sym);
                    }
                    true
                } else {
                    false
                }
            }
            Expr::IntLit { .. } | Expr::BoolLit { .. } => true,
            Expr::View { expr: inner, .. }
            | Expr::Old { expr: inner, .. }
            | Expr::Unary {
                op: UnaryOp::Deref | UnaryOp::Ref | UnaryOp::RefMut,
                operand: inner,
                ..
            }
            | Expr::FieldAccess { target: inner, .. }
            | Expr::TupleIndex { target: inner, .. } => {
                self.trigger_arg_is_clean(inner, outer_q, inner_bound, covered)
            }
            Expr::StructLit { id, fields, .. } => {
                matches!(
                    self.sema.expr_defs.get(id),
                    Some(&DefId::Struct(sid)) if self.emitted_structs.contains(&sid)
                ) && fields
                    .iter()
                    .all(|f| self.trigger_arg_is_clean(&f.value, outer_q, inner_bound, covered))
            }
            Expr::Index { target, index, .. } if !matches!(index.as_ref(), Expr::Range { .. }) => {
                self.trigger_arg_is_clean(target, outer_q, inner_bound, covered)
                    && self.trigger_arg_is_clean(index, outer_q, inner_bound, covered)
            }
            Expr::Call { callee, args, .. } => {
                if let Some(&DefId::Fn(fid)) = self.sema.expr_defs.get(&callee.id())
                    && self.translated_spec_fns.contains(&fid)
                {
                    args.iter()
                        .all(|a| self.trigger_arg_is_clean(a, outer_q, inner_bound, covered))
                } else if let Some((eid, _)) = self.resolve_variant_call(expr, callee)
                    && self.emitted_enums.contains(&eid)
                {
                    args.iter()
                        .all(|a| self.trigger_arg_is_clean(a, outer_q, inner_bound, covered))
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    // ========================================================================
    // Pass 2: `axiom` Emission
    // ========================================================================

    fn emit_axiom(&mut self, ax_idx: usize) {
        let decl = self.axiom_decls[ax_idx];
        let sig = self.sema.symbols.axioms[ax_idx].clone();
        let raw_name = self.interner.resolve(decl.name).to_string();
        let ax_lean_name = self.axiom_lean_names[ax_idx].clone();

        self.fn_name = raw_name.clone();
        self.current_type_params = sig.type_params.clone();
        self.binders.clear();
        self.hyps.clear();

        let mut param_vars: HashMap<Symbol, String> = HashMap::new();
        let mut param_decls: Vec<(String, String)> = Vec::with_capacity(sig.params.len());
        let mut bound_hyps: Vec<String> = Vec::new();

        for p in &sig.params {
            let Some(pty) = self.lean_type_for(&p.ty) else {
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("axiom `{raw_name}`"),
                    decl.span,
                    format!(
                        "parameter `{}` of axiom `{raw_name}` has unsupported type in Lean 4 VCGen",
                        self.interner.resolve(p.name)
                    ),
                );
                self.current_type_params.clear();
                return;
            };
            let lean_var = sanitize_lean_ident(self.interner.resolve(p.name));
            self.collect_type_bounds(&p.ty, &lean_var, &mut bound_hyps);
            param_vars.insert(p.name, lean_var.clone());
            param_decls.push((lean_var, pty));
        }

        let env = TranslateEnv {
            var_expr: &param_vars,
            old_expr: &param_vars,
            result_term: None,
            type_subst: &[],
            active_type_params: &sig.type_params,
        };

        let mut req_props = Vec::new();
        let mut ens_props = Vec::new();
        for clause in &decl.contracts {
            match clause {
                ContractClause::Requires { expr, span } => {
                    if let Some(p) = self.translate_prop_in(expr, &env) {
                        req_props.push(p);
                    } else {
                        self.push_unsupported(
                            VcKind::Postcondition,
                            format!("precondition of axiom `{raw_name}`"),
                            *span,
                            "axiom `requires` clause uses constructs outside the supported Lean 4 translation fragment",
                        );
                        self.current_type_params.clear();
                        return;
                    }
                }
                ContractClause::Ensures { expr, span } => {
                    if let Some(p) = self.translate_prop_in(expr, &env) {
                        ens_props.push(p);
                    } else {
                        self.push_unsupported(
                            VcKind::Postcondition,
                            format!("postcondition of axiom `{raw_name}`"),
                            *span,
                            "axiom `ensures` clause uses constructs outside the supported Lean 4 translation fragment",
                        );
                        self.current_type_params.clear();
                        return;
                    }
                }
                _ => {}
            }
        }

        let goal = if ens_props.is_empty() {
            "True".to_string()
        } else {
            let mut acc = ens_props.last().unwrap().clone();
            for p in ens_props[..ens_props.len() - 1].iter().rev() {
                acc = format!("(({p}) ∧ ({acc}))");
            }
            acc
        };

        let mut code = format!("axiom {ax_lean_name}");
        for i in 0..sig.type_params.len() {
            let _ = write!(code, " (T_{i} : Type) [Inhabited T_{i}]");
        }
        for (n, t) in &param_decls {
            let _ = write!(code, " ({n} : {t})");
        }
        for (i, b) in bound_hyps.iter().enumerate() {
            let _ = write!(code, " (hb_{i} : {b})");
        }
        for (i, r) in req_props.iter().enumerate() {
            let _ = write!(code, " (hr_{i} : {r})");
        }
        let _ = write!(code, " : {goal}");

        self.module_decls.push(LeanDecl {
            code,
            unfold_in_goal: None,
            is_recursive_spec: false,
            error_anchor: None,
        });
        self.translated_axioms.insert(AxiomId(ax_idx as u32));
        self.current_type_params.clear();
    }

    // ========================================================================
    // Pass 3: `theorem` Proof Verification
    // ========================================================================

    fn gen_theorem(&mut self, thm_idx: usize) {
        let decl = self.theorem_decls[thm_idx];
        let sig = self.sema.symbols.theorems[thm_idx].clone();

        self.fn_name = self.interner.resolve(decl.name).to_string();
        self.current_theorem_id = Some(TheoremId(thm_idx as u32));
        self.current_type_params = sig.type_params.clone();
        self.binders.clear();
        self.hyps.clear();
        self.var_expr.clear();
        self.var_types.clear();
        self.old_expr.clear();
        self.reborrow_scopes.clear();
        self.fresh_counter = 0;

        self.push_type_param_binders(&sig.type_params);

        let mut param_unsupported = false;
        for p in &sig.params {
            let pname = self.interner.resolve(p.name);
            let lean_var = sanitize_lean_ident(pname);
            self.var_types.insert(p.name, p.ty.clone());
            if let Some(lean_ty) = self.lean_type_for(&p.ty) {
                self.binders.push((lean_var.clone(), lean_ty));
                self.push_type_bounds(&p.ty, &lean_var);
                self.var_expr.insert(p.name, lean_var.clone());
                self.old_expr.insert(p.name, lean_var);
            } else {
                param_unsupported = true;
            }
        }

        if param_unsupported {
            self.push_unsupported(
                VcKind::Postcondition,
                format!("theorem `{}`", self.fn_name),
                decl.span,
                "theorem parameter uses a type outside the supported Lean 4 translation fragment",
            );
            self.current_theorem_id = None;
            self.current_type_params.clear();
            return;
        }

        let mut ensures_clauses = Vec::new();
        for clause in &decl.contracts {
            match clause {
                ContractClause::Requires { expr, span } => {
                    if let Some(prop) = self.translate_prop(expr, None) {
                        self.hyps.push(prop);
                    } else {
                        self.push_unsupported(
                            VcKind::Postcondition,
                            format!("precondition of theorem `{}`", self.fn_name),
                            *span,
                            "theorem `requires` clause uses constructs outside the supported Lean 4 translation fragment",
                        );
                        self.current_theorem_id = None;
                        self.current_type_params.clear();
                        return;
                    }
                }
                ContractClause::Ensures { expr, span } => {
                    ensures_clauses.push((expr, *span));
                }
                _ => {}
            }
        }

        // Execute any proof steps in the theorem body.
        self.gen_proof_block(&decl.body);

        // Prove every `ensures` clause of the theorem.
        for &(expr, span) in &ensures_clauses {
            if let Some(goal) = self.translate_prop(expr, None) {
                self.push_vc(
                    VcKind::Postcondition,
                    format!("postcondition of theorem `{}`", self.fn_name),
                    span,
                    goal,
                );
            } else {
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("postcondition of theorem `{}`", self.fn_name),
                    span,
                    "theorem `ensures` clause uses constructs outside the supported Lean 4 translation fragment",
                );
            }
        }

        self.current_theorem_id = None;
        self.current_type_params.clear();
    }

    // ========================================================================
    // Pass 4: Runtime Function VC Generation
    // ========================================================================

    fn gen_fn(&mut self, fn_idx: usize) {
        let f = self.fn_decls[fn_idx];
        self.fn_name = self.interner.resolve(f.name).to_string();
        self.current_fn_idx = Some(fn_idx);
        self.current_fn_decreases = None;
        self.current_theorem_id = None;
        self.binders.clear();
        self.hyps.clear();
        self.var_expr.clear();
        self.var_types.clear();
        self.old_expr.clear();
        self.reborrow_scopes.clear();
        self.fresh_counter = 0;

        let sig = self.sema.symbols.fns.get(fn_idx).cloned();
        self.current_type_params = sig
            .as_ref()
            .map(|s| s.type_params.clone())
            .unwrap_or_default();

        if let Some(sig) = &sig {
            self.push_type_param_binders(&sig.type_params);
            for p in &sig.params {
                let pname = self.interner.resolve(p.name);
                let lean_var = sanitize_lean_ident(pname);
                let stored_ty = match &p.ty {
                    Ty::Ref { inner, .. } => (**inner).clone(),
                    other => other.clone(),
                };
                self.var_types.insert(p.name, stored_ty.clone());
                if let Some(lean_ty) = self.lean_type_for(&stored_ty)
                    && lean_ty != "Prop"
                    && !matches!(stored_ty, Ty::Unit | Ty::Never)
                {
                    self.binders.push((lean_var.clone(), lean_ty));
                    self.push_type_bounds(&stored_ty, &lean_var);
                    self.var_expr.insert(p.name, lean_var.clone());
                    self.old_expr.insert(p.name, lean_var);
                }
            }
        }

        // Inject `requires` clauses as assumptions and capture `decreases` entry snapshot.
        let mut ensures_clauses = Vec::new();
        let mut dec_clause = None;
        for clause in &f.contracts {
            match clause {
                ContractClause::Requires { expr, .. } => {
                    if let Some(prop) = self.translate_prop(expr, None) {
                        self.hyps.push(prop);
                    }
                }
                ContractClause::Ensures { expr, span } => {
                    ensures_clauses.push((expr, *span));
                }
                ContractClause::Decreases { expr, .. } => {
                    dec_clause = Some(expr);
                }
                _ => {}
            }
        }

        // Snapshot `decreases` measure BEFORE `gen_block` mutates any `mut` parameters.
        self.current_fn_decreases = dec_clause.map(|e| self.translate_term(e, None, false));

        // Walk body and verify every safety obligation and postcondition at return points.
        let ret_term = self.gen_block(&f.body, &ensures_clauses);

        // If function can fall through without returning via an explicit `return`, check `ensures`.
        if !block_always_returns(&f.body) {
            self.emit_postconditions(&ensures_clauses, ret_term.as_deref());
        }

        self.current_fn_idx = None;
        self.current_fn_decreases = None;
        self.current_type_params.clear();
    }

    fn emit_postconditions(&mut self, ensures: &[(&Expr, Span)], result_term: Option<&str>) {
        for &(expr, span) in ensures {
            if let Some(goal) = self.translate_prop(expr, result_term) {
                self.push_vc(
                    VcKind::Postcondition,
                    format!("postcondition of `{}`", self.fn_name),
                    span,
                    goal,
                );
            } else {
                self.push_unsupported(
                    VcKind::Postcondition,
                    format!("postcondition of `{}`", self.fn_name),
                    span,
                    "postcondition expression uses constructs outside the supported Lean 4 translation fragment",
                );
            }
        }
    }

    fn gen_block(&mut self, block: &Block, ensures: &[(&Expr, Span)]) -> Option<String> {
        self.reborrow_scopes.push(Vec::new());
        for stmt in &block.stmts {
            self.gen_stmt(stmt, ensures);
        }
        let res = block
            .tail
            .as_deref()
            .and_then(|e| self.gen_expr(e, ensures));
        let scope = self.reborrow_scopes.pop().unwrap_or_default();
        if !scope.is_empty() && !block_always_returns(block) {
            self.flush_reborrow_entries(&scope);
        }
        res
    }

    fn gen_stmt(&mut self, stmt: &Stmt, ensures: &[(&Expr, Span)]) {
        match stmt {
            Stmt::Let {
                is_ghost,
                name,
                value,
                span,
                ..
            } => {
                let ty = self
                    .sema
                    .locals
                    .iter()
                    .find(|l| l.name == *name && l.span == *span)
                    .map(|l| l.ty.clone())
                    .or_else(|| self.sema.expr_types.get(&value.id()).cloned())
                    .unwrap_or(Ty::Error);
                if *is_ghost {
                    if let Some(sym) = *name {
                        self.var_types.insert(sym, ty);
                        if let Some(term) = self.translate_term(value, None, false) {
                            self.var_expr.insert(sym, term);
                        }
                    }
                    return;
                }

                let mut pending_reborrow: Option<ReborrowEntry> = None;
                let val_term = if let (Some(sym), Ty::Ref { is_mut: true, .. }) = (*name, &ty) {
                    let place_expr = match value {
                        Expr::Unary {
                            op: UnaryOp::RefMut,
                            operand,
                            ..
                        } => operand.as_ref(),
                        other => other,
                    };
                    if let Some(place) = self.eval_place_lens(place_expr, ensures) {
                        let leaf = place.leaf_term.clone();
                        let entry = if place.exact {
                            ReborrowEntry {
                                local_sym: sym,
                                target: Some(ReborrowTarget {
                                    root_sym: place.root_sym,
                                    steps: place.steps,
                                }),
                                havoc_roots: vec![place.root_sym],
                            }
                        } else {
                            ReborrowEntry {
                                local_sym: sym,
                                target: None,
                                havoc_roots: vec![place.root_sym],
                            }
                        };
                        pending_reborrow = Some(entry);
                        leaf
                    } else {
                        let t = self.gen_expr(value, ensures);
                        if let Some(root) = extract_mut_arg_root_var(value) {
                            pending_reborrow = Some(ReborrowEntry {
                                local_sym: sym,
                                target: None,
                                havoc_roots: vec![root],
                            });
                        }
                        t
                    }
                } else {
                    self.gen_expr(value, ensures)
                };

                if let Some(sym) = *name {
                    let mut stored_ty = match &ty {
                        Ty::Ref { inner, .. } => (**inner).clone(),
                        other => other.clone(),
                    };
                    // `sema` assigns `Ty::Array(elem, 0)` to unannotated `[v; N]` literals;
                    // repair the stored length from the repeat count so we never assert `.len = 0`.
                    if let Expr::ArrayRepeat { count, .. } = value
                        && let Ty::Array(elem, 0) = stored_ty
                    {
                        stored_ty = match self.array_repeat_const_len(count) {
                            Some(n) => Ty::Array(elem, n),
                            None => Ty::Slice(elem),
                        };
                    }
                    self.var_types.insert(sym, stored_ty.clone());

                    if let Some(lean_ty) = self.lean_type_for(&stored_ty)
                        && lean_ty != "Prop"
                        && !matches!(stored_ty, Ty::Unit | Ty::Never)
                    {
                        let lean_v = self.fresh_name(self.interner.resolve(sym));
                        self.binders.push((lean_v.clone(), lean_ty));
                        if let Some(t) = val_term {
                            self.hyps.push(format!("({lean_v} = ({t}))"));
                        }
                        self.push_type_bounds(&stored_ty, &lean_v);
                        self.var_expr.insert(sym, lean_v);
                    } else {
                        self.var_expr.remove(&sym);
                    }

                    if let Some(entry) = pending_reborrow
                        && let Some(scope) = self.reborrow_scopes.last_mut()
                    {
                        scope.push(entry);
                    }
                }
            }

            Stmt::Assert { expr, span } => {
                if let Some(prop) = self.translate_prop(expr, None) {
                    self.push_vc(VcKind::Assert, "assertion", *span, prop.clone());
                    self.hyps.push(prop);
                } else {
                    self.push_unsupported(
                        VcKind::Assert,
                        "assertion",
                        *span,
                        "assertion expression uses constructs outside the supported Lean 4 translation fragment",
                    );
                }
            }

            Stmt::Assume { expr, .. } => {
                if let Some(prop) = self.translate_prop(expr, None) {
                    self.hyps.push(prop);
                }
            }

            Stmt::Return { value, .. } => {
                let ret_term = value.as_ref().and_then(|e| self.gen_expr(e, ensures));
                if !self.reborrow_scopes.is_empty() {
                    let active_scopes = self.reborrow_scopes.clone();
                    for scope in active_scopes.iter().rev() {
                        self.flush_reborrow_entries(scope);
                    }
                }
                self.emit_postconditions(ensures, ret_term.as_deref());
            }

            Stmt::Expr { expr, .. } => {
                let _ = self.gen_expr(expr, ensures);
            }

            Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::Error { .. } => {}
        }
    }

    /// Check all safety VCs inside an `Exec` expression and return its symbolic Lean term.
    fn gen_expr(&mut self, expr: &Expr, ensures: &[(&Expr, Span)]) -> Option<String> {
        let ty = self
            .sema
            .expr_types
            .get(&expr.id())
            .cloned()
            .unwrap_or(Ty::Error);

        match expr {
            Expr::IntLit { base, span, .. } => {
                Some(parse_int_lit_decimal(self.sources, *span, *base))
            }
            Expr::BoolLit { value, .. } => Some(if *value {
                "true".into()
            } else {
                "false".into()
            }),
            Expr::Unit { .. } => Some("()".into()),
            Expr::Path { id, segments, .. } => {
                if let Some(&DefId::Const(cid)) = self.sema.expr_defs.get(id) {
                    self.translate_const_term(cid)
                } else if let Some((eid, v_idx)) = self.resolve_variant_expr(expr) {
                    let targs = self.expr_type_args_for(expr, &[]);
                    self.lean_variant_ctor_app(eid, v_idx, &targs, &[])
                } else if segments.len() == 1 {
                    if let Some(v) = self.var_expr.get(&segments[0]) {
                        Some(v.clone())
                    } else if ty == Ty::Unit {
                        Some("()".into())
                    } else {
                        None
                    }
                } else {
                    None
                }
            }

            Expr::Unary {
                op, operand, span, ..
            } => {
                let inner = self.gen_expr(operand, ensures);
                match op {
                    UnaryOp::Neg => {
                        if let Ty::Int(Signedness::Signed, _) = &ty {
                            if let Some(t) = &inner {
                                let neg_term = format!("(-({t}))");
                                if let Some(bounds) = self.int_bounds_prop(&ty, &neg_term) {
                                    self.push_vc(
                                        VcKind::ArithOverflow,
                                        "no overflow in signed negation",
                                        *span,
                                        bounds,
                                    );
                                }
                                return Some(neg_term);
                            } else {
                                self.push_unsupported(
                                    VcKind::ArithOverflow,
                                    "no overflow in signed negation",
                                    *span,
                                    "cannot translate negated operand into Lean 4 term",
                                );
                                return self.fresh_bounded_binder("neg", &ty);
                            }
                        }
                        inner.map(|t| format!("(-({t}))"))
                    }
                    UnaryOp::Not => {
                        if ty == Ty::Bool {
                            inner.map(|t| format!("(!({t}))"))
                        } else if ty.is_machine_int() {
                            self.fresh_bounded_binder("bitnot", &ty)
                        } else {
                            None
                        }
                    }
                    UnaryOp::Deref | UnaryOp::Ref | UnaryOp::RefMut => inner,
                }
            }

            Expr::Binary {
                op, lhs, rhs, span, ..
            } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    let lt = self.gen_expr(lhs, ensures);
                    let saved_hyps_len = self.hyps.len();
                    if let Some(lp) = self.translate_prop(lhs, None) {
                        if *op == BinOp::And {
                            self.hyps.push(lp);
                        } else {
                            self.hyps.push(format!("(¬({lp}))"));
                        }
                    }
                    let rt = self.gen_expr(rhs, ensures);
                    self.hyps.truncate(saved_hyps_len);
                    return match (lt, rt) {
                        (Some(l), Some(r)) => {
                            let sym = if *op == BinOp::And { "&&" } else { "||" };
                            Some(format!("(({l}) {sym} ({r}))"))
                        }
                        _ => None,
                    };
                }

                let lt = self.gen_expr(lhs, ensures);
                let rt = self.gen_expr(rhs, ensures);

                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        let (op_sym, op_name) = match op {
                            BinOp::Add => ("+", "addition"),
                            BinOp::Sub => ("-", "subtraction"),
                            BinOp::Mul => ("*", "multiplication"),
                            _ => unreachable!(),
                        };
                        if let (Some(l), Some(r)) = (&lt, &rt) {
                            let res = format!("(({l}) {op_sym} ({r}))");
                            if let Some(bounds) = self.int_bounds_prop(&ty, &res) {
                                self.push_vc(
                                    VcKind::ArithOverflow,
                                    format!("no overflow in {op_name}"),
                                    *span,
                                    bounds,
                                );
                            }
                            Some(res)
                        } else if ty.is_machine_int() {
                            self.push_unsupported(
                                VcKind::ArithOverflow,
                                format!("no overflow in {op_name}"),
                                *span,
                                format!("cannot translate operand of `{op_name}` into Lean 4 term"),
                            );
                            self.fresh_bounded_binder("arith", &ty)
                        } else {
                            None
                        }
                    }
                    BinOp::Div | BinOp::Rem => {
                        if let (Some(l), Some(r)) = (&lt, &rt) {
                            if let Ty::Int(sign, width) = &ty {
                                let goal = match sign {
                                    Signedness::Unsigned => format!("(({r}) ≠ 0)"),
                                    Signedness::Signed => {
                                        let (min_s, _) = int_range_strings(
                                            Signedness::Signed,
                                            *width,
                                            self.ptr_width,
                                        );
                                        format!("(({r}) ≠ 0 ∧ ¬(({l}) = {min_s} ∧ ({r}) = -1))")
                                    }
                                };
                                self.push_vc(
                                    VcKind::DivByZero,
                                    "divisor is non-zero and division does not overflow",
                                    *span,
                                    goal,
                                );
                            }
                            let fn_name = if *op == BinOp::Div {
                                "Int.tdiv"
                            } else {
                                "Int.tmod"
                            };
                            let tdiv_term = format!("({fn_name} ({l}) ({r}))");
                            if matches!(ty, Ty::Int(Signedness::Unsigned, _)) {
                                let ediv_op = if *op == BinOp::Div { "/" } else { "%" };
                                if let Some(fresh) = self.fresh_bounded_binder("udiv", &ty) {
                                    self.hyps.push(format!("({fresh} = ({tdiv_term}))"));
                                    self.hyps
                                        .push(format!("({fresh} = (({l}) {ediv_op} ({r})))"));
                                    return Some(fresh);
                                }
                            }
                            Some(tdiv_term)
                        } else if ty.is_machine_int() {
                            self.push_unsupported(
                                VcKind::DivByZero,
                                "divisor is non-zero and division does not overflow",
                                *span,
                                "cannot translate division/remainder operand into Lean 4 term",
                            );
                            self.fresh_bounded_binder("div", &ty)
                        } else {
                            None
                        }
                    }
                    BinOp::Shl | BinOp::Shr => {
                        if let Ty::Int(_, width) = &ty {
                            let bits = width.bytes(self.ptr_width) * 8;
                            if let Some(r) = &rt {
                                self.push_vc(
                                    VcKind::ShiftBounds,
                                    format!("shift amount within 0..{bits}"),
                                    *span,
                                    format!("(0 <= ({r}) ∧ ({r}) < {bits})"),
                                );
                            } else {
                                self.push_unsupported(
                                    VcKind::ShiftBounds,
                                    format!("shift amount within 0..{bits}"),
                                    *span,
                                    "cannot translate shift amount into Lean 4 term",
                                );
                            }
                            self.fresh_bounded_binder("shift", &ty)
                        } else {
                            None
                        }
                    }
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                        if ty.is_machine_int() {
                            self.fresh_bounded_binder("bitop", &ty)
                        } else {
                            None
                        }
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        if let (Some(l), Some(r)) = (&lt, &rt) {
                            let sym = match op {
                                BinOp::Eq => "=",
                                BinOp::Ne => "≠",
                                BinOp::Lt => "<",
                                BinOp::Le => "<=",
                                BinOp::Gt => ">",
                                BinOp::Ge => ">=",
                                _ => unreachable!(),
                            };
                            Some(format!("(if (({l}) {sym} ({r})) then true else false)"))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }

            Expr::Cast {
                expr: inner, span, ..
            } => {
                let src_term = self.gen_expr(inner, ensures);
                let src_ty = self
                    .sema
                    .expr_types
                    .get(&inner.id())
                    .cloned()
                    .unwrap_or(Ty::Error);
                if ty.is_machine_int() {
                    if src_ty == Ty::Bool {
                        let fresh = self.fresh_name("bool_cast");
                        self.binders.push((fresh.clone(), "Int".into()));
                        self.hyps.push(format!("(0 <= ({fresh}) ∧ ({fresh}) <= 1)"));
                        if let Some(bt) = src_term {
                            self.hyps
                                .push(format!("({fresh} = (if (({bt}) = true) then 1 else 0))"));
                        }
                        return Some(fresh);
                    }
                    if let Some(t) = &src_term {
                        if let Some(bounds) = self.int_bounds_prop(&ty, t) {
                            self.push_vc(
                                VcKind::CastRange,
                                "checked numeric cast within target range",
                                *span,
                                bounds,
                            );
                        }
                        return src_term;
                    } else {
                        self.push_unsupported(
                            VcKind::CastRange,
                            "checked numeric cast within target range",
                            *span,
                            "cannot translate cast source expression into Lean 4 term",
                        );
                        return self.fresh_bounded_binder("cast", &ty);
                    }
                }
                src_term
            }

            Expr::Index {
                target,
                index,
                span,
                ..
            } => {
                let seq_term = self.gen_expr(target, ensures);
                let idx_term = self.gen_expr(index, ensures);
                if let (Some(seq_t), Some(idx_t)) = (&seq_term, &idx_term) {
                    self.push_vc(
                        VcKind::SliceBounds,
                        "index within slice/array bounds (erased bounds check)",
                        *span,
                        format!("(0 <= ({idx_t}) ∧ ({idx_t}) < ({seq_t}).len)"),
                    );
                    if let Some(fresh) = self.fresh_bounded_binder("idx_val", &ty) {
                        self.hyps
                            .push(format!("({fresh} = (Seq.get ({seq_t}) ({idx_t})))"));
                        return Some(fresh);
                    }
                    None
                } else {
                    self.push_unsupported(
                        VcKind::SliceBounds,
                        "index within slice/array bounds (erased bounds check)",
                        *span,
                        "cannot translate slice/array or index into Lean 4 term",
                    );
                    self.fresh_bounded_binder("idx_val", &ty)
                }
            }

            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let m = self.interner.resolve(*method);
                if m == "len" && args.is_empty() {
                    if let Some(seq_t) = self.gen_expr(receiver, ensures) {
                        return Some(format!("({seq_t}).len"));
                    }
                    return self.target_len_term(receiver);
                }
                let recv_term = self.gen_expr(receiver, ensures);
                for a in args {
                    let _ = self.gen_expr(a, ensures);
                }
                if m == "as_nat" && args.is_empty() {
                    return recv_term;
                }
                if matches!(
                    m,
                    "wrapping_add"
                        | "wrapping_sub"
                        | "wrapping_mul"
                        | "saturating_add"
                        | "saturating_sub"
                ) && ty.is_machine_int()
                {
                    return self.fresh_bounded_binder(m, &ty);
                }
                None
            }

            Expr::Assign {
                op,
                target,
                value,
                span,
                ..
            } => {
                self.gen_assign(*op, target, value, *span, ensures);
                None
            }

            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => self.gen_if(cond, then_block, else_branch.as_ref(), &ty, ensures),

            Expr::Match {
                scrutinee, arms, ..
            } => self.gen_match(scrutinee, arms, &ty, ensures),

            Expr::While {
                cond,
                contracts,
                body,
                ..
            } => {
                self.gen_while(cond, contracts, body, ensures);
                None
            }

            Expr::Loop {
                contracts, body, ..
            } => {
                self.gen_loop(contracts, body, ensures);
                None
            }

            Expr::ProofBlock { block, .. } => {
                self.gen_proof_block(block);
                None
            }

            Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => {
                self.gen_block(block, ensures)
            }

            Expr::Call {
                callee, args, span, ..
            } => {
                if let Some((eid, v_idx)) = self.resolve_variant_call(expr, callee) {
                    let mut arg_terms = Vec::with_capacity(args.len());
                    let mut all_some = true;
                    for a in args {
                        match self.gen_expr(a, ensures) {
                            Some(t) => arg_terms.push(t),
                            None => all_some = false,
                        }
                    }
                    if !all_some {
                        return None;
                    }
                    let mut targs = self.expr_type_args_for(expr, &[]);
                    if targs.is_empty() {
                        targs = self.expr_type_args_for(callee, &[]);
                    }
                    self.lean_variant_ctor_app(eid, v_idx, &targs, &arg_terms)
                } else {
                    self.gen_call(expr.id(), callee, args, *span, ensures)
                }
            }

            Expr::Tuple { elems, .. } => {
                let mut elem_terms = Vec::with_capacity(elems.len());
                let mut all_some = true;
                for e in elems {
                    match self.gen_expr(e, ensures) {
                        Some(t) => elem_terms.push(t),
                        None => all_some = false,
                    }
                }
                if all_some {
                    Some(tuple_ctor_lean(&elem_terms))
                } else {
                    None
                }
            }

            Expr::TupleIndex { target, index, .. } => {
                let t_term = self.gen_expr(target, ensures)?;
                let arity = self.expr_tuple_arity(target)?;
                if (*index as usize) >= arity {
                    return None;
                }
                Some(tuple_proj_lean(&t_term, *index as usize, arity))
            }

            Expr::Array { elems, .. } => {
                let mut elem_terms = Vec::with_capacity(elems.len());
                for e in elems {
                    elem_terms.push(self.gen_expr(e, ensures));
                }
                let elem_ty = match &ty {
                    Ty::Array(e, _) => e.as_ref().clone(),
                    _ => elems
                        .first()
                        .and_then(|e| self.sema.expr_types.get(&e.id()).cloned())
                        .unwrap_or(Ty::Error),
                };
                let lean_elem = self.lean_type_for(&elem_ty)?;
                if lean_elem == "Prop" {
                    return None;
                }
                let arr_var = self.fresh_name("arr");
                self.binders
                    .push((arr_var.clone(), format!("(Seq {lean_elem})")));
                self.hyps
                    .push(format!("(({arr_var}).len = {})", elems.len()));
                let mut bounds = Vec::new();
                self.collect_seq_elem_bounds(&elem_ty, &arr_var, 0, &mut bounds);
                self.hyps.extend(bounds);
                for (i, et) in elem_terms.into_iter().enumerate() {
                    if let Some(t) = et {
                        self.hyps
                            .push(format!("((Seq.get ({arr_var}) {i}) = ({t}))"));
                    }
                }
                Some(arr_var)
            }

            Expr::ArrayRepeat { value, count, .. } => {
                let val_term = self.gen_expr(value, ensures);
                let cnt_term = self.gen_expr(count, ensures);
                let elem_ty = match &ty {
                    Ty::Array(e, _) => e.as_ref().clone(),
                    _ => self
                        .sema
                        .expr_types
                        .get(&value.id())
                        .cloned()
                        .unwrap_or(Ty::Error),
                };
                let lean_elem = self.lean_type_for(&elem_ty)?;
                if lean_elem == "Prop" {
                    return None;
                }
                let arr_var = self.fresh_name("arr");
                self.binders
                    .push((arr_var.clone(), format!("(Seq {lean_elem})")));
                if let Some(cnt) = cnt_term {
                    self.hyps.push(format!("(({arr_var}).len = ({cnt}))"));
                }
                let mut bounds = Vec::new();
                self.collect_seq_elem_bounds(&elem_ty, &arr_var, 0, &mut bounds);
                self.hyps.extend(bounds);
                if let Some(val) = val_term {
                    self.hyps.push(format!(
                        "(∀ (k : Int), ((Seq.get ({arr_var}) k) = ({val})))"
                    ));
                }
                Some(arr_var)
            }

            Expr::StructLit { id, fields, .. } => {
                // Evaluate ALL field initializers in source order FIRST to preserve side effects & VCs.
                let mut evaled: Vec<(Symbol, Option<String>)> = Vec::with_capacity(fields.len());
                for f in fields {
                    let t = self.gen_expr(&f.value, ensures);
                    evaled.push((f.name, t));
                }
                let &DefId::Struct(sid) = self.sema.expr_defs.get(id)? else {
                    return None;
                };
                if !self.emitted_structs.contains(&sid) {
                    return None;
                }
                let sdef = self.sema.symbols.structs.get(sid.0 as usize)?;
                let mut ordered_terms = Vec::with_capacity(sdef.fields.len());
                for decl_field in &sdef.fields {
                    let val_term = evaled
                        .iter()
                        .find(|(name, _)| *name == decl_field.name)
                        .and_then(|(_, t)| t.as_ref())?;
                    ordered_terms.push(val_term.clone());
                }
                let targs = self.expr_type_args_for(expr, &[]);
                self.lean_struct_ctor_app(sid, &targs, &ordered_terms)
            }

            Expr::FieldAccess { target, field, .. } => {
                let t_term = self.gen_expr(target, ensures)?;
                let sid = self.expr_struct_id(target)?;
                if !self.emitted_structs.contains(&sid) {
                    return None;
                }
                let fname = lean_field_name(self.interner.resolve(*field));
                Some(format!("({t_term}).{fname}"))
            }

            _ => None,
        }
    }

    fn eval_place_lens(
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
                } => cur = operand,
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
                    let (is_view, sid_opt, args) = match &unwrapped {
                        Ty::Struct(sid, args) => (false, Some(*sid), args.as_slice()),
                        Ty::StructView(sid, args) => (true, Some(*sid), args.as_slice()),
                        _ => (false, None, &[][..]),
                    };
                    let lean_field = lean_field_name(self.interner.resolve(field));
                    if let Some(sid) = sid_opt
                        && self.emitted_structs.contains(&sid)
                        && let Some(lean_struct_ty) = self.lean_type_for(&unwrapped)
                        && let Some(sdef) = self.sema.symbols.structs.get(sid.0 as usize)
                        && let Some(fdef) = sdef.fields.iter().find(|f| f.name == field)
                    {
                        let sub = fdef.ty.subst(args);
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
                    if let Expr::Range { start, end, .. } = index_expr {
                        if let Some(s) = start {
                            let _ = self.gen_expr(s, ensures);
                        }
                        if let Some(e) = end {
                            let _ = self.gen_expr(e, ensures);
                        }
                        exact = false;
                        cur_term = None;
                        cur_ty = match unwrap_ref_ty(&cur_ty) {
                            Ty::Slice(elem) | Ty::Array(elem, _) | Ty::Seq(elem) => Ty::Slice(elem),
                            _ => Ty::Error,
                        };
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

    fn commit_place_update(&mut self, place: &EvaluatedPlace, new_leaf: Option<String>) {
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

    fn flush_reborrow_entries(&mut self, entries: &[ReborrowEntry]) {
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

    fn gen_assign(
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
            if let Some(root_sym) = extract_assigned_root_var(target) {
                self.havoc_var(root_sym);
            }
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

    fn gen_if(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_branch: Option<&ElseBranch>,
        if_ty: &Ty,
        ensures: &[(&Expr, Span)],
    ) -> Option<String> {
        let _ = self.gen_expr(cond, ensures);
        let cond_prop = self.translate_prop(cond, None);

        let base_hyps_len = self.hyps.len();
        let saved_vars = self.var_expr.clone();

        // Then branch
        if let Some(cp) = &cond_prop {
            self.hyps.push(cp.clone());
        }
        let then_hyp_start = self.hyps.len();
        let then_val = self.gen_block(then_block, ensures);
        let then_new_hyps: Vec<String> = self.hyps.drain(then_hyp_start..).collect();
        self.hyps.truncate(base_hyps_len);
        let then_vars = self.var_expr.clone();
        let then_returns = block_always_returns(then_block);

        // Else branch
        self.var_expr = saved_vars.clone();
        if let Some(cp) = &cond_prop {
            self.hyps.push(format!("(¬({cp}))"));
        }
        let else_hyp_start = self.hyps.len();
        let (else_val, else_returns) = match else_branch {
            Some(ElseBranch::Block(b)) => (self.gen_block(b, ensures), block_always_returns(b)),
            Some(ElseBranch::If(e)) => (self.gen_expr(e, ensures), expr_always_returns(e)),
            None => (None, false),
        };
        let else_new_hyps: Vec<String> = self.hyps.drain(else_hyp_start..).collect();
        self.hyps.truncate(base_hyps_len);
        let else_vars = self.var_expr.clone();

        // If both branches return, control never reaches the join point.
        if then_returns && else_returns {
            self.var_expr = saved_vars;
            return None;
        }

        // Guard-clause path sensitivity: if one branch always returns, the other branch's
        // condition and state MUST hold after the `if`.
        if then_returns && !else_returns {
            self.var_expr = saved_vars;
            for (&sym, old_v) in &self.var_expr.clone() {
                if let Some(ev) = else_vars.get(&sym)
                    && ev != old_v
                {
                    self.var_expr.insert(sym, ev.clone());
                }
            }
            if let Some(cp) = &cond_prop {
                self.hyps.push(format!("(¬({cp}))"));
            }
            self.hyps.extend(else_new_hyps);
            return else_val;
        }
        if !then_returns && else_returns {
            self.var_expr = saved_vars;
            for (&sym, old_v) in &self.var_expr.clone() {
                if let Some(tv) = then_vars.get(&sym)
                    && tv != old_v
                {
                    self.var_expr.insert(sym, tv.clone());
                }
            }
            if let Some(cp) = &cond_prop {
                self.hyps.push(cp.clone());
            }
            self.hyps.extend(then_new_hyps);
            return then_val;
        }

        // Lift branch-local facts guarded by `cond_prop` / `¬cond_prop` and join modified vars.
        if let Some(cp) = &cond_prop {
            for h in then_new_hyps {
                self.hyps.push(format!("(({cp}) → ({h}))"));
            }
            for h in else_new_hyps {
                self.hyps.push(format!("((¬({cp})) → ({h}))"));
            }
        }

        self.var_expr = saved_vars;
        for (&sym, old_v) in &self.var_expr.clone() {
            let tv = then_vars.get(&sym).unwrap_or(old_v);
            let ev = else_vars.get(&sym).unwrap_or(old_v);
            if tv != old_v || ev != old_v {
                let ty = self.var_types.get(&sym).cloned().unwrap_or(Ty::Error);
                if let Some(lean_ty) = self.lean_type_for(&ty)
                    && lean_ty != "Prop"
                    && !matches!(ty, Ty::Unit | Ty::Never)
                {
                    let joined = self.fresh_name(self.interner.resolve(sym));
                    self.binders.push((joined.clone(), lean_ty));
                    self.push_type_bounds(&ty, &joined);
                    if let Some(cp) = &cond_prop {
                        self.hyps.push(format!("(({cp}) → ({joined} = ({tv})))"));
                        self.hyps.push(format!("((¬({cp})) → ({joined} = ({ev})))"));
                    } else if is_seq_like(&ty) {
                        self.hyps.push(format!("(({joined}).len = ({old_v}).len)"));
                    }
                    self.var_expr.insert(sym, joined);
                } else {
                    self.var_expr.remove(&sym);
                }
            }
        }

        if else_branch.is_some()
            && let Some(joined_val) = self.fresh_bounded_binder("if_val", if_ty)
        {
            if let Some(cp) = &cond_prop {
                if let Some(tv) = then_val {
                    self.hyps
                        .push(format!("(({cp}) → ({joined_val} = ({tv})))"));
                }
                if let Some(ev) = else_val {
                    self.hyps
                        .push(format!("((¬({cp})) → ({joined_val} = ({ev})))"));
                }
            }
            return Some(joined_val);
        }

        None
    }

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
                let (is_view, enum_args): (bool, &[Ty]) = match &pat_ty {
                    Ty::Enum(_, args) => (false, args.as_slice()),
                    Ty::EnumView(_, args) => (true, args.as_slice()),
                    _ => return None,
                };
                let is_single_variant = edef.variants.len() == 1;
                let field_tys: Vec<Ty> = vdef
                    .fields
                    .iter()
                    .map(|fty| {
                        let sub = fty.subst(enum_args);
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

    fn compile_exec_pattern(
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

    fn gen_match(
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

        for (&sym, old_v) in &saved_vars {
            let modified = surviving_arms
                .iter()
                .any(|a| a.vars.get(&sym) != Some(old_v));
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

    fn gen_call(
        &mut self,
        call_id: ExprId,
        callee: &Expr,
        args: &[Expr],
        call_span: Span,
        ensures: &[(&Expr, Span)],
    ) -> Option<String> {
        // Resolve the callee function declaration and signature.
        let resolved_fn = match self.sema.expr_defs.get(&callee.id()) {
            Some(&DefId::Fn(fid)) => Some(fid.0 as usize),
            _ => {
                if let Expr::Path { segments, .. } = callee
                    && segments.len() == 1
                {
                    self.fn_decls.iter().position(|f| f.name == segments[0])
                } else {
                    None
                }
            }
        };

        let Some(fn_idx) = resolved_fn else {
            for a in args {
                let _ = self.gen_expr(a, ensures);
            }
            return None;
        };

        let callee_decl = self.fn_decls[fn_idx];
        let callee_sig = self.sema.symbols.fns[fn_idx].clone();
        let callee_name = self.interner.resolve(callee_decl.name).to_string();
        let call_targs: Vec<Ty> = self
            .sema
            .expr_type_args
            .get(&call_id)
            .or_else(|| self.sema.expr_type_args.get(&callee.id()))
            .cloned()
            .unwrap_or_default();

        enum MutArgTarget {
            Lens(EvaluatedPlace),
            Fallback(Option<Symbol>),
        }

        // 1. Evaluate arguments in order and capture pre-call terms.
        let mut pre_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut post_var_expr: HashMap<Symbol, String> = HashMap::new();
        let mut mut_arg_info: Vec<(usize, MutArgTarget, Ty)> = Vec::new();

        for (i, arg_expr) in args.iter().enumerate() {
            let param_sig = callee_sig.params.get(i);
            let is_ghost = param_sig.is_some_and(|p| p.is_ghost);
            let inst_param_ty = param_sig.map(|p| p.ty.subst(&call_targs));

            if let Some(p) = param_sig
                && !is_ghost
                && let Some(Ty::Ref {
                    is_mut: true,
                    inner,
                }) = &inst_param_ty
            {
                let place_expr = match arg_expr {
                    Expr::Unary {
                        op: UnaryOp::RefMut,
                        operand,
                        ..
                    } => operand.as_ref(),
                    other => other,
                };
                if let Some(place) = self.eval_place_lens(place_expr, ensures) {
                    if let Some(t) = &place.leaf_term {
                        pre_var_expr.insert(p.name, t.clone());
                        post_var_expr.insert(p.name, t.clone());
                    }
                    mut_arg_info.push((i, MutArgTarget::Lens(place), (**inner).clone()));
                } else {
                    if let Some(t) = self.gen_expr(arg_expr, ensures) {
                        pre_var_expr.insert(p.name, t.clone());
                        post_var_expr.insert(p.name, t);
                    }
                    mut_arg_info.push((
                        i,
                        MutArgTarget::Fallback(extract_mut_arg_root_var(arg_expr)),
                        (**inner).clone(),
                    ));
                }
                continue;
            }

            let mut arg_term = if is_ghost {
                self.translate_term(arg_expr, None, false)
            } else {
                self.gen_expr(arg_expr, ensures)
            };
            if arg_term.is_none() && inst_param_ty == Some(Ty::Unit) {
                arg_term = Some("()".into());
            }

            if let Some(p) = param_sig
                && let Some(t) = arg_term
            {
                pre_var_expr.insert(p.name, t.clone());
                post_var_expr.insert(p.name, t);
            }
        }

        // 2. Check every `requires` clause of the callee (and `decreases` if recursive) at this call site.
        {
            let pre_env = TranslateEnv {
                var_expr: &pre_var_expr,
                old_expr: &pre_var_expr,
                result_term: None,
                type_subst: &call_targs,
                active_type_params: &callee_sig.type_params,
            };
            for clause in &callee_decl.contracts {
                if let ContractClause::Requires { expr, .. } = clause {
                    if let Some(goal) = self.translate_prop_in(expr, &pre_env) {
                        self.push_vc(
                            VcKind::CallPrecondition,
                            format!("precondition of `{callee_name}`"),
                            call_span,
                            goal,
                        );
                    } else {
                        self.push_unsupported(
                            VcKind::CallPrecondition,
                            format!("precondition of `{callee_name}`"),
                            call_span,
                            format!(
                                "cannot translate `requires` clause of `{callee_name}` at call site"
                            ),
                        );
                    }
                }
            }

            let same_scc = self.current_fn_idx.is_some_and(|caller_idx| {
                matches!(
                    (
                        self.runtime_scc_of.get(&caller_idx),
                        self.runtime_scc_of.get(&fn_idx)
                    ),
                    (Some(&c_scc), Some(&t_scc)) if c_scc == t_scc
                )
            });
            if same_scc && let Some(caller_d0_opt) = self.current_fn_decreases.clone() {
                let callee_dec_expr = callee_decl.contracts.iter().find_map(|c| match c {
                    ContractClause::Decreases { expr, .. } => Some(expr),
                    _ => None,
                });
                let callee_d1_opt =
                    callee_dec_expr.and_then(|e| self.translate_term_in(e, &pre_env, false));
                match (caller_d0_opt.as_deref(), callee_d1_opt) {
                    (Some(d0), Some(d1)) => {
                        self.push_vc(
                            VcKind::CallDecreasesNonNeg,
                            format!("termination measure of `{}` is non-negative", self.fn_name),
                            call_span,
                            format!("(0 <= ({d0}))"),
                        );
                        self.push_vc(
                            VcKind::CallDecreasesStrict,
                            format!(
                                "termination measure strictly decreases on call to `{callee_name}`"
                            ),
                            call_span,
                            format!("(({d1}) < ({d0}))"),
                        );
                    }
                    _ => {
                        self.push_unsupported(
                            VcKind::CallDecreasesStrict,
                            format!("termination measure on recursive call to `{callee_name}`"),
                            call_span,
                            format!(
                                "cannot translate `decreases` measure for recursive call to `{callee_name}`"
                            ),
                        );
                    }
                }
            }
        }

        // 3. Havoc every `&mut` argument to a fresh post-call Lean binder and write back
        //    through its place lens (framing untouched sibling fields, or havocing root for subslices).
        for (param_idx, target, inner_ty) in mut_arg_info {
            let param_name = callee_sig.params[param_idx].name;
            let pre_term = pre_var_expr.get(&param_name).cloned();
            let prefix = match &target {
                MutArgTarget::Lens(place) => self.interner.resolve(place.root_sym),
                MutArgTarget::Fallback(Some(sym)) => self.interner.resolve(*sym),
                MutArgTarget::Fallback(None) => self.interner.resolve(param_name),
            };
            if let Some(post_binder) = self.fresh_bounded_binder(prefix, &inner_ty) {
                if is_seq_like(&inner_ty)
                    && let Some(pre_t) = &pre_term
                {
                    self.hyps
                        .push(format!("(({post_binder}).len = ({pre_t}).len)"));
                }
                match target {
                    MutArgTarget::Lens(place) => {
                        if place.steps.is_empty()
                            && self.var_types.get(&place.root_sym) == Some(&inner_ty)
                        {
                            self.var_expr.insert(place.root_sym, post_binder.clone());
                        } else {
                            self.commit_place_update(&place, Some(post_binder.clone()));
                        }
                    }
                    MutArgTarget::Fallback(Some(root_sym)) => {
                        self.havoc_var(root_sym);
                    }
                    MutArgTarget::Fallback(None) => {}
                }
                post_var_expr.insert(param_name, post_binder);
            } else {
                match target {
                    MutArgTarget::Lens(place) => {
                        self.commit_place_update(&place, None);
                    }
                    MutArgTarget::Fallback(Some(root_sym)) => {
                        self.havoc_var(root_sym);
                    }
                    MutArgTarget::Fallback(None) => {}
                }
            }
        }

        // 4. Bind the call return value to a fresh Lean binder (with return type bounds).
        let inst_ret_ty = callee_sig.ret.subst(&call_targs);
        let ret_term = if inst_ret_ty == Ty::Unit {
            Some("()".into())
        } else {
            self.fresh_bounded_binder(&format!("{callee_name}_ret"), &inst_ret_ty)
        };

        // 5. Inject callee `ensures` clauses as post-call hypotheses (`old(*param)` -> pre, `*param` -> post, `result` -> ret).
        let mut ensures_hyps = Vec::new();
        {
            let post_env = TranslateEnv {
                var_expr: &post_var_expr,
                old_expr: &pre_var_expr,
                result_term: ret_term.as_deref(),
                type_subst: &call_targs,
                active_type_params: &callee_sig.type_params,
            };
            for clause in &callee_decl.contracts {
                if let ContractClause::Ensures { expr, .. } = clause
                    && let Some(prop) = self.translate_prop_in(expr, &post_env)
                {
                    ensures_hyps.push(prop);
                }
            }
        }
        self.hyps.extend(ensures_hyps);

        ret_term
    }

    fn gen_proof_block(&mut self, block: &Block) {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Assert { expr, span } => {
                    if let Some(prop) = self.translate_prop(expr, None) {
                        self.push_vc(VcKind::Assert, "proof block assertion", *span, prop.clone());
                        self.hyps.push(prop);
                    } else {
                        self.push_unsupported(
                            VcKind::Assert,
                            "proof block assertion",
                            *span,
                            "proof assertion uses constructs outside the supported Lean 4 translation fragment",
                        );
                    }
                }
                Stmt::Assume { expr, .. } => {
                    if let Some(prop) = self.translate_prop(expr, None) {
                        self.hyps.push(prop);
                    }
                }
                Stmt::Let {
                    name: Some(sym),
                    value,
                    ..
                } => {
                    let ty = self
                        .sema
                        .expr_types
                        .get(&value.id())
                        .cloned()
                        .unwrap_or(Ty::Error);
                    self.var_types.insert(*sym, ty);
                    if let Some(term) = self.translate_term(value, None, false) {
                        self.var_expr.insert(*sym, term);
                    }
                }
                Stmt::Expr { expr, .. } => {
                    self.gen_proof_expr(expr);
                }
                _ => {}
            }
        }
        if let Some(tail) = &block.tail {
            self.gen_proof_expr(tail);
        }
    }

    fn gen_proof_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Call {
                callee, args, span, ..
            } => {
                self.gen_proof_lemma_call(expr.id(), callee, args, *span);
            }
            Expr::Block { block, .. } | Expr::ProofBlock { block, .. } => {
                self.gen_proof_block(block);
            }
            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                let cond_prop = self.translate_prop(cond, None);
                let base_hyps_len = self.hyps.len();
                let saved_vars = self.var_expr.clone();

                if let Some(cp) = &cond_prop {
                    self.hyps.push(cp.clone());
                }
                let then_start = self.hyps.len();
                self.gen_proof_block(then_block);
                let then_new: Vec<String> = self.hyps.drain(then_start..).collect();
                self.hyps.truncate(base_hyps_len);

                self.var_expr = saved_vars.clone();
                if let Some(cp) = &cond_prop {
                    self.hyps.push(format!("(¬({cp}))"));
                }
                let else_start = self.hyps.len();
                match else_branch {
                    Some(ElseBranch::Block(b)) => self.gen_proof_block(b),
                    Some(ElseBranch::If(e)) => self.gen_proof_expr(e),
                    None => {}
                }
                let else_new: Vec<String> = self.hyps.drain(else_start..).collect();
                self.hyps.truncate(base_hyps_len);
                self.var_expr = saved_vars;

                if let Some(cp) = &cond_prop {
                    for h in then_new {
                        self.hyps.push(format!("(({cp}) → ({h}))"));
                    }
                    for h in else_new {
                        self.hyps.push(format!("((¬({cp})) → ({h}))"));
                    }
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                let scrut_term = self.translate_term(scrutinee, None, false);
                let raw_scrut_ty = self
                    .sema
                    .expr_types
                    .get(&scrutinee.id())
                    .cloned()
                    .unwrap_or(Ty::Error);
                let scrut_ty = unwrap_ref_ty(&raw_scrut_ty);
                let mut scrut_supported = scrut_term.is_some()
                    && self.lean_type_for(&scrut_ty).is_some_and(|lt| lt != "Prop");

                let saved_vars = self.var_expr.clone();
                let saved_var_types = self.var_types.clone();

                let mut prior_neg_conds: Vec<String> = Vec::new();
                let mut lifted_arms: Vec<(String, Vec<String>)> = Vec::new();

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

                    let has_uninhabited =
                        prepared.as_ref().is_some_and(|p| p.has_uninhabited_binder);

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

                    let arm_start = self.hyps.len();
                    self.gen_proof_expr(&arm.body);
                    let arm_new: Vec<String> = self.hyps.drain(arm_start..).collect();
                    self.hyps.truncate(arm_base_hyps_len);

                    if has_uninhabited {
                        self.binders.truncate(arm_binders_len);
                        self.hyps.truncate(pre_wit_hyps_len);
                    } else if let Some(prep) = &prepared {
                        if prep.raw_cond == "True" {
                            prior_neg_conds.push("False".into());
                        } else {
                            prior_neg_conds.push(format!("(¬({}))", prep.raw_cond));
                        }
                        lifted_arms.push((eff_cond, arm_new));
                    }
                }

                self.var_expr = saved_vars;
                self.var_types = saved_var_types;

                if scrut_supported {
                    for (eff_cond, arm_new) in lifted_arms {
                        for h in arm_new {
                            self.hyps.push(format!("(({eff_cond}) → ({h}))"));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn gen_proof_lemma_call(
        &mut self,
        call_id: ExprId,
        callee: &Expr,
        args: &[Expr],
        call_span: Span,
    ) {
        let (lemma_name, type_params, params, contracts) =
            match self.sema.expr_defs.get(&callee.id()) {
                Some(&DefId::Theorem(tid)) => {
                    let decl = self.theorem_decls[tid.0 as usize];
                    let sig = &self.sema.symbols.theorems[tid.0 as usize];
                    let name = self.interner.resolve(decl.name).to_string();
                    // Anti-circularity: same-module theorems must be strictly earlier;
                    // cross-module theorems are allowed unless they form a proof cycle.
                    if let Some(cur_tid) = self.current_theorem_id {
                        let caller_mod = self.sema.symbols.theorems[cur_tid.0 as usize].module;
                        let forbidden = if sig.module == caller_mod {
                            tid.0 >= cur_tid.0
                        } else {
                            tid == cur_tid || self.theorem_reaches(tid, cur_tid)
                        };
                        if forbidden {
                            self.push_unsupported(
                            VcKind::CallPrecondition,
                            format!("lemma call `{name}` in theorem `{}`", self.fn_name),
                            call_span,
                            format!(
                                "circular or forward theorem invocation: `{}` cannot call `{name}`",
                                self.fn_name
                            ),
                        );
                            return;
                        }
                    }
                    let params: Vec<_> =
                        sig.params.iter().map(|p| (p.name, p.ty.clone())).collect();
                    (name, sig.type_params.clone(), params, &decl.contracts)
                }
                Some(&DefId::Axiom(aid)) => {
                    let decl = self.axiom_decls[aid.0 as usize];
                    let sig = &self.sema.symbols.axioms[aid.0 as usize];
                    let name = self.interner.resolve(decl.name).to_string();
                    if !self.translated_axioms.contains(&aid) {
                        self.push_unsupported(
                            VcKind::CallPrecondition,
                            format!("axiom call `{name}`"),
                            call_span,
                            format!("axiom `{name}` could not be translated into Lean 4"),
                        );
                        return;
                    }
                    let params: Vec<_> =
                        sig.params.iter().map(|p| (p.name, p.ty.clone())).collect();
                    (name, sig.type_params.clone(), params, &decl.contracts)
                }
                _ => return,
            };

        let call_targs: Vec<Ty> = self
            .sema
            .expr_type_args
            .get(&call_id)
            .or_else(|| self.sema.expr_type_args.get(&callee.id()))
            .cloned()
            .unwrap_or_default();

        let mut arg_var_expr = HashMap::new();
        for ((p_name, p_ty), a) in params.iter().zip(args.iter()) {
            let inst_p_ty = p_ty.subst(&call_targs);
            let mut translated = if inst_p_ty == Ty::Prop {
                self.translate_prop(a, None)
            } else {
                self.translate_term(a, None, false)
            };
            if translated.is_none() && inst_p_ty == Ty::Unit {
                translated = Some("()".into());
            }
            if let Some(t) = translated {
                arg_var_expr.insert(*p_name, t);
            }
        }

        let mut ensures_hyps = Vec::new();
        {
            let env = TranslateEnv {
                var_expr: &arg_var_expr,
                old_expr: &arg_var_expr,
                result_term: None,
                type_subst: &call_targs,
                active_type_params: &type_params,
            };
            for clause in contracts {
                match clause {
                    ContractClause::Requires { expr, .. } => {
                        if let Some(goal) = self.translate_prop_in(expr, &env) {
                            self.push_vc(
                                VcKind::CallPrecondition,
                                format!("precondition of lemma `{lemma_name}`"),
                                call_span,
                                goal,
                            );
                        } else {
                            self.push_unsupported(
                                VcKind::CallPrecondition,
                                format!("precondition of lemma `{lemma_name}`"),
                                call_span,
                                format!(
                                    "cannot translate `requires` clause of lemma `{lemma_name}`"
                                ),
                            );
                        }
                    }
                    ContractClause::Ensures { expr, .. } => {
                        if let Some(prop) = self.translate_prop_in(expr, &env) {
                            ensures_hyps.push(prop);
                        }
                    }
                    _ => {}
                }
            }
        }
        self.hyps.extend(ensures_hyps);
    }

    /// Generate the 4 structured loop VCs mirroring `lean/Sigillum/VCGen.lean`:
    /// 1. `VC-Init`: pre-state implies each `invariant`.
    /// 2. `VC-Guard` & `VC-Preservation`: havoc modified vars, assume `invariant`, verify guard safety,
    ///    assume `cond`, verify body + re-establish `invariant`.
    /// 3. `VC-Decreases`: assume `invariant ∧ cond`, verify `0 <= D` and `D_next < D`.
    /// 4. Post-loop state: havoc modified vars and assume `invariant` (and `¬cond` if no `break`).
    fn gen_while(
        &mut self,
        cond: &Expr,
        contracts: &[ContractClause],
        body: &Block,
        ensures: &[(&Expr, Span)],
    ) {
        let mut invariants = Vec::new();
        let mut decreases = Vec::new();
        for c in contracts {
            match c {
                ContractClause::Invariant { expr, span } => invariants.push((expr, *span)),
                ContractClause::Decreases { expr, span } => decreases.push((expr, *span)),
                _ => {}
            }
        }

        // 1. VC-Init: pre-loop state satisfies every invariant.
        for &(inv_expr, span) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.push_vc(
                    VcKind::LoopInvariantInit,
                    "loop invariant holds on entry",
                    span,
                    prop,
                );
            } else {
                self.push_unsupported(
                    VcKind::LoopInvariantInit,
                    "loop invariant holds on entry",
                    span,
                    "loop invariant uses constructs outside the supported Lean 4 translation fragment",
                );
            }
        }

        // Collect variables mutated inside the loop guard or body (automatic framing for unmodified vars).
        let mut modified = Vec::new();
        collect_modified_in_expr(cond, self.sema, &mut modified);
        collect_modified_vars(body, self.sema, &mut modified);

        let saved_binders = self.binders.clone();
        let saved_hyps = self.hyps.clone();
        let saved_vars = self.var_expr.clone();

        // 2 & 3. Inductive step: havoc modified vars (with type bounds), assume invariants.
        for &sym in &modified {
            self.havoc_var(sym);
        }
        for &(inv_expr, _) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.hyps.push(prop);
            }
        }

        // Verify loop guard safety (overflow, div-by-zero, bounds, call preconditions) under
        // the invariant state BEFORE assuming `cond`.
        let _ = self.gen_expr(cond, ensures);

        let cond_prop = self.translate_prop(cond, None);
        if let Some(cp) = &cond_prop {
            self.hyps.push(cp.clone());
        }

        // Snapshot decreases measure at loop head (`D0`) and check `0 <= D0`.
        let mut d0_terms = Vec::new();
        for &(dec_expr, span) in &decreases {
            if let Some(d0) = self.translate_term(dec_expr, None, false) {
                self.push_vc(
                    VcKind::LoopDecreasesNonNeg,
                    "loop termination measure is non-negative",
                    span,
                    format!("(0 <= ({d0}))"),
                );
                d0_terms.push((dec_expr, span, d0));
            } else {
                self.push_unsupported(
                    VcKind::LoopDecreasesNonNeg,
                    "loop termination measure is non-negative",
                    span,
                    "loop `decreases` expression cannot be translated into Lean 4 term",
                );
            }
        }

        // Verify all safety obligations inside loop body.
        let _ = self.gen_block(body, ensures);

        if !block_always_returns(body) {
            // Re-establish every invariant at end of body.
            for &(inv_expr, span) in &invariants {
                if let Some(prop) = self.translate_prop(inv_expr, None) {
                    self.push_vc(
                        VcKind::LoopInvariantPreserve,
                        "loop invariant preserved by loop body",
                        span,
                        prop,
                    );
                } else {
                    self.push_unsupported(
                        VcKind::LoopInvariantPreserve,
                        "loop invariant preserved by loop body",
                        span,
                        "loop invariant uses constructs outside the supported Lean 4 translation fragment",
                    );
                }
            }

            // Verify strict decrease `D1 < D0`.
            for (dec_expr, span, d0) in d0_terms {
                if let Some(d1) = self.translate_term(dec_expr, None, false) {
                    self.push_vc(
                        VcKind::LoopDecreasesStrict,
                        "loop termination measure strictly decreases",
                        span,
                        format!("(({d1}) < ({d0}))"),
                    );
                } else {
                    self.push_unsupported(
                        VcKind::LoopDecreasesStrict,
                        "loop termination measure strictly decreases",
                        span,
                        "loop `decreases` expression cannot be translated into Lean 4 term after body",
                    );
                }
            }
        }

        // 4. Post-loop state: restore frame, havoc modified vars (with bounds), assume `invariant`
        //    (and `¬cond` only when the loop cannot exit early via `break`).
        self.binders = saved_binders;
        self.hyps = saved_hyps;
        self.var_expr = saved_vars;
        for &sym in &modified {
            self.havoc_var(sym);
        }
        for &(inv_expr, _) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.hyps.push(prop);
            }
        }
        if !block_contains_break(body)
            && let Some(cp) = self.translate_prop(cond, None)
        {
            self.hyps.push(format!("(¬({cp}))"));
        }
    }

    fn gen_loop(&mut self, contracts: &[ContractClause], body: &Block, ensures: &[(&Expr, Span)]) {
        let mut invariants = Vec::new();
        let mut decreases = Vec::new();
        for c in contracts {
            match c {
                ContractClause::Invariant { expr, span } => invariants.push((expr, *span)),
                ContractClause::Decreases { expr, span } => decreases.push((expr, *span)),
                _ => {}
            }
        }

        for &(inv_expr, span) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.push_vc(
                    VcKind::LoopInvariantInit,
                    "loop invariant holds on entry",
                    span,
                    prop,
                );
            } else {
                self.push_unsupported(
                    VcKind::LoopInvariantInit,
                    "loop invariant holds on entry",
                    span,
                    "loop invariant uses constructs outside the supported Lean 4 translation fragment",
                );
            }
        }

        let mut modified = Vec::new();
        collect_modified_vars(body, self.sema, &mut modified);

        let saved_binders = self.binders.clone();
        let saved_hyps = self.hyps.clone();
        let saved_vars = self.var_expr.clone();

        for &sym in &modified {
            self.havoc_var(sym);
        }
        for &(inv_expr, _) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.hyps.push(prop);
            }
        }

        let mut d0_terms = Vec::new();
        for &(dec_expr, span) in &decreases {
            if let Some(d0) = self.translate_term(dec_expr, None, false) {
                self.push_vc(
                    VcKind::LoopDecreasesNonNeg,
                    "loop termination measure is non-negative",
                    span,
                    format!("(0 <= ({d0}))"),
                );
                d0_terms.push((dec_expr, span, d0));
            } else {
                self.push_unsupported(
                    VcKind::LoopDecreasesNonNeg,
                    "loop termination measure is non-negative",
                    span,
                    "loop `decreases` expression cannot be translated into Lean 4 term",
                );
            }
        }

        let _ = self.gen_block(body, ensures);

        if !block_always_returns(body) {
            for &(inv_expr, span) in &invariants {
                if let Some(prop) = self.translate_prop(inv_expr, None) {
                    self.push_vc(
                        VcKind::LoopInvariantPreserve,
                        "loop invariant preserved by loop body",
                        span,
                        prop,
                    );
                } else {
                    self.push_unsupported(
                        VcKind::LoopInvariantPreserve,
                        "loop invariant preserved by loop body",
                        span,
                        "loop invariant uses constructs outside the supported Lean 4 translation fragment",
                    );
                }
            }
            for (dec_expr, span, d0) in d0_terms {
                if let Some(d1) = self.translate_term(dec_expr, None, false) {
                    self.push_vc(
                        VcKind::LoopDecreasesStrict,
                        "loop termination measure strictly decreases",
                        span,
                        format!("(({d1}) < ({d0}))"),
                    );
                } else {
                    self.push_unsupported(
                        VcKind::LoopDecreasesStrict,
                        "loop termination measure strictly decreases",
                        span,
                        "loop `decreases` expression cannot be translated into Lean 4 term after body",
                    );
                }
            }
        }

        self.binders = saved_binders;
        self.hyps = saved_hyps;
        self.var_expr = saved_vars;
        for &sym in &modified {
            self.havoc_var(sym);
        }
        for &(inv_expr, _) in &invariants {
            if let Some(prop) = self.translate_prop(inv_expr, None) {
                self.hyps.push(prop);
            }
        }
    }

    fn target_len_term(&self, target: &Expr) -> Option<String> {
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
                Some(Ty::Array(_, n)) if *n > 0 => Some(n.to_string()),
                Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                    Ty::Array(_, n) if *n > 0 => Some(n.to_string()),
                    _ => None,
                },
                _ => None,
            },
        }
    }

    // ========================================================================
    // Spec Expression -> Lean 4 Prop / Term Translator
    // ========================================================================

    fn resolve_quant_ty_in(
        &self,
        ty_expr: &TypeExpr,
        active_type_params: &[TypeParamDef],
        type_subst: &[Ty],
    ) -> Option<Ty> {
        match ty_expr {
            TypeExpr::Primitive { prim, .. } => Some(Ty::from_prim(*prim)),
            TypeExpr::Unit { .. } => Some(Ty::Unit),
            TypeExpr::Seq { elem, .. } => Some(Ty::Seq(Box::new(self.resolve_quant_ty_in(
                elem,
                active_type_params,
                type_subst,
            )?))),
            TypeExpr::Slice { elem, .. } => Some(Ty::Slice(Box::new(self.resolve_quant_ty_in(
                elem,
                active_type_params,
                type_subst,
            )?))),
            TypeExpr::Ref { is_mut, inner, .. } => Some(Ty::Ref {
                is_mut: *is_mut,
                inner: Box::new(self.resolve_quant_ty_in(inner, active_type_params, type_subst)?),
            }),
            TypeExpr::Tuple { elems, .. } => {
                let mut resolved = Vec::with_capacity(elems.len());
                for e in elems {
                    resolved.push(self.resolve_quant_ty_in(e, active_type_params, type_subst)?);
                }
                Some(Ty::Tuple(resolved))
            }
            TypeExpr::Array { elem, len, .. } => {
                let elem_ty = self.resolve_quant_ty_in(elem, active_type_params, type_subst)?;
                let n = self.array_repeat_const_len(len)?;
                Some(Ty::Array(Box::new(elem_ty), n))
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
                    return Some(param_ty.subst(type_subst));
                }
                let def = self.sema.symbols.top_level.get(&segments[0])?.0;
                let mut resolved_args = Vec::new();
                for g in generics {
                    match g {
                        GenericArg::Type(te) => {
                            resolved_args.push(self.resolve_quant_ty_in(
                                te,
                                active_type_params,
                                type_subst,
                            )?);
                        }
                        GenericArg::Lifetime { .. } => {}
                        GenericArg::Const(_) => return None,
                    }
                }
                match def {
                    DefId::Struct(sid) => {
                        let sdef = self.sema.symbols.structs.get(sid.0 as usize)?;
                        if resolved_args.len() != sdef.type_params.len() {
                            return None;
                        }
                        Some(Ty::Struct(sid, resolved_args))
                    }
                    DefId::Enum(eid) => {
                        let edef = self.sema.symbols.enums.get(eid.0 as usize)?;
                        if resolved_args.len() != edef.type_params.len() {
                            return None;
                        }
                        Some(Ty::Enum(eid, resolved_args))
                    }
                    DefId::TypeAlias(aid) => {
                        let adef = self.sema.symbols.type_aliases.get(aid.0 as usize)?;
                        if resolved_args.len() != adef.type_params.len() {
                            return None;
                        }
                        Some(adef.ty.subst(&resolved_args))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn quant_binder_lean_ty_and_guard_in(
        &self,
        binder: &QuantBinder,
        qname: &str,
        active_type_params: &[TypeParamDef],
        type_subst: &[Ty],
    ) -> Option<(String, Option<String>)> {
        let ty = if let Some(raw_ty) = self.sema.quant_binder_types.get(&binder.span) {
            if type_subst.is_empty() {
                raw_ty.clone()
            } else {
                raw_ty.subst(type_subst)
            }
        } else {
            self.resolve_quant_ty_in(&binder.ty, active_type_params, type_subst)?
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

    fn translate_prop(&self, expr: &Expr, result_term: Option<&str>) -> Option<String> {
        let env = self.current_env(result_term);
        self.translate_prop_in(expr, &env)
    }

    fn translate_spec_block_prop(&self, block: &Block, env: &TranslateEnv<'_>) -> Option<String> {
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
                        active_type_params: env.active_type_params,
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
            active_type_params: env.active_type_params,
        };
        let mut acc = self.translate_prop_in(tail, &cur_env)?;
        for (lname, val_str) in lets.into_iter().rev() {
            acc = format!("(let {lname} := ({val_str}); {acc})");
        }
        Some(acc)
    }

    fn translate_spec_block_term(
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
                        active_type_params: env.active_type_params,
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
            active_type_params: env.active_type_params,
        };
        let mut acc = self.translate_term_in(tail, &cur_env, use_old)?;
        for (lname, val_str) in lets.into_iter().rev() {
            acc = format!("(let {lname} := ({val_str}); {acc})");
        }
        Some(acc)
    }

    fn translate_spec_call(
        &self,
        call_expr: &Expr,
        callee: &Expr,
        args: &[Expr],
        env: &TranslateEnv<'_>,
        use_old: bool,
    ) -> Option<(String, Ty)> {
        let Some(&DefId::Fn(fid)) = self.sema.expr_defs.get(&callee.id()) else {
            return None;
        };
        if !self.translated_spec_fns.contains(&fid) {
            return None;
        }
        let callee_sig = &self.sema.symbols.fns[fid.0 as usize];
        let spec_name = self.spec_fn_lean_names[fid.0 as usize].clone();

        let raw_targs: &[Ty] = self
            .sema
            .expr_type_args
            .get(&call_expr.id())
            .or_else(|| self.sema.expr_type_args.get(&callee.id()))
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if raw_targs.len() != callee_sig.type_params.len() {
            return None;
        }
        let inst_targs: Vec<Ty> = raw_targs.iter().map(|t| t.subst(env.type_subst)).collect();

        let mut translated_args = Vec::with_capacity(inst_targs.len() + args.len());
        for targ in &inst_targs {
            let lt = self.lean_type_for(targ)?;
            if lt == "Prop" {
                return None;
            }
            translated_args.push(lt);
        }
        for (i, a) in args.iter().enumerate() {
            let inst_p_ty = callee_sig.params.get(i).map(|p| p.ty.subst(&inst_targs));
            let is_prop = inst_p_ty.as_ref() == Some(&Ty::Prop);
            let t = if is_prop {
                self.translate_prop_in(a, env)?
            } else {
                self.translate_term_in(a, env, use_old)?
            };
            translated_args.push(format!("({t})"));
        }
        let call_str = if translated_args.is_empty() {
            spec_name
        } else {
            format!("({spec_name} {})", translated_args.join(" "))
        };
        let inst_ret = callee_sig.ret.subst(&inst_targs);
        Some((call_str, inst_ret))
    }

    fn translate_prop_in(&self, expr: &Expr, env: &TranslateEnv<'_>) -> Option<String> {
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
                    active_type_params: env.active_type_params,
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
                        env.type_subst,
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
                    active_type_params: env.active_type_params,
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

    fn translate_term(
        &self,
        expr: &Expr,
        result_term: Option<&str>,
        use_old: bool,
    ) -> Option<String> {
        let env = self.current_env(result_term);
        self.translate_term_in(expr, &env, use_old)
    }

    fn translate_term_in(
        &self,
        expr: &Expr,
        env: &TranslateEnv<'_>,
        use_old: bool,
    ) -> Option<String> {
        match expr {
            Expr::IntLit { base, span, .. } => {
                Some(parse_int_lit_decimal(self.sources, *span, *base))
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
                if let Some(&DefId::Const(cid)) = self.sema.expr_defs.get(id) {
                    self.translate_const_term(cid)
                } else if let Some((eid, v_idx)) = self.resolve_variant_expr(expr) {
                    let targs = self.expr_type_args_for(expr, env.type_subst);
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
                let arity = self.expr_tuple_arity_in(target, env.type_subst)?;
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
                let targs = self.expr_type_args_for(expr, env.type_subst);
                self.lean_struct_ctor_app(sid, &targs, &ordered_terms)
            }
            Expr::FieldAccess { target, field, .. } => {
                let t_term = self.translate_term_in(target, env, use_old)?;
                let sid = self.expr_struct_id_in(target, env.type_subst)?;
                if !self.emitted_structs.contains(&sid) {
                    return None;
                }
                let fname = lean_field_name(self.interner.resolve(*field));
                Some(format!("({t_term}).{fname}"))
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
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
                    let mut targs = self.expr_type_args_for(expr, env.type_subst);
                    if targs.is_empty() {
                        targs = self.expr_type_args_for(callee, env.type_subst);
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
                        active_type_params: env.active_type_params,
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
                            active_type_params: env.active_type_params,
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
                active_type_params: env.active_type_params,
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

#[derive(Clone)]
enum LensStep {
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

struct EvaluatedPlace {
    root_sym: Symbol,
    steps: Vec<LensStep>,
    leaf_term: Option<String>,
    exact: bool,
}

#[derive(Clone)]
struct ReborrowTarget {
    root_sym: Symbol,
    steps: Vec<LensStep>,
}

#[derive(Clone)]
struct ReborrowEntry {
    local_sym: Symbol,
    target: Option<ReborrowTarget>,
    havoc_roots: Vec<Symbol>,
}

struct CompiledExecPat {
    pat_term: String,
    skel_pat: String,
    skel_irrefutable: bool,
    wit_eqs: Vec<String>,
    bindings: Vec<(Symbol, String, Ty)>,
    has_uninhabited_binder: bool,
}

struct PreparedExecArm {
    wit_hyp: Option<String>,
    raw_cond: String,
    bindings: Vec<(Symbol, String, Ty)>,
    has_uninhabited_binder: bool,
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

fn collect_adt_deps_in_ty(ty: &Ty, num_structs: usize, out: &mut Vec<usize>) {
    match ty {
        Ty::Struct(sid, args) | Ty::StructView(sid, args) => {
            let idx = sid.0 as usize;
            if !out.contains(&idx) {
                out.push(idx);
            }
            for a in args {
                collect_adt_deps_in_ty(a, num_structs, out);
            }
        }
        Ty::Enum(eid, args) | Ty::EnumView(eid, args) => {
            let idx = num_structs + eid.0 as usize;
            if !out.contains(&idx) {
                out.push(idx);
            }
            for a in args {
                collect_adt_deps_in_ty(a, num_structs, out);
            }
        }
        Ty::Seq(e) | Ty::Slice(e) | Ty::Array(e, _) => {
            collect_adt_deps_in_ty(e, num_structs, out);
        }
        Ty::Ref { inner, .. } | Ty::RawPtr { inner, .. } => {
            collect_adt_deps_in_ty(inner, num_structs, out);
        }
        Ty::Tuple(elems) => {
            for e in elems {
                collect_adt_deps_in_ty(e, num_structs, out);
            }
        }
        _ => {}
    }
}

fn collect_pattern_bound_syms(pat: &Pattern, out: &mut Vec<Symbol>) {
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

fn tuple_pat_lean(elems: &[String]) -> String {
    match elems.len() {
        0 => "()".into(),
        1 => elems[0].clone(),
        _ => {
            let mut acc = elems.last().unwrap().clone();
            for e in elems[..elems.len() - 1].iter().rev() {
                acc = format!("({e}, {acc})");
            }
            acc
        }
    }
}

fn lean_field_name(name: &str) -> String {
    const KERNEL_GENERATED: &[&str] = &[
        "rec",
        "recOn",
        "casesOn",
        "noConfusion",
        "noConfusionType",
        "brecOn",
        "below",
        "ibelow",
        "binductionOn",
        "ctorIdx",
        "toCtorIdx",
        "elim",
        "sizeOf",
        "sizeOf_spec",
        "inj",
        "injEq",
    ];
    if KERNEL_GENERATED.contains(&name) {
        return format!("«field {name}»");
    }
    const LEAN_KEYWORDS: &[&str] = &[
        "abbrev",
        "at",
        "attribute",
        "axiom",
        "begin",
        "by",
        "calc",
        "class",
        "coinductive",
        "def",
        "deriving",
        "do",
        "else",
        "end",
        "example",
        "exists",
        "export",
        "extends",
        "false",
        "for",
        "forall",
        "from",
        "fun",
        "have",
        "hiding",
        "if",
        "import",
        "in",
        "inductive",
        "infix",
        "infixl",
        "infixr",
        "instance",
        "let",
        "local",
        "macro",
        "macro_rules",
        "match",
        "mut",
        "mutual",
        "namespace",
        "nomatch",
        "noncomputable",
        "notation",
        "opaque",
        "open",
        "partial",
        "postfix",
        "prefix",
        "private",
        "protected",
        "renaming",
        "return",
        "scoped",
        "section",
        "set_option",
        "show",
        "structure",
        "syntax",
        "then",
        "theorem",
        "true",
        "try",
        "universe",
        "unless",
        "unsafe",
        "variable",
        "where",
        "while",
        "with",
        "Prop",
        "Sort",
        "Type",
        "True",
        "False",
    ];
    if LEAN_KEYWORDS.contains(&name) {
        format!("«{name}»")
    } else {
        name.to_string()
    }
}

fn lean_variant_name(name: &str) -> String {
    const LEAN_RESERVED: &[&str] = &[
        "abbrev",
        "at",
        "attribute",
        "axiom",
        "begin",
        "by",
        "calc",
        "class",
        "coinductive",
        "def",
        "deriving",
        "do",
        "else",
        "end",
        "example",
        "exists",
        "export",
        "extends",
        "false",
        "for",
        "forall",
        "from",
        "fun",
        "have",
        "hiding",
        "if",
        "import",
        "in",
        "inductive",
        "infix",
        "infixl",
        "infixr",
        "instance",
        "let",
        "local",
        "macro",
        "macro_rules",
        "match",
        "mut",
        "mutual",
        "namespace",
        "nomatch",
        "noncomputable",
        "notation",
        "opaque",
        "open",
        "partial",
        "postfix",
        "prefix",
        "private",
        "protected",
        "rec",
        "renaming",
        "return",
        "scoped",
        "section",
        "set_option",
        "show",
        "structure",
        "syntax",
        "then",
        "theorem",
        "true",
        "try",
        "universe",
        "unless",
        "unsafe",
        "variable",
        "where",
        "while",
        "with",
        "Prop",
        "Sort",
        "Type",
        "True",
        "False",
        "casesOn",
        "noConfusion",
        "noConfusionType",
        "brecOn",
        "below",
        "ibelow",
        "binductionOn",
        "ctorIdx",
        "toCtorIdx",
        "elim",
    ];
    if LEAN_RESERVED.contains(&name) {
        format!("«{name}»")
    } else {
        name.to_string()
    }
}

fn parse_int_pattern_lean(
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

fn tuple_proj_lean(term: &str, idx: usize, arity: usize) -> String {
    if arity <= 1 {
        return format!("({term})");
    }
    let mut s = format!("({term})");
    for _ in 0..idx {
        s.push_str(".2");
    }
    if idx + 1 < arity {
        s.push_str(".1");
    }
    s
}

fn tuple_ctor_lean(elems: &[String]) -> String {
    match elems.len() {
        0 => "()".into(),
        1 => elems[0].clone(),
        _ => {
            let mut acc = elems.last().unwrap().clone();
            for e in elems[..elems.len() - 1].iter().rev() {
                acc = format!("(({e}), ({acc}))");
            }
            acc
        }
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
        Expr::MethodCall { receiver, args, .. } => {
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

fn collect_runtime_calls_in_block(block: &Block, sema: &SemaResult, out: &mut Vec<usize>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let {
                is_ghost: false,
                value,
                ..
            } => collect_runtime_calls_in_expr(value, sema, out),
            Stmt::Expr { expr, .. } => collect_runtime_calls_in_expr(expr, sema, out),
            Stmt::Return { value: Some(v), .. } => collect_runtime_calls_in_expr(v, sema, out),
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_runtime_calls_in_expr(tail, sema, out);
    }
}

fn collect_runtime_calls_in_expr(expr: &Expr, sema: &SemaResult, out: &mut Vec<usize>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Some(&DefId::Fn(fid)) = sema.expr_defs.get(&callee.id())
                && sema.symbols.fns[fid.0 as usize].kind != FnKind::Spec
                && !out.contains(&(fid.0 as usize))
            {
                out.push(fid.0 as usize);
            }
            collect_runtime_calls_in_expr(callee, sema, out);
            for a in args {
                collect_runtime_calls_in_expr(a, sema, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_runtime_calls_in_expr(receiver, sema, out);
            for a in args {
                collect_runtime_calls_in_expr(a, sema, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_runtime_calls_in_expr(lhs, sema, out);
            collect_runtime_calls_in_expr(rhs, sema, out);
        }
        Expr::Assign { target, value, .. } => {
            collect_runtime_calls_in_expr(target, sema, out);
            collect_runtime_calls_in_expr(value, sema, out);
        }
        Expr::Unary { operand, .. }
        | Expr::Cast { expr: operand, .. }
        | Expr::FieldAccess {
            target: operand, ..
        }
        | Expr::TupleIndex {
            target: operand, ..
        } => collect_runtime_calls_in_expr(operand, sema, out),
        Expr::Index { target, index, .. } => {
            collect_runtime_calls_in_expr(target, sema, out);
            collect_runtime_calls_in_expr(index, sema, out);
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_runtime_calls_in_expr(s, sema, out);
            }
            if let Some(e) = end {
                collect_runtime_calls_in_expr(e, sema, out);
            }
        }
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            for e in elems {
                collect_runtime_calls_in_expr(e, sema, out);
            }
        }
        Expr::ArrayRepeat { value, count, .. } => {
            collect_runtime_calls_in_expr(value, sema, out);
            collect_runtime_calls_in_expr(count, sema, out);
        }
        Expr::StructLit { fields, .. } => {
            for f in fields {
                collect_runtime_calls_in_expr(&f.value, sema, out);
            }
        }
        Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => {
            collect_runtime_calls_in_block(block, sema, out);
        }
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_runtime_calls_in_expr(cond, sema, out);
            collect_runtime_calls_in_block(then_block, sema, out);
            match else_branch {
                Some(ElseBranch::Block(b)) => collect_runtime_calls_in_block(b, sema, out),
                Some(ElseBranch::If(e)) => collect_runtime_calls_in_expr(e, sema, out),
                None => {}
            }
        }
        Expr::While { cond, body, .. } => {
            collect_runtime_calls_in_expr(cond, sema, out);
            collect_runtime_calls_in_block(body, sema, out);
        }
        Expr::Loop { body, .. } => {
            collect_runtime_calls_in_block(body, sema, out);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_runtime_calls_in_expr(scrutinee, sema, out);
            for arm in arms {
                collect_runtime_calls_in_expr(&arm.body, sema, out);
            }
        }
        _ => {}
    }
}

fn dfs_spec_fn(
    node: usize,
    deps: &HashMap<usize, Vec<usize>>,
    state: &mut HashMap<usize, u8>,
    stack: &mut Vec<usize>,
    cyclic: &mut HashSet<usize>,
    topo_order: &mut Vec<usize>,
) {
    state.insert(node, 1);
    stack.push(node);

    if let Some(callees) = deps.get(&node) {
        for &callee in callees {
            match *state.get(&callee).unwrap_or(&0) {
                0 => dfs_spec_fn(callee, deps, state, stack, cyclic, topo_order),
                1 => {
                    // Found cycle: mark every node on the cycle from `callee` up to top of stack.
                    if let Some(pos) = stack.iter().position(|&n| n == callee) {
                        for &c in &stack[pos..] {
                            cyclic.insert(c);
                        }
                    }
                }
                _ => {
                    if cyclic.contains(&callee) {
                        cyclic.insert(node);
                    }
                }
            }
        }
    }

    stack.pop();
    state.insert(node, 2);
    topo_order.push(node);
}

fn collect_spec_calls_in_block(block: &Block, sema: &SemaResult, out: &mut Vec<usize>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => collect_spec_calls_in_expr(value, sema, out),
            Stmt::Expr { expr, .. } => collect_spec_calls_in_expr(expr, sema, out),
            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } => {
                collect_spec_calls_in_expr(expr, sema, out)
            }
            Stmt::Return { value: Some(v), .. } => collect_spec_calls_in_expr(v, sema, out),
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_spec_calls_in_expr(tail, sema, out);
    }
}

fn collect_spec_calls_in_expr(expr: &Expr, sema: &SemaResult, out: &mut Vec<usize>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Some(&DefId::Fn(fid)) = sema.expr_defs.get(&callee.id())
                && sema.symbols.fns[fid.0 as usize].kind == FnKind::Spec
                && !out.contains(&(fid.0 as usize))
            {
                out.push(fid.0 as usize);
            }
            collect_spec_calls_in_expr(callee, sema, out);
            for a in args {
                collect_spec_calls_in_expr(a, sema, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_spec_calls_in_expr(receiver, sema, out);
            for a in args {
                collect_spec_calls_in_expr(a, sema, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_spec_calls_in_expr(lhs, sema, out);
            collect_spec_calls_in_expr(rhs, sema, out);
        }
        Expr::Unary { operand, .. }
        | Expr::View { expr: operand, .. }
        | Expr::Old { expr: operand, .. }
        | Expr::Cast { expr: operand, .. }
        | Expr::FieldAccess {
            target: operand, ..
        }
        | Expr::TupleIndex {
            target: operand, ..
        } => collect_spec_calls_in_expr(operand, sema, out),
        Expr::Index { target, index, .. } => {
            collect_spec_calls_in_expr(target, sema, out);
            collect_spec_calls_in_expr(index, sema, out);
        }
        Expr::Quantifier { body, .. } => collect_spec_calls_in_expr(body, sema, out),
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_spec_calls_in_expr(cond, sema, out);
            collect_spec_calls_in_block(then_block, sema, out);
            match else_branch {
                Some(ElseBranch::Block(b)) => collect_spec_calls_in_block(b, sema, out),
                Some(ElseBranch::If(e)) => collect_spec_calls_in_expr(e, sema, out),
                None => {}
            }
        }
        Expr::Block { block, .. }
        | Expr::ProofBlock { block, .. }
        | Expr::UnsafeBlock { block, .. } => collect_spec_calls_in_block(block, sema, out),
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            for e in elems {
                collect_spec_calls_in_expr(e, sema, out);
            }
        }
        Expr::ArrayRepeat { value, count, .. } => {
            collect_spec_calls_in_expr(value, sema, out);
            collect_spec_calls_in_expr(count, sema, out);
        }
        Expr::StructLit { fields, .. } => {
            for f in fields {
                collect_spec_calls_in_expr(&f.value, sema, out);
            }
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_spec_calls_in_expr(s, sema, out);
            }
            if let Some(e) = end {
                collect_spec_calls_in_expr(e, sema, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_spec_calls_in_expr(scrutinee, sema, out);
            for arm in arms {
                collect_spec_calls_in_expr(&arm.body, sema, out);
            }
        }
        _ => {}
    }
}

fn extract_assigned_root_var(target: &Expr) -> Option<Symbol> {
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

fn extract_mut_arg_root_var(expr: &Expr) -> Option<Symbol> {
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

fn block_always_returns(block: &Block) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Return { .. } => return true,
            Stmt::Expr { expr, .. } if expr_always_returns(expr) => return true,
            _ => {}
        }
    }
    block.tail.as_deref().is_some_and(expr_always_returns)
}

fn expr_always_returns(expr: &Expr) -> bool {
    match expr {
        Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => block_always_returns(block),
        Expr::If {
            then_block,
            else_branch: Some(else_br),
            ..
        } => {
            let else_ret = match else_br {
                ElseBranch::Block(b) => block_always_returns(b),
                ElseBranch::If(e) => expr_always_returns(e),
            };
            block_always_returns(then_block) && else_ret
        }
        Expr::Match { arms, .. } => {
            !arms.is_empty() && arms.iter().all(|arm| expr_always_returns(&arm.body))
        }
        _ => false,
    }
}

fn block_contains_break(block: &Block) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Break { .. } => return true,
            Stmt::Expr { expr, .. } if expr_contains_break(expr) => return true,
            _ => {}
        }
    }
    block.tail.as_deref().is_some_and(expr_contains_break)
}

fn expr_contains_break(expr: &Expr) -> bool {
    match expr {
        Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => block_contains_break(block),
        Expr::If {
            then_block,
            else_branch,
            ..
        } => {
            block_contains_break(then_block)
                || match else_branch {
                    Some(ElseBranch::Block(b)) => block_contains_break(b),
                    Some(ElseBranch::If(e)) => expr_contains_break(e),
                    None => false,
                }
        }
        // Do not recurse into inner `while`/`loop` — their `break` exits the inner loop only.
        Expr::While { .. } | Expr::Loop { .. } => false,
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_contains_break(scrutinee) || arms.iter().any(|arm| expr_contains_break(&arm.body))
        }
        _ => false,
    }
}

fn collect_modified_vars(block: &Block, sema: &SemaResult, out: &mut Vec<Symbol>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Expr { expr, .. } => collect_modified_in_expr(expr, sema, out),
            Stmt::Let { value, .. } => {
                let is_mut_ref = matches!(
                    value,
                    Expr::Unary {
                        op: UnaryOp::RefMut,
                        ..
                    }
                ) || matches!(
                    sema.expr_types.get(&value.id()),
                    Some(Ty::Ref { is_mut: true, .. })
                );
                if is_mut_ref
                    && let Some(sym) = extract_mut_arg_root_var(value)
                    && !out.contains(&sym)
                {
                    out.push(sym);
                }
                collect_modified_in_expr(value, sema, out);
            }
            Stmt::Return { value: Some(v), .. } => collect_modified_in_expr(v, sema, out),
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_modified_in_expr(tail, sema, out);
    }
}

fn collect_modified_in_expr(expr: &Expr, sema: &SemaResult, out: &mut Vec<Symbol>) {
    match expr {
        Expr::Assign { target, value, .. } => {
            if let Some(sym) = extract_assigned_root_var(target)
                && !out.contains(&sym)
            {
                out.push(sym);
            }
            collect_modified_in_expr(target, sema, out);
            collect_modified_in_expr(value, sema, out);
        }
        Expr::Call { args, .. } => {
            for arg in args {
                let is_mut_ref = matches!(
                    arg,
                    Expr::Unary {
                        op: UnaryOp::RefMut,
                        ..
                    }
                ) || matches!(
                    sema.expr_types.get(&arg.id()),
                    Some(Ty::Ref { is_mut: true, .. })
                );
                if is_mut_ref
                    && let Some(sym) = extract_mut_arg_root_var(arg)
                    && !out.contains(&sym)
                {
                    out.push(sym);
                }
                collect_modified_in_expr(arg, sema, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_modified_in_expr(receiver, sema, out);
            for arg in args {
                collect_modified_in_expr(arg, sema, out);
            }
        }
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_modified_in_expr(cond, sema, out);
            collect_modified_vars(then_block, sema, out);
            match else_branch {
                Some(ElseBranch::Block(b)) => collect_modified_vars(b, sema, out),
                Some(ElseBranch::If(e)) => collect_modified_in_expr(e, sema, out),
                None => {}
            }
        }
        Expr::While { cond, body, .. } => {
            collect_modified_in_expr(cond, sema, out);
            collect_modified_vars(body, sema, out);
        }
        Expr::Loop { body, .. }
        | Expr::Block { block: body, .. }
        | Expr::UnsafeBlock { block: body, .. } => collect_modified_vars(body, sema, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_modified_in_expr(lhs, sema, out);
            collect_modified_in_expr(rhs, sema, out);
        }
        Expr::Unary { operand, .. } => collect_modified_in_expr(operand, sema, out),
        Expr::Cast { expr: inner, .. } => collect_modified_in_expr(inner, sema, out),
        Expr::Index { target, index, .. } => {
            collect_modified_in_expr(target, sema, out);
            collect_modified_in_expr(index, sema, out);
        }
        Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
            for e in elems {
                collect_modified_in_expr(e, sema, out);
            }
        }
        Expr::ArrayRepeat { value, count, .. } => {
            collect_modified_in_expr(value, sema, out);
            collect_modified_in_expr(count, sema, out);
        }
        Expr::StructLit { fields, .. } => {
            for f in fields {
                collect_modified_in_expr(&f.value, sema, out);
            }
        }
        Expr::FieldAccess { target, .. } | Expr::TupleIndex { target, .. } => {
            collect_modified_in_expr(target, sema, out);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_modified_in_expr(scrutinee, sema, out);
            for arm in arms {
                let mut pat_syms = Vec::new();
                collect_pattern_bound_syms(&arm.pat, &mut pat_syms);
                let mut arm_mods = Vec::new();
                collect_modified_in_expr(&arm.body, sema, &mut arm_mods);
                for sym in arm_mods {
                    if !pat_syms.contains(&sym) && !out.contains(&sym) {
                        out.push(sym);
                    }
                }
            }
        }
        _ => {}
    }
}

fn sanitize_lean_ident(name: &str) -> String {
    format!("v_{name}")
}

fn precompute_lean_names(
    sema: &SemaResult,
    interner: &Interner,
) -> (Vec<String>, Vec<String>, Vec<String>, Vec<String>) {
    let mut used = HashSet::new();
    let module_underscored = |mid: ModuleId| -> String {
        sema.symbols
            .modules
            .get(mid.0 as usize)
            .map(|m| {
                m.path
                    .iter()
                    .map(|s| interner.resolve(*s))
                    .collect::<Vec<_>>()
                    .join("_")
            })
            .unwrap_or_default()
    };
    let make_candidate = |prefix: &str, module: ModuleId, name: Symbol| -> String {
        let raw = interner.resolve(name);
        if module == ModuleId::ROOT {
            format!("{prefix}_{raw}")
        } else {
            let mod_u = module_underscored(module);
            if mod_u.is_empty() {
                format!("{prefix}_{raw}")
            } else {
                format!("{prefix}_{mod_u}_{raw}")
            }
        }
    };
    let mut alloc = |candidate: String| -> String {
        if used.insert(candidate.clone()) {
            return candidate;
        }
        let mut n = 1usize;
        loop {
            let alt = format!("{candidate}_{n}");
            if used.insert(alt.clone()) {
                return alt;
            }
            n += 1;
        }
    };

    let mut struct_names = vec![String::new(); sema.symbols.structs.len()];
    let mut enum_names = vec![String::new(); sema.symbols.enums.len()];
    let mut spec_fn_names = vec![String::new(); sema.symbols.fns.len()];
    let mut axiom_names = vec![String::new(); sema.symbols.axioms.len()];

    // Reserve ModuleId::ROOT declarations first so root items keep exact unprefixed Lean names.
    for root_pass in [true, false] {
        for (i, s) in sema.symbols.structs.iter().enumerate() {
            if (s.module == ModuleId::ROOT) == root_pass {
                struct_names[i] = alloc(make_candidate("struct", s.module, s.name));
            }
        }
        for (i, e) in sema.symbols.enums.iter().enumerate() {
            if (e.module == ModuleId::ROOT) == root_pass {
                enum_names[i] = alloc(make_candidate("enum", e.module, e.name));
            }
        }
        for (i, f) in sema.symbols.fns.iter().enumerate() {
            if f.kind == FnKind::Spec && (f.module == ModuleId::ROOT) == root_pass {
                spec_fn_names[i] = alloc(make_candidate("spec", f.module, f.name));
            }
        }
        for (i, a) in sema.symbols.axioms.iter().enumerate() {
            if (a.module == ModuleId::ROOT) == root_pass {
                axiom_names[i] = alloc(make_candidate("ax", a.module, a.name));
            }
        }
    }

    (struct_names, enum_names, spec_fn_names, axiom_names)
}

fn collect_theorem_calls_in_block(block: &Block, sema: &SemaResult, out: &mut Vec<TheoremId>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Expr { expr, .. } => collect_theorem_calls_in_expr(expr, sema, out),
            Stmt::Let { value, .. } => collect_theorem_calls_in_expr(value, sema, out),
            Stmt::Assert { expr, .. } | Stmt::Assume { expr, .. } => {
                collect_theorem_calls_in_expr(expr, sema, out);
            }
            Stmt::Return { value: Some(v), .. } => collect_theorem_calls_in_expr(v, sema, out),
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        collect_theorem_calls_in_expr(tail, sema, out);
    }
}

fn collect_theorem_calls_in_expr(expr: &Expr, sema: &SemaResult, out: &mut Vec<TheoremId>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Some(&DefId::Theorem(tid)) = sema.expr_defs.get(&callee.id())
                && !out.contains(&tid)
            {
                out.push(tid);
            }
            collect_theorem_calls_in_expr(callee, sema, out);
            for a in args {
                collect_theorem_calls_in_expr(a, sema, out);
            }
        }
        Expr::Block { block, .. }
        | Expr::ProofBlock { block, .. }
        | Expr::UnsafeBlock { block, .. } => collect_theorem_calls_in_block(block, sema, out),
        Expr::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            collect_theorem_calls_in_expr(cond, sema, out);
            collect_theorem_calls_in_block(then_block, sema, out);
            match else_branch {
                Some(ElseBranch::Block(b)) => collect_theorem_calls_in_block(b, sema, out),
                Some(ElseBranch::If(e)) => collect_theorem_calls_in_expr(e, sema, out),
                None => {}
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_theorem_calls_in_expr(scrutinee, sema, out);
            for arm in arms {
                collect_theorem_calls_in_expr(&arm.body, sema, out);
            }
        }
        _ => {}
    }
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
