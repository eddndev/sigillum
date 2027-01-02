use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use lexer::Interner;
use parser::{Expr, FnKind};
use sema::{AdtOwner, DefId, EnumId, ModuleId, SemaResult, StructId, Ty};

use super::{LeanDecl, VcGen};

impl<'a> VcGen<'a> {
    // ========================================================================
    // Pass 0: Unified `struct` & `enum` ADT Pre-Pass (Acyclic Topological Order)
    // ========================================================================

    pub(super) fn emit_all_adts(&mut self) {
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
                self.emitted_struct_order.push(sid);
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

    pub(super) fn resolve_variant_expr(&self, expr: &Expr) -> Option<(EnumId, u32)> {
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

    pub(super) fn resolve_variant_call(
        &self,
        call_expr: &Expr,
        callee: &Expr,
    ) -> Option<(EnumId, u32)> {
        self.resolve_variant_expr(callee)
            .or_else(|| self.resolve_variant_expr(call_expr))
    }

    pub(super) fn lean_variant_ctor(&self, eid: EnumId, v_idx: u32) -> Option<String> {
        if !self.emitted_enums.contains(&eid) {
            return None;
        }
        let edef = self.sema.symbols.enums.get(eid.0 as usize)?;
        let vdef = edef.variants.get(v_idx as usize)?;
        let lean_enum = self.enum_lean_names.get(eid.0 as usize)?;
        let var_name = lean_variant_name(self.interner.resolve(vdef.name));
        Some(format!("{lean_enum}.{var_name}"))
    }

    pub(super) fn lean_variant_ctor_app(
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

    pub(super) fn lean_struct_ctor_app(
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
}

fn collect_adt_deps_in_ty(ty: &Ty, num_structs: usize, out: &mut Vec<usize>) {
    match ty {
        Ty::Struct(sid, args, _) | Ty::StructView(sid, args, _) => {
            let idx = sid.0 as usize;
            if !out.contains(&idx) {
                out.push(idx);
            }
            for a in args {
                collect_adt_deps_in_ty(a, num_structs, out);
            }
        }
        Ty::Enum(eid, args, _) | Ty::EnumView(eid, args, _) => {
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

pub(super) fn tuple_pat_lean(elems: &[String]) -> String {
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

pub(super) fn lean_field_name(name: &str) -> String {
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

pub(super) fn lean_variant_name(name: &str) -> String {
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

pub(super) fn tuple_proj_lean(term: &str, idx: usize, arity: usize) -> String {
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

pub(super) fn tuple_ctor_lean(elems: &[String]) -> String {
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

pub(super) fn sanitize_lean_ident(name: &str) -> String {
    format!("v_{name}")
}

pub(super) struct PrecomputedLeanNames {
    pub(super) structs: Vec<String>,
    pub(super) enums: Vec<String>,
    pub(super) traits: Vec<String>,
    pub(super) trait_impls: Vec<String>,
    pub(super) spec_fns: Vec<String>,
    pub(super) axioms: Vec<String>,
    pub(super) struct_invs: Vec<String>,
}

pub(super) fn precompute_lean_names(
    sema: &SemaResult,
    interner: &Interner,
) -> PrecomputedLeanNames {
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
    let make_candidate = |prefix: &str, module: ModuleId, raw: &str| -> String {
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
    let mut trait_names = vec![String::new(); sema.symbols.traits.len()];
    let mut trait_impl_names = vec![String::new(); sema.symbols.trait_impls.len()];
    let mut spec_fn_names = vec![String::new(); sema.symbols.fns.len()];
    let mut axiom_names = vec![String::new(); sema.symbols.axioms.len()];
    let mut struct_inv_names = vec![String::new(); sema.symbols.structs.len()];

    // Reserve ModuleId::ROOT declarations first so root items keep exact unprefixed Lean names.
    for root_pass in [true, false] {
        for (i, s) in sema.symbols.structs.iter().enumerate() {
            if (s.module == ModuleId::ROOT) == root_pass {
                let sname = interner.resolve(s.name);
                struct_names[i] = alloc(make_candidate("struct", s.module, sname));
                struct_inv_names[i] = alloc(make_candidate("spec_inv", s.module, sname));
            }
        }
        for (i, e) in sema.symbols.enums.iter().enumerate() {
            if (e.module == ModuleId::ROOT) == root_pass {
                enum_names[i] = alloc(make_candidate("enum", e.module, interner.resolve(e.name)));
            }
        }
        for (i, t) in sema.symbols.traits.iter().enumerate() {
            if (t.module == ModuleId::ROOT) == root_pass {
                trait_names[i] = alloc(make_candidate("trait", t.module, interner.resolve(t.name)));
            }
        }
        for (i, f) in sema.symbols.fns.iter().enumerate() {
            if f.kind == FnKind::Spec && (f.module == ModuleId::ROOT) == root_pass {
                let candidate =
                    if let Some(&(impl_id, _)) = sema.symbols.impl_method_info.get(&f.id) {
                        format!("spec_impl{}_{}", impl_id.0, interner.resolve(f.name))
                    } else {
                        match f.impl_owner {
                            Some(AdtOwner::Struct(sid)) => {
                                let s = &sema.symbols.structs[sid.0 as usize];
                                let stem = format!(
                                    "{}_{}",
                                    interner.resolve(s.name),
                                    interner.resolve(f.name)
                                );
                                make_candidate("spec", f.module, &stem)
                            }
                            Some(AdtOwner::Enum(eid)) => {
                                let e = &sema.symbols.enums[eid.0 as usize];
                                let stem = format!(
                                    "{}_{}",
                                    interner.resolve(e.name),
                                    interner.resolve(f.name)
                                );
                                make_candidate("spec", f.module, &stem)
                            }
                            None => make_candidate("spec", f.module, interner.resolve(f.name)),
                        }
                    };
                spec_fn_names[i] = alloc(candidate);
            }
        }
        for (i, a) in sema.symbols.axioms.iter().enumerate() {
            if (a.module == ModuleId::ROOT) == root_pass {
                axiom_names[i] = alloc(make_candidate("ax", a.module, interner.resolve(a.name)));
            }
        }
    }

    for (i, imp) in sema.symbols.trait_impls.iter().enumerate() {
        let trait_raw = sema
            .symbols
            .traits
            .get(imp.trait_id.0 as usize)
            .map(|t| interner.resolve(t.name))
            .unwrap_or("Trait");
        let target_slug = ty_lean_slug(&imp.target_ty, sema, interner);
        trait_impl_names[i] = alloc(format!("inst_{}_{}_{}", imp.id.0, trait_raw, target_slug));
    }

    PrecomputedLeanNames {
        structs: struct_names,
        enums: enum_names,
        traits: trait_names,
        trait_impls: trait_impl_names,
        spec_fns: spec_fn_names,
        axioms: axiom_names,
        struct_invs: struct_inv_names,
    }
}

fn ty_lean_slug(ty: &Ty, sema: &SemaResult, interner: &Interner) -> String {
    match ty {
        Ty::Unit => "unit".into(),
        Ty::Bool => "bool".into(),
        Ty::Int(s, w) => match (s, w) {
            (sema::Signedness::Unsigned, sema::IntWidth::B8) => "u8".into(),
            (sema::Signedness::Unsigned, sema::IntWidth::B16) => "u16".into(),
            (sema::Signedness::Unsigned, sema::IntWidth::B32) => "u32".into(),
            (sema::Signedness::Unsigned, sema::IntWidth::B64) => "u64".into(),
            (sema::Signedness::Unsigned, sema::IntWidth::Ptr) => "usize".into(),
            (sema::Signedness::Signed, sema::IntWidth::B8) => "i8".into(),
            (sema::Signedness::Signed, sema::IntWidth::B16) => "i16".into(),
            (sema::Signedness::Signed, sema::IntWidth::B32) => "i32".into(),
            (sema::Signedness::Signed, sema::IntWidth::B64) => "i64".into(),
            (sema::Signedness::Signed, sema::IntWidth::Ptr) => "isize".into(),
        },
        Ty::MathInt => "int".into(),
        Ty::MathNat => "nat".into(),
        Ty::Struct(sid, _, _) | Ty::StructView(sid, _, _) => sema
            .symbols
            .structs
            .get(sid.0 as usize)
            .map(|s| interner.resolve(s.name).to_string())
            .unwrap_or_else(|| format!("S{}", sid.0)),
        Ty::Enum(eid, _, _) | Ty::EnumView(eid, _, _) => sema
            .symbols
            .enums
            .get(eid.0 as usize)
            .map(|e| interner.resolve(e.name).to_string())
            .unwrap_or_else(|| format!("E{}", eid.0)),
        Ty::Tuple(elems) => format!("Tuple{}", elems.len()),
        Ty::Array(elem, _) => format!("Arr_{}", ty_lean_slug(elem, sema, interner)),
        Ty::Slice(elem) => format!("Slice_{}", ty_lean_slug(elem, sema, interner)),
        Ty::Seq(elem) => format!("Seq_{}", ty_lean_slug(elem, sema, interner)),
        Ty::Ref { inner, .. } => ty_lean_slug(inner, sema, interner),
        _ => "Ty".into(),
    }
}
