//! Unified symbol table and top-level item resolution (Pass 1).
//!
//! Single source of truth for all resolved definitions (`Struct`, `Fn`, `Theorem`,
//! `Axiom`, `Const`, `TypeAlias`) and dense side-tables keyed by `ExprId`.

use std::collections::{BTreeMap, HashMap, HashSet};

use diagnostics::{Diagnostic, DiagnosticBag, SourceProvider, Span};
use lexer::{Interner, Symbol};
use parser::{
    AxiomDecl, ConstDecl, EnumDecl, Expr, ExprId, FnDecl, FnKind, GenericArg, GenericParam, Item,
    Program, StructDecl, TheoremDecl, TypeAliasDecl, TypeExpr, UseTree, Visibility,
};

use crate::ty::{
    AxiomId, ConstId, EnumId, FnId, Layout, LocalId, Mode, ModuleId, PtrWidth, StructId, TheoremId,
    Ty, TypeAliasId, align_up, repr_c_layout,
};

/// Any resolved definition referenced by an identifier or path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefId {
    Fn(FnId),
    Struct(StructId),
    Enum(EnumId),
    Variant(EnumId, u32),
    Theorem(TheoremId),
    Axiom(AxiomId),
    Const(ConstId),
    TypeAlias(TypeAliasId),
    Module(ModuleId),
    Local(LocalId),
}

/// Single entry in a module's lexical namespace (either a declared item or a `use` binding).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopeEntry {
    pub def: DefId,
    pub vis: Visibility,
    pub vis_mod: ModuleId,
    pub span: Span,
}

/// Resolved module definition and its lexical item namespace.
#[derive(Clone, Debug)]
pub struct ModuleDef {
    pub id: ModuleId,
    pub name: Option<Symbol>,
    pub parent: Option<ModuleId>,
    pub path: Vec<Symbol>,
    pub entries: BTreeMap<Symbol, ScopeEntry>,
    pub span: Span,
}

/// Outcome of resolving a single- or multi-segment item/variant path in a module.
#[derive(Clone, Debug)]
pub enum ResolvedPath {
    Item {
        def: DefId,
        def_span: Span,
    },
    Variant {
        enum_id: EnumId,
        variant_idx: u32,
        preset_args: Option<Vec<Ty>>,
    },
}

/// Generic type parameter declaration (`T` or `T: Copy`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeParamDef {
    pub name: Symbol,
    pub is_copy: bool,
    pub span: Span,
}

/// Resolved `type` alias declaration (`type Alias<T> = ...`).
#[derive(Clone, Debug)]
pub struct TypeAliasDef {
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub type_params: Vec<TypeParamDef>,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ParamSig {
    pub name: Symbol,
    pub ty: Ty,
    pub is_ghost: bool,
    pub is_mut: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FnSig {
    pub id: FnId,
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub kind: FnKind,
    pub is_unsafe: bool,
    pub type_params: Vec<TypeParamDef>,
    pub params: Vec<ParamSig>,
    pub ret: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct StructFieldDef {
    pub name: Symbol,
    pub vis: Visibility,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct StructDef {
    pub id: StructId,
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub is_copy: bool,
    pub type_params: Vec<TypeParamDef>,
    pub fields: Vec<StructFieldDef>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct VariantDef {
    pub name: Symbol,
    pub fields: Vec<Ty>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct EnumDef {
    pub id: EnumId,
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub is_copy: bool,
    pub type_params: Vec<TypeParamDef>,
    pub variants: Vec<VariantDef>,
    pub span: Span,
}

impl EnumDef {
    /// Returns `true` if every variant in this enum has zero payload fields.
    pub fn is_unit_only(&self) -> bool {
        self.variants.iter().all(|v| v.fields.is_empty())
    }
}

/// Deterministic `repr(C)` tagged-union layout for an `enum`, matching `Types.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumLayout {
    pub size: u64,
    pub align: u64,
    pub tag_size: u64,
    pub payload_offset: u64,
    pub payload_size: u64,
    pub payload_align: u64,
    pub variant_layouts: Vec<Layout>,
}

#[derive(Clone, Debug)]
pub struct TheoremSig {
    pub id: TheoremId,
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub type_params: Vec<TypeParamDef>,
    pub params: Vec<ParamSig>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct AxiomSig {
    pub id: AxiomId,
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub type_params: Vec<TypeParamDef>,
    pub params: Vec<ParamSig>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ConstSig {
    pub id: ConstId,
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct LocalInfo {
    pub id: LocalId,
    pub name: Option<Symbol>,
    pub ty: Ty,
    pub is_mut: bool,
    pub is_ghost: bool,
    pub span: Span,
}

/// Authoritative symbol table for a program across all modules.
#[derive(Clone, Debug, Default)]
pub struct SymbolTable {
    pub modules: Vec<ModuleDef>,
    pub top_level: BTreeMap<Symbol, (DefId, Span)>,
    pub structs: Vec<StructDef>,
    pub enums: Vec<EnumDef>,
    pub fns: Vec<FnSig>,
    pub theorems: Vec<TheoremSig>,
    pub axioms: Vec<AxiomSig>,
    pub consts: Vec<ConstSig>,
    pub type_aliases: Vec<TypeAliasDef>,
}

impl SymbolTable {
    /// Returns `true` if `child == ancestor` or `ancestor` is an enclosing parent module of `child`.
    pub fn is_same_or_descendant(&self, child: ModuleId, ancestor: ModuleId) -> bool {
        let mut cur = Some(child);
        while let Some(m) = cur {
            if m == ancestor {
                return true;
            }
            cur = self.modules.get(m.0 as usize).and_then(|md| md.parent);
        }
        false
    }

    /// Returns `true` if an item with visibility `vis` bound in `def_mod` is accessible from `from_mod`.
    pub fn is_visible(&self, vis: Visibility, def_mod: ModuleId, from_mod: ModuleId) -> bool {
        match vis {
            Visibility::Public => true,
            Visibility::Private => self.is_same_or_descendant(from_mod, def_mod),
        }
    }

    fn module_prefix(&self, module: ModuleId, sep: &str, interner: &Interner) -> String {
        let Some(m) = self.modules.get(module.0 as usize) else {
            return String::new();
        };
        if m.path.is_empty() {
            return String::new();
        }
        let mut out = String::new();
        for &seg in &m.path {
            out.push_str(interner.resolve(seg));
            out.push_str(sep);
        }
        out
    }

    pub fn struct_display_name(&self, id: StructId, interner: &Interner) -> String {
        let Some(s) = self.structs.get(id.0 as usize) else {
            return format!("Struct#{}", id.0);
        };
        format!(
            "{}{}",
            self.module_prefix(s.module, "::", interner),
            interner.resolve(s.name)
        )
    }

    pub fn enum_display_name(&self, id: EnumId, interner: &Interner) -> String {
        let Some(e) = self.enums.get(id.0 as usize) else {
            return format!("Enum#{}", id.0);
        };
        format!(
            "{}{}",
            self.module_prefix(e.module, "::", interner),
            interner.resolve(e.name)
        )
    }

    pub fn struct_mir_stem(&self, id: StructId, interner: &Interner) -> String {
        let Some(s) = self.structs.get(id.0 as usize) else {
            return format!("Struct_{}", id.0);
        };
        format!(
            "{}{}",
            self.module_prefix(s.module, "__", interner),
            interner.resolve(s.name)
        )
    }

    pub fn enum_mir_stem(&self, id: EnumId, interner: &Interner) -> String {
        let Some(e) = self.enums.get(id.0 as usize) else {
            return format!("Enum_{}", id.0);
        };
        format!(
            "{}{}",
            self.module_prefix(e.module, "__", interner),
            interner.resolve(e.name)
        )
    }

    pub fn fn_mir_stem(&self, id: FnId, interner: &Interner) -> String {
        let Some(f) = self.fns.get(id.0 as usize) else {
            return format!("fn_{}", id.0);
        };
        format!(
            "{}{}",
            self.module_prefix(f.module, "__", interner),
            interner.resolve(f.name)
        )
    }

    /// Silent path resolution from `from_mod` (emits no diagnostics).
    ///
    /// - 1-segment `[sym]` checks ONLY `modules[from_mod].entries`.
    /// - Multi-segment `[s_0, ..., s_{k-1}]` resolves `s_0` in `from_mod` or a visible
    ///   ancestor `DefId::Module(_)`, walks `DefId::Module` checking visibility, and
    ///   resolves either an item (at `k - 1`) or an enum variant (at `k - 2`).
    pub fn peek_path_in_mod(
        &self,
        segments: &[Symbol],
        from_mod: ModuleId,
    ) -> Option<ResolvedPath> {
        let first = *segments.first()?;
        let cur_mod_def = self.modules.get(from_mod.0 as usize)?;

        if segments.len() == 1 {
            let entry = cur_mod_def.entries.get(&first)?;
            return Some(ResolvedPath::Item {
                def: entry.def,
                def_span: entry.span,
            });
        }

        let mut cur_entry = if let Some(entry) = cur_mod_def.entries.get(&first) {
            *entry
        } else {
            let mut found = None;
            let mut anc = cur_mod_def.parent;
            while let Some(anc_id) = anc {
                let anc_def = self.modules.get(anc_id.0 as usize)?;
                if let Some(entry) = anc_def.entries.get(&first)
                    && matches!(entry.def, DefId::Module(_))
                    && self.is_visible(entry.vis, entry.vis_mod, from_mod)
                {
                    found = Some(*entry);
                    break;
                }
                anc = anc_def.parent;
            }
            found?
        };

        let last_idx = segments.len() - 1;
        for i in 0..last_idx {
            let next_sym = segments[i + 1];
            match cur_entry.def {
                DefId::Module(mid) => {
                    let next_entry = self.modules.get(mid.0 as usize)?.entries.get(&next_sym)?;
                    if !self.is_visible(next_entry.vis, next_entry.vis_mod, from_mod) {
                        return None;
                    }
                    cur_entry = *next_entry;
                }
                DefId::Enum(eid) if i + 1 == last_idx => {
                    let edef = self.enums.get(eid.0 as usize)?;
                    let v_idx = edef.variants.iter().position(|v| v.name == next_sym)?;
                    return Some(ResolvedPath::Variant {
                        enum_id: eid,
                        variant_idx: v_idx as u32,
                        preset_args: None,
                    });
                }
                DefId::TypeAlias(aid) if i + 1 == last_idx => {
                    let alias = self.type_aliases.get(aid.0 as usize)?;
                    if let Ty::Enum(eid, args) = &alias.ty {
                        let edef = self.enums.get(eid.0 as usize)?;
                        let v_idx = edef.variants.iter().position(|v| v.name == next_sym)?;
                        let preset_args = if alias.type_params.is_empty() && !args.is_empty() {
                            Some(args.clone())
                        } else {
                            None
                        };
                        return Some(ResolvedPath::Variant {
                            enum_id: *eid,
                            variant_idx: v_idx as u32,
                            preset_args,
                        });
                    }
                    return None;
                }
                _ => return None,
            }
        }

        Some(ResolvedPath::Item {
            def: cur_entry.def,
            def_span: cur_entry.span,
        })
    }

    /// Resolve a single- or multi-segment path from `from_mod`, emitting `E0206`
    /// on unresolved/invalid paths and `E0210` on private modules or items.
    pub fn resolve_path_in_mod(
        &self,
        segments: &[Symbol],
        from_mod: ModuleId,
        span: Span,
        interner: &Interner,
        diags: &mut DiagnosticBag,
    ) -> Option<ResolvedPath> {
        let first = *segments.first()?;
        let cur_mod_def = self.modules.get(from_mod.0 as usize)?;

        if segments.len() == 1 {
            if let Some(entry) = cur_mod_def.entries.get(&first) {
                return Some(ResolvedPath::Item {
                    def: entry.def,
                    def_span: entry.span,
                });
            }
            diags.push(
                Diagnostic::error(format!("unresolved `{}`", interner.resolve(first)), span)
                    .with_code("E0206"),
            );
            return None;
        }

        let full_path = || {
            segments
                .iter()
                .map(|s| interner.resolve(*s))
                .collect::<Vec<_>>()
                .join("::")
        };

        let mut cur_entry = if let Some(entry) = cur_mod_def.entries.get(&first) {
            *entry
        } else {
            let mut found = None;
            let mut anc = cur_mod_def.parent;
            while let Some(anc_id) = anc {
                let anc_def = self.modules.get(anc_id.0 as usize)?;
                if let Some(entry) = anc_def.entries.get(&first)
                    && matches!(entry.def, DefId::Module(_))
                    && self.is_visible(entry.vis, entry.vis_mod, from_mod)
                {
                    found = Some(*entry);
                    break;
                }
                anc = anc_def.parent;
            }
            match found {
                Some(e) => e,
                None => {
                    diags.push(
                        Diagnostic::error(format!("unresolved path `{}`", full_path()), span)
                            .with_code("E0206"),
                    );
                    return None;
                }
            }
        };

        let last_idx = segments.len() - 1;
        for i in 0..last_idx {
            let seg = segments[i];
            let next_sym = segments[i + 1];
            match cur_entry.def {
                DefId::Module(mid) => {
                    let mod_def = &self.modules[mid.0 as usize];
                    let Some(next_entry) = mod_def.entries.get(&next_sym) else {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "unresolved path `{}`: `{}` not found in module `{}`",
                                    full_path(),
                                    interner.resolve(next_sym),
                                    interner.resolve(seg)
                                ),
                                span,
                            )
                            .with_code("E0206"),
                        );
                        return None;
                    };
                    if !self.is_visible(next_entry.vis, next_entry.vis_mod, from_mod) {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "cannot access private item `{}` in module `{}`",
                                    interner.resolve(next_sym),
                                    interner.resolve(seg)
                                ),
                                span,
                            )
                            .with_code("E0210")
                            .with_label(next_entry.span, "defined as private here"),
                        );
                        return None;
                    }
                    cur_entry = *next_entry;
                }
                DefId::Enum(eid) if i + 1 == last_idx => {
                    let edef = &self.enums[eid.0 as usize];
                    if let Some(v_idx) = edef.variants.iter().position(|v| v.name == next_sym) {
                        return Some(ResolvedPath::Variant {
                            enum_id: eid,
                            variant_idx: v_idx as u32,
                            preset_args: None,
                        });
                    }
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "enum `{}` has no variant `{}`",
                                interner.resolve(seg),
                                interner.resolve(next_sym)
                            ),
                            span,
                        )
                        .with_code("E0206"),
                    );
                    return None;
                }
                DefId::TypeAlias(aid) if i + 1 == last_idx => {
                    let alias = &self.type_aliases[aid.0 as usize];
                    if let Ty::Enum(eid, args) = &alias.ty {
                        let edef = &self.enums[eid.0 as usize];
                        if let Some(v_idx) = edef.variants.iter().position(|v| v.name == next_sym) {
                            let preset_args = if alias.type_params.is_empty() && !args.is_empty() {
                                Some(args.clone())
                            } else {
                                None
                            };
                            return Some(ResolvedPath::Variant {
                                enum_id: *eid,
                                variant_idx: v_idx as u32,
                                preset_args,
                            });
                        }
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "enum `{}` has no variant `{}`",
                                    interner.resolve(seg),
                                    interner.resolve(next_sym)
                                ),
                                span,
                            )
                            .with_code("E0206"),
                        );
                        return None;
                    }
                    diags.push(
                        Diagnostic::error(
                            format!("`{}` is not a module or enum", interner.resolve(seg)),
                            span,
                        )
                        .with_code("E0206"),
                    );
                    return None;
                }
                _ => {
                    diags.push(
                        Diagnostic::error(
                            format!("`{}` is not a module or enum", interner.resolve(seg)),
                            span,
                        )
                        .with_code("E0206"),
                    );
                    return None;
                }
            }
        }

        Some(ResolvedPath::Item {
            def: cur_entry.def,
            def_span: cur_entry.span,
        })
    }
    pub fn struct_is_copy(&self, id: StructId) -> bool {
        self.structs
            .get(id.0 as usize)
            .map(|s| s.is_copy)
            .unwrap_or(false)
    }

    pub fn struct_name(&self, id: StructId, interner: &Interner) -> String {
        self.structs
            .get(id.0 as usize)
            .map(|s| interner.resolve(s.name).to_string())
            .unwrap_or_else(|| format!("Struct#{}", id.0))
    }

    pub fn enum_is_copy(&self, id: EnumId) -> bool {
        self.enums
            .get(id.0 as usize)
            .map(|e| e.is_copy)
            .unwrap_or(false)
    }

    pub fn enum_name(&self, id: EnumId, interner: &Interner) -> String {
        self.enums
            .get(id.0 as usize)
            .map(|e| interner.resolve(e.name).to_string())
            .unwrap_or_else(|| format!("Enum#{}", id.0))
    }

    /// Use-site decidable `Copy` check: evaluates `Ty::Param` via `active_type_params`
    /// (`is_copy`, affine `Move` by default) and recurses on substituted `Struct`/`Enum` fields.
    pub fn is_ty_copy(&self, ty: &Ty, active_type_params: &[TypeParamDef]) -> bool {
        let mut visiting = HashSet::new();
        self.is_ty_copy_inner(ty, Some(active_type_params), &mut visiting, 0)
    }

    /// Declaration-site `#[copy]` check: assumes `Ty::Param` is `Copy` while validating
    /// that all other fields/variants are `Copy`.
    pub fn is_ty_copy_decl(&self, ty: &Ty) -> bool {
        let mut visiting = HashSet::new();
        self.is_ty_copy_inner(ty, None, &mut visiting, 0)
    }

    fn is_ty_copy_inner(
        &self,
        ty: &Ty,
        active_type_params: Option<&[TypeParamDef]>,
        visiting: &mut HashSet<(AdtNode, Vec<Ty>)>,
        depth: usize,
    ) -> bool {
        if depth > 64 {
            return true;
        }
        match ty {
            Ty::Unit
            | Ty::Never
            | Ty::Bool
            | Ty::Char
            | Ty::Int(_, _)
            | Ty::IntVar
            | Ty::MathInt
            | Ty::MathNat
            | Ty::Prop
            | Ty::Seq(_)
            | Ty::StructView(_, _)
            | Ty::EnumView(_, _)
            | Ty::RawPtr { .. }
            | Ty::Error => true,
            Ty::Param { index, .. } => match active_type_params {
                Some(params) => params
                    .get(*index as usize)
                    .map(|tp| tp.is_copy)
                    .unwrap_or(false),
                None => true,
            },
            Ty::Ref { is_mut, .. } => !*is_mut,
            Ty::Array(elem, _) => {
                self.is_ty_copy_inner(elem, active_type_params, visiting, depth + 1)
            }
            Ty::Tuple(elems) => elems
                .iter()
                .all(|e| self.is_ty_copy_inner(e, active_type_params, visiting, depth + 1)),
            Ty::Struct(id, args) => {
                let Some(sdef) = self.structs.get(id.0 as usize) else {
                    return false;
                };
                if !sdef.is_copy {
                    return false;
                }
                if args.len() != sdef.type_params.len() {
                    return true;
                }
                let key = (AdtNode::Struct(*id), args.clone());
                if !visiting.insert(key.clone()) {
                    return true;
                }
                let ok = sdef.fields.iter().all(|f| {
                    let fty = f.ty.subst(args);
                    self.is_ty_copy_inner(&fty, active_type_params, visiting, depth + 1)
                });
                visiting.remove(&key);
                ok
            }
            Ty::Enum(id, args) => {
                let Some(edef) = self.enums.get(id.0 as usize) else {
                    return false;
                };
                if !edef.is_copy {
                    return false;
                }
                if args.len() != edef.type_params.len() {
                    return true;
                }
                let key = (AdtNode::Enum(*id), args.clone());
                if !visiting.insert(key.clone()) {
                    return true;
                }
                let ok = edef.variants.iter().all(|v| {
                    v.fields.iter().all(|f| {
                        let fty = f.subst(args);
                        self.is_ty_copy_inner(&fty, active_type_params, visiting, depth + 1)
                    })
                });
                visiting.remove(&key);
                ok
            }
            Ty::Slice(_) | Ty::Str => false,
        }
    }

    /// Resolve a struct name or type alias pointing to a struct to its `StructId`.
    pub fn lookup_struct(&self, sym: Symbol) -> Option<StructId> {
        self.lookup_struct_with_args(sym).map(|(sid, _)| sid)
    }

    /// Resolve a struct name or concrete type alias pointing to a struct, returning
    /// any preset type arguments supplied by a non-generic type alias.
    pub fn lookup_struct_with_args(&self, sym: Symbol) -> Option<(StructId, Option<Vec<Ty>>)> {
        match self.top_level.get(&sym).map(|&(d, _)| d)? {
            DefId::Struct(sid) => Some((sid, None)),
            DefId::TypeAlias(aid) => {
                let alias = self.type_aliases.get(aid.0 as usize)?;
                match &alias.ty {
                    Ty::Struct(sid, args) => {
                        if alias.type_params.is_empty() && !args.is_empty() {
                            Some((*sid, Some(args.clone())))
                        } else {
                            Some((*sid, None))
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Resolve a 2-segment `EnumName::VariantName` path to `(EnumId, variant_idx)`.
    pub fn lookup_variant(&self, enum_sym: Symbol, variant_sym: Symbol) -> Option<(EnumId, u32)> {
        self.lookup_variant_with_args(enum_sym, variant_sym)
            .map(|(eid, v_idx, _)| (eid, v_idx))
    }

    /// Resolve `EnumName::VariantName`, returning any preset type arguments from a
    /// concrete non-generic type alias.
    pub fn lookup_variant_with_args(
        &self,
        enum_sym: Symbol,
        variant_sym: Symbol,
    ) -> Option<(EnumId, u32, Option<Vec<Ty>>)> {
        let (eid, preset_args) = match self.top_level.get(&enum_sym).map(|&(d, _)| d)? {
            DefId::Enum(id) => (id, None),
            DefId::TypeAlias(aid) => {
                let alias = self.type_aliases.get(aid.0 as usize)?;
                match &alias.ty {
                    Ty::Enum(id, args) => {
                        if alias.type_params.is_empty() && !args.is_empty() {
                            (*id, Some(args.clone()))
                        } else {
                            (*id, None)
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        let edef = self.enums.get(eid.0 as usize)?;
        let v_idx = edef.variants.iter().position(|v| v.name == variant_sym)?;
        Some((eid, v_idx as u32, preset_args))
    }

    /// Compute deterministic `repr(C)` size and alignment for an executable type.
    pub fn size_align(&self, ty: &Ty, w: PtrWidth) -> Option<(u64, u64)> {
        if ty.has_param() {
            return None;
        }
        let mut visiting_structs = HashSet::new();
        let mut visiting_enums = HashSet::new();
        self.size_align_rec(ty, w, &mut visiting_structs, &mut visiting_enums)
    }

    fn size_align_rec(
        &self,
        ty: &Ty,
        w: PtrWidth,
        visiting_structs: &mut HashSet<(StructId, Vec<Ty>)>,
        visiting_enums: &mut HashSet<(EnumId, Vec<Ty>)>,
    ) -> Option<(u64, u64)> {
        if ty.has_param() {
            return None;
        }
        match ty {
            Ty::Unit | Ty::Never => Some((0, 1)),
            Ty::Bool => Some((1, 1)),
            Ty::Char => Some((4, 4)),
            Ty::Int(_, iw) => {
                let b = iw.bytes(w);
                Some((b, b))
            }
            Ty::Ref { inner, .. } => {
                if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                    Some((2 * w.bytes(), w.bytes()))
                } else {
                    Some((w.bytes(), w.bytes()))
                }
            }
            Ty::RawPtr { .. } => Some((w.bytes(), w.bytes())),
            Ty::Array(elem, len) => {
                let (es, ea) = self.size_align_rec(elem, w, visiting_structs, visiting_enums)?;
                Some((es.checked_mul(*len)?, ea))
            }
            Ty::Tuple(elems) => {
                let fields: Option<Vec<(u64, u64)>> = elems
                    .iter()
                    .map(|e| self.size_align_rec(e, w, visiting_structs, visiting_enums))
                    .collect();
                let layout = repr_c_layout(&fields?);
                Some((layout.size, layout.align))
            }
            Ty::Struct(id, args) => {
                let layout =
                    self.struct_layout_rec(*id, args, w, visiting_structs, visiting_enums)?;
                Some((layout.size, layout.align))
            }
            Ty::Enum(id, args) => {
                let layout =
                    self.enum_layout_rec(*id, args, w, visiting_structs, visiting_enums)?;
                Some((layout.size, layout.align))
            }
            _ => None,
        }
    }

    /// Compute full `repr(C)` layout (offsets, size, alignment) for a struct instantiation.
    pub fn struct_layout(&self, id: StructId, type_args: &[Ty], w: PtrWidth) -> Option<Layout> {
        if type_args.iter().any(Ty::has_param) {
            return None;
        }
        let mut visiting_structs = HashSet::new();
        let mut visiting_enums = HashSet::new();
        self.struct_layout_rec(id, type_args, w, &mut visiting_structs, &mut visiting_enums)
    }

    fn struct_layout_rec(
        &self,
        id: StructId,
        type_args: &[Ty],
        w: PtrWidth,
        visiting_structs: &mut HashSet<(StructId, Vec<Ty>)>,
        visiting_enums: &mut HashSet<(EnumId, Vec<Ty>)>,
    ) -> Option<Layout> {
        let def = self.structs.get(id.0 as usize)?;
        if type_args.len() != def.type_params.len() || type_args.iter().any(Ty::has_param) {
            return None;
        }
        let key = (id, type_args.to_vec());
        if !visiting_structs.insert(key.clone()) {
            return None;
        }
        let fields: Option<Vec<(u64, u64)>> = def
            .fields
            .iter()
            .map(|f| {
                let fty = f.ty.subst(type_args);
                self.size_align_rec(&fty, w, visiting_structs, visiting_enums)
            })
            .collect();
        visiting_structs.remove(&key);
        let layout = repr_c_layout(&fields?);
        debug_assert_eq!(layout.size, align_up(layout.size, layout.align));
        Some(layout)
    }

    /// Compute deterministic `repr(C)` tagged-union layout for an enum instantiation matching `Types.lean`.
    ///
    /// Layout: `u32` tag at offset 0, `payload_align = max(1, max variant align)`,
    /// `align = max(4, payload_align)`, `payload_offset = align_up(4, payload_align)`,
    /// `size = align_up(payload_offset + payload_size, align)`.
    pub fn enum_layout(&self, id: EnumId, type_args: &[Ty], w: PtrWidth) -> Option<EnumLayout> {
        if type_args.iter().any(Ty::has_param) {
            return None;
        }
        let mut visiting_structs = HashSet::new();
        let mut visiting_enums = HashSet::new();
        self.enum_layout_rec(id, type_args, w, &mut visiting_structs, &mut visiting_enums)
    }

    fn enum_layout_rec(
        &self,
        id: EnumId,
        type_args: &[Ty],
        w: PtrWidth,
        visiting_structs: &mut HashSet<(StructId, Vec<Ty>)>,
        visiting_enums: &mut HashSet<(EnumId, Vec<Ty>)>,
    ) -> Option<EnumLayout> {
        let def = self.enums.get(id.0 as usize)?;
        if type_args.len() != def.type_params.len() || type_args.iter().any(Ty::has_param) {
            return None;
        }
        let key = (id, type_args.to_vec());
        if !visiting_enums.insert(key.clone()) {
            return None;
        }
        let mut variant_layouts = Vec::with_capacity(def.variants.len());
        let mut payload_size = 0u64;
        let mut payload_align = 1u64;

        for v in &def.variants {
            let fields: Option<Vec<(u64, u64)>> = v
                .fields
                .iter()
                .map(|t| {
                    let fty = t.subst(type_args);
                    self.size_align_rec(&fty, w, visiting_structs, visiting_enums)
                })
                .collect();
            let Some(field_sizes) = fields else {
                visiting_enums.remove(&key);
                return None;
            };
            let v_layout = repr_c_layout(&field_sizes);
            payload_size = payload_size.max(v_layout.size);
            payload_align = payload_align.max(v_layout.align);
            variant_layouts.push(v_layout);
        }
        visiting_enums.remove(&key);

        let tag_size = 4u64;
        let align = tag_size.max(payload_align);
        let payload_offset = align_up(tag_size, payload_align);
        let size = align_up(payload_offset + payload_size, align);
        debug_assert_eq!(size, align_up(size, align));

        Some(EnumLayout {
            size,
            align,
            tag_size,
            payload_offset,
            payload_size,
            payload_align,
            variant_layouts,
        })
    }
}

/// Complete output of semantic analysis (Pass 1 + Pass 2).
///
/// The AST remains immutable; all resolved types, definitions, and modes live
/// in dense external side-tables keyed by [`ExprId`] (and [`Span`] for patterns
/// and quantifier binders).
#[derive(Clone, Debug, Default)]
pub struct SemaResult {
    pub symbols: SymbolTable,
    pub expr_types: HashMap<ExprId, Ty>,
    pub expr_defs: HashMap<ExprId, DefId>,
    pub expr_modes: HashMap<ExprId, Mode>,
    pub expr_type_args: HashMap<ExprId, Vec<Ty>>,
    pub pat_variants: HashMap<Span, (EnumId, u32)>,
    pub quant_binder_types: HashMap<Span, Ty>,
    pub locals: Vec<LocalInfo>,
}

struct PendingImport {
    in_mod: ModuleId,
    vis: Visibility,
    path: Vec<Symbol>,
    bind_name: Symbol,
    span: Span,
}

#[derive(Default)]
struct CollectedAsts<'a> {
    aliases: Vec<(TypeAliasId, ModuleId, &'a TypeAliasDecl)>,
    structs: Vec<(StructId, ModuleId, &'a StructDecl)>,
    enums: Vec<(EnumId, ModuleId, &'a EnumDecl)>,
    fns: Vec<(FnId, ModuleId, &'a FnDecl)>,
    theorems: Vec<(TheoremId, ModuleId, &'a TheoremDecl)>,
    axioms: Vec<(AxiomId, ModuleId, &'a AxiomDecl)>,
    consts: Vec<(ConstId, ModuleId, &'a ConstDecl)>,
    pending_imports: Vec<PendingImport>,
}

fn flatten_use_tree(
    tree: &UseTree,
    prefix: &mut Vec<Symbol>,
    in_mod: ModuleId,
    vis: Visibility,
    out: &mut Vec<PendingImport>,
) {
    match tree {
        UseTree::Name { name, alias, span } => {
            let mut path = prefix.clone();
            path.push(*name);
            let bind_name = alias.unwrap_or(*name);
            out.push(PendingImport {
                in_mod,
                vis,
                path,
                bind_name,
                span: *span,
            });
        }
        UseTree::Path {
            prefix: seg,
            tree: sub,
            ..
        } => {
            prefix.push(*seg);
            flatten_use_tree(sub, prefix, in_mod, vis, out);
            prefix.pop();
        }
        UseTree::Group { items, .. } => {
            for item in items {
                flatten_use_tree(item, prefix, in_mod, vis, out);
            }
        }
    }
}

fn collect_mod_items<'a>(
    items: &'a [Item],
    cur_mod: ModuleId,
    table: &mut SymbolTable,
    collected: &mut CollectedAsts<'a>,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    for item in items {
        match item {
            Item::Mod(m) => {
                let mod_id = ModuleId(table.modules.len() as u32);
                let mut path = table.modules[cur_mod.0 as usize].path.clone();
                path.push(m.name);
                table.modules.push(ModuleDef {
                    id: mod_id,
                    name: Some(m.name),
                    parent: Some(cur_mod),
                    path,
                    entries: BTreeMap::new(),
                    span: m.span,
                });
                register_in_mod(
                    table,
                    cur_mod,
                    m.name,
                    DefId::Module(mod_id),
                    m.vis,
                    m.span,
                    interner,
                    diags,
                );
                match &m.items {
                    Some(sub) => {
                        collect_mod_items(sub, mod_id, table, collected, interner, diags);
                    }
                    None => {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "unexpanded external module `mod {};` (load external module files before semantic analysis)",
                                    interner.resolve(m.name)
                                ),
                                m.span,
                            )
                            .with_code("E0211"),
                        );
                    }
                }
            }
            Item::Use(u) => {
                let mut prefix = Vec::new();
                flatten_use_tree(
                    &u.tree,
                    &mut prefix,
                    cur_mod,
                    u.vis,
                    &mut collected.pending_imports,
                );
            }
            Item::Struct(s) => {
                let id = StructId(table.structs.len() as u32);
                let has_copy = s
                    .attrs
                    .iter()
                    .any(|a| !a.is_inner && interner.resolve(a.name) == "copy");
                let type_params = extract_type_params(&s.generics, interner, diags);
                register_in_mod(
                    table,
                    cur_mod,
                    s.name,
                    DefId::Struct(id),
                    s.vis,
                    s.span,
                    interner,
                    diags,
                );
                table.structs.push(StructDef {
                    id,
                    name: s.name,
                    module: cur_mod,
                    vis: s.vis,
                    is_copy: has_copy,
                    type_params,
                    fields: Vec::new(),
                    span: s.span,
                });
                collected.structs.push((id, cur_mod, s));
            }
            Item::Enum(e) => {
                let id = EnumId(table.enums.len() as u32);
                let has_copy = e
                    .attrs
                    .iter()
                    .any(|a| !a.is_inner && interner.resolve(a.name) == "copy");
                let type_params = extract_type_params(&e.generics, interner, diags);
                register_in_mod(
                    table,
                    cur_mod,
                    e.name,
                    DefId::Enum(id),
                    e.vis,
                    e.span,
                    interner,
                    diags,
                );
                table.enums.push(EnumDef {
                    id,
                    name: e.name,
                    module: cur_mod,
                    vis: e.vis,
                    is_copy: has_copy,
                    type_params,
                    variants: Vec::new(),
                    span: e.span,
                });
                collected.enums.push((id, cur_mod, e));
            }
            Item::TypeAlias(ta) => {
                let id = TypeAliasId(table.type_aliases.len() as u32);
                let type_params = extract_type_params(&ta.generics, interner, diags);
                register_in_mod(
                    table,
                    cur_mod,
                    ta.name,
                    DefId::TypeAlias(id),
                    ta.vis,
                    ta.span,
                    interner,
                    diags,
                );
                table.type_aliases.push(TypeAliasDef {
                    name: ta.name,
                    module: cur_mod,
                    vis: ta.vis,
                    type_params,
                    ty: Ty::Error,
                    span: ta.span,
                });
                collected.aliases.push((id, cur_mod, ta));
            }
            Item::Fn(f) => {
                let id = FnId(table.fns.len() as u32);
                let type_params = extract_type_params(&f.generics, interner, diags);
                register_in_mod(
                    table,
                    cur_mod,
                    f.name,
                    DefId::Fn(id),
                    f.vis,
                    f.span,
                    interner,
                    diags,
                );
                table.fns.push(FnSig {
                    id,
                    name: f.name,
                    module: cur_mod,
                    vis: f.vis,
                    kind: f.kind,
                    is_unsafe: f.is_unsafe,
                    type_params,
                    params: Vec::new(),
                    ret: Ty::Unit,
                    span: f.span,
                });
                collected.fns.push((id, cur_mod, f));
            }
            Item::Theorem(t) => {
                let id = TheoremId(table.theorems.len() as u32);
                let type_params = extract_type_params(&t.generics, interner, diags);
                register_in_mod(
                    table,
                    cur_mod,
                    t.name,
                    DefId::Theorem(id),
                    t.vis,
                    t.span,
                    interner,
                    diags,
                );
                table.theorems.push(TheoremSig {
                    id,
                    name: t.name,
                    module: cur_mod,
                    vis: t.vis,
                    type_params,
                    params: Vec::new(),
                    span: t.span,
                });
                collected.theorems.push((id, cur_mod, t));
            }
            Item::Axiom(a) => {
                let id = AxiomId(table.axioms.len() as u32);
                let type_params = extract_type_params(&a.generics, interner, diags);
                register_in_mod(
                    table,
                    cur_mod,
                    a.name,
                    DefId::Axiom(id),
                    a.vis,
                    a.span,
                    interner,
                    diags,
                );
                table.axioms.push(AxiomSig {
                    id,
                    name: a.name,
                    module: cur_mod,
                    vis: a.vis,
                    type_params,
                    params: Vec::new(),
                    span: a.span,
                });
                collected.axioms.push((id, cur_mod, a));
            }
            Item::Const(c) => {
                let id = ConstId(table.consts.len() as u32);
                register_in_mod(
                    table,
                    cur_mod,
                    c.name,
                    DefId::Const(id),
                    c.vis,
                    c.span,
                    interner,
                    diags,
                );
                table.consts.push(ConstSig {
                    id,
                    name: c.name,
                    module: cur_mod,
                    vis: c.vis,
                    ty: Ty::Error,
                    span: c.span,
                });
                collected.consts.push((id, cur_mod, c));
            }
            Item::Error { .. } => {}
        }
    }
}

enum ImportAttempt {
    Resolved(DefId),
    Deferred,
    Failed(Diagnostic),
}

fn has_pending_import(
    pending: &[PendingImport],
    mod_id: ModuleId,
    name: Symbol,
    exclude_idx: Option<usize>,
) -> bool {
    pending
        .iter()
        .enumerate()
        .any(|(i, p)| Some(i) != exclude_idx && p.in_mod == mod_id && p.bind_name == name)
}

fn try_resolve_import(
    table: &SymbolTable,
    pending: &[PendingImport],
    imp_idx: usize,
    interner: &Interner,
) -> ImportAttempt {
    let imp = &pending[imp_idx];
    let Some(&first) = imp.path.first() else {
        return ImportAttempt::Failed(
            Diagnostic::error("empty import path", imp.span).with_code("E0206"),
        );
    };
    let full_path = || {
        imp.path
            .iter()
            .map(|s| interner.resolve(*s))
            .collect::<Vec<_>>()
            .join("::")
    };

    // Resolve first segment: check `in_mod.entries`, or (when `path.len() > 1`)
    // walk ancestor modules for visible `DefId::Module(_)`.
    let mut cur_entry =
        if let Some(entry) = table.modules[imp.in_mod.0 as usize].entries.get(&first) {
            *entry
        } else if has_pending_import(pending, imp.in_mod, first, Some(imp_idx)) {
            return ImportAttempt::Deferred;
        } else if imp.path.len() > 1 {
            let mut found = None;
            let mut anc = table.modules[imp.in_mod.0 as usize].parent;
            while let Some(anc_id) = anc {
                let anc_def = &table.modules[anc_id.0 as usize];
                if let Some(entry) = anc_def.entries.get(&first)
                    && matches!(entry.def, DefId::Module(_))
                    && table.is_visible(entry.vis, entry.vis_mod, imp.in_mod)
                {
                    found = Some(*entry);
                    break;
                }
                if has_pending_import(pending, anc_id, first, Some(imp_idx)) {
                    return ImportAttempt::Deferred;
                }
                anc = anc_def.parent;
            }
            match found {
                Some(e) => e,
                None => {
                    return ImportAttempt::Failed(
                        Diagnostic::error(format!("unresolved import `{}`", full_path()), imp.span)
                            .with_code("E0206"),
                    );
                }
            }
        } else {
            return ImportAttempt::Failed(
                Diagnostic::error(format!("unresolved import `{}`", full_path()), imp.span)
                    .with_code("E0206"),
            );
        };

    // Walk remaining segments, checking visibility on every step.
    let last_idx = imp.path.len() - 1;
    for i in 0..last_idx {
        let seg = imp.path[i];
        let next_sym = imp.path[i + 1];
        match cur_entry.def {
            DefId::Module(mid) => {
                if let Some(next_entry) = table.modules[mid.0 as usize].entries.get(&next_sym) {
                    if !table.is_visible(next_entry.vis, next_entry.vis_mod, imp.in_mod) {
                        return ImportAttempt::Failed(
                            Diagnostic::error(
                                format!(
                                    "cannot import private item `{}` from module `{}`",
                                    interner.resolve(next_sym),
                                    interner.resolve(seg)
                                ),
                                imp.span,
                            )
                            .with_code("E0210")
                            .with_label(next_entry.span, "defined as private here"),
                        );
                    }
                    cur_entry = *next_entry;
                } else if has_pending_import(pending, mid, next_sym, None) {
                    return ImportAttempt::Deferred;
                } else {
                    return ImportAttempt::Failed(
                        Diagnostic::error(
                            format!(
                                "unresolved import `{}`: `{}` not found in module `{}`",
                                full_path(),
                                interner.resolve(next_sym),
                                interner.resolve(seg)
                            ),
                            imp.span,
                        )
                        .with_code("E0206"),
                    );
                }
            }
            DefId::Enum(_) => {
                let enum_name = interner.resolve(seg);
                let var_name = interner.resolve(next_sym);
                return ImportAttempt::Failed(
                    Diagnostic::error(
                        format!(
                            "cannot import enum variant `{enum_name}::{var_name}` directly"
                        ),
                        imp.span,
                    )
                    .with_code("E0206")
                    .with_note(format!(
                        "import the enum `{enum_name}` instead and reference it as `{enum_name}::{var_name}`"
                    )),
                );
            }
            _ => {
                return ImportAttempt::Failed(
                    Diagnostic::error(
                        format!(
                            "unresolved import `{}`: `{}` is not a module",
                            full_path(),
                            interner.resolve(seg)
                        ),
                        imp.span,
                    )
                    .with_code("E0206"),
                );
            }
        }
    }

    ImportAttempt::Resolved(cur_entry.def)
}

/// Pass 1a2: resolve all `use` / `pub use` imports to a fixed point, supporting
/// arbitrary re-export chains and diagnosing cycles (`E0202`), privacy (`E0210`),
/// bare enum variant imports (`E0206`), and missing items (`E0206`).
fn resolve_imports(
    table: &mut SymbolTable,
    mut pending: Vec<PendingImport>,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    loop {
        if pending.is_empty() {
            break;
        }
        let mut progress = false;
        let mut next_pending: Vec<PendingImport> = Vec::new();
        let mut resolved_batch: Vec<(ModuleId, Symbol, DefId, Visibility, Span)> = Vec::new();
        let mut failed_batch: Vec<Diagnostic> = Vec::new();

        for i in 0..pending.len() {
            match try_resolve_import(table, &pending, i, interner) {
                ImportAttempt::Resolved(def) => {
                    let imp = &pending[i];
                    resolved_batch.push((imp.in_mod, imp.bind_name, def, imp.vis, imp.span));
                    progress = true;
                }
                ImportAttempt::Failed(diag) => {
                    failed_batch.push(diag);
                    progress = true;
                }
                ImportAttempt::Deferred => {
                    let imp = &pending[i];
                    next_pending.push(PendingImport {
                        in_mod: imp.in_mod,
                        vis: imp.vis,
                        path: imp.path.clone(),
                        bind_name: imp.bind_name,
                        span: imp.span,
                    });
                }
            }
        }

        for (in_mod, bind_name, def, vis, span) in resolved_batch {
            register_in_mod(table, in_mod, bind_name, def, vis, span, interner, diags);
        }
        for diag in failed_batch {
            diags.push(diag);
        }

        pending = next_pending;
        if !progress {
            break;
        }
    }

    // Any remaining deferred imports stalled on a `use` cycle.
    for imp in pending {
        let path_str = imp
            .path
            .iter()
            .map(|s| interner.resolve(*s))
            .collect::<Vec<_>>()
            .join("::");
        diags.push(
            Diagnostic::error(format!("cyclic `use` import `{path_str}`"), imp.span)
                .with_code("E0202"),
        );
    }
}

/// Pass 1: collect all top-level and module items, resolve `use`/`pub use` imports,
/// resolve type expressions, and validate structural v0 invariants (`#[copy]` rules,
/// no `&mut` in structs/returns, no spec-only sorts in `Exec` signatures).
pub(crate) fn collect_items(
    program: &Program,
    sources: &dyn SourceProvider,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> SymbolTable {
    let mut table = SymbolTable::default();
    table.modules.push(ModuleDef {
        id: ModuleId::ROOT,
        name: None,
        parent: None,
        path: Vec::new(),
        entries: BTreeMap::new(),
        span: Span::synthetic(),
    });

    // 1a. Recursively register every module and item in pre-order DFS.
    let mut collected = CollectedAsts::default();
    collect_mod_items(
        &program.items,
        ModuleId::ROOT,
        &mut table,
        &mut collected,
        interner,
        diags,
    );

    // 1a2. Resolve `use` / `pub use` imports to a fixed point.
    resolve_imports(&mut table, collected.pending_imports, interner, diags);

    // 1b. Resolve type aliases with cycle detection.
    let mut visiting_aliases = vec![false; collected.aliases.len()];
    let mut resolved_aliases = vec![false; collected.aliases.len()];
    for i in 0..collected.aliases.len() {
        resolve_alias_rec(
            i,
            &collected.aliases,
            &mut visiting_aliases,
            &mut resolved_aliases,
            &mut table,
            sources,
            interner,
            diags,
        );
    }

    // 1c. Resolve struct fields and validate v0 struct invariants.
    for &(sid, in_mod, sdecl) in &collected.structs {
        let active_params = table.structs[sid.0 as usize].type_params.clone();
        let mut fields = Vec::with_capacity(sdecl.fields.len());
        for f in &sdecl.fields {
            let ty = resolve_type_expr(
                &f.ty,
                &table,
                in_mod,
                &active_params,
                false,
                sources,
                interner,
                diags,
            );
            if ty.contains_spec_only() {
                diags.push(
                    Diagnostic::error(
                        "erased specification sort cannot be stored in an executable struct field",
                        f.ty.span(),
                    )
                    .with_code("E0204"),
                );
            }
            if ty.contains_mut_ref() {
                diags.push(
                    Diagnostic::error(
                        "exclusive `&mut` references cannot be stored inside struct fields in Sigillum v0",
                        f.ty.span(),
                    )
                    .with_code("E0205"),
                );
            }
            fields.push(StructFieldDef {
                name: f.name,
                vis: f.vis,
                ty,
                span: f.span,
            });
        }
        table.structs[sid.0 as usize].fields = fields;
    }

    // 1c2. Resolve enum variants and validate v0 enum invariants.
    for &(eid, in_mod, edecl) in &collected.enums {
        let active_params = table.enums[eid.0 as usize].type_params.clone();
        if edecl.variants.is_empty() {
            diags.push(
                Diagnostic::error(
                    format!(
                        "enum `{}` must have at least one variant",
                        interner.resolve(edecl.name)
                    ),
                    edecl.span,
                )
                .with_code("E0204"),
            );
        }
        let mut seen_variants: HashMap<Symbol, Span> = HashMap::new();
        let mut variants = Vec::with_capacity(edecl.variants.len());
        for v in &edecl.variants {
            if let Some(&prev_span) = seen_variants.get(&v.name) {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "duplicate variant `{}` in enum `{}`",
                            interner.resolve(v.name),
                            interner.resolve(edecl.name)
                        ),
                        v.span,
                    )
                    .with_code("E0201")
                    .with_label(prev_span, "previous variant definition here"),
                );
            } else {
                seen_variants.insert(v.name, v.span);
            }
            let mut field_tys = Vec::with_capacity(v.fields.len());
            for fty_expr in &v.fields {
                let ty = resolve_type_expr(
                    fty_expr,
                    &table,
                    in_mod,
                    &active_params,
                    false,
                    sources,
                    interner,
                    diags,
                );
                if ty.contains_spec_only() {
                    diags.push(
                        Diagnostic::error(
                            "erased specification sort cannot be stored in an executable enum variant",
                            fty_expr.span(),
                        )
                        .with_code("E0204"),
                    );
                }
                if ty.contains_mut_ref() {
                    diags.push(
                        Diagnostic::error(
                            "exclusive `&mut` references cannot be stored inside enum variants in Sigillum v0",
                            fty_expr.span(),
                        )
                        .with_code("E0205"),
                    );
                }
                field_tys.push(ty);
            }
            variants.push(VariantDef {
                name: v.name,
                fields: field_tys,
                span: v.span,
            });
        }
        table.enums[eid.0 as usize].variants = variants;
    }

    // 1c3. Infinite-size recursive ADT cycle & non-regular polymorphic cycle detection (`E0202`).
    check_adt_cycles(&table, interner, diags);

    // 1c4. Validate `#[copy] struct` and `#[copy] enum`: every field must be `Copy`
    // assuming `Ty::Param` is `Copy`.
    for s in &table.structs {
        if s.is_copy {
            for f in &s.fields {
                if !table.is_ty_copy_decl(&f.ty) {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "`#[copy]` struct `{}` contains non-Copy field `{}`",
                                interner.resolve(s.name),
                                interner.resolve(f.name)
                            ),
                            f.span,
                        )
                        .with_code("E0203")
                        .with_label(s.span, "struct marked `#[copy]` here"),
                    );
                }
            }
        }
    }
    for e in &table.enums {
        if e.is_copy {
            for v in &e.variants {
                for fty in &v.fields {
                    if !table.is_ty_copy_decl(fty) {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "`#[copy]` enum `{}` contains non-Copy field in variant `{}`",
                                    interner.resolve(e.name),
                                    interner.resolve(v.name)
                                ),
                                v.span,
                            )
                            .with_code("E0203")
                            .with_label(e.span, "enum marked `#[copy]` here"),
                        );
                    }
                }
            }
        }
    }

    // 1c5. Validate `: Copy` bounds on generic type arguments appearing inside
    // type aliases, struct fields, and enum variant fields now that all ADTs are populated.
    for ta in &table.type_aliases {
        check_ty_copy_bounds(&ta.ty, &table, &ta.type_params, ta.span, interner, diags);
    }
    for s in &table.structs {
        for f in &s.fields {
            check_ty_copy_bounds(&f.ty, &table, &s.type_params, f.span, interner, diags);
        }
    }
    for e in &table.enums {
        for v in &e.variants {
            for fty in &v.fields {
                check_ty_copy_bounds(fty, &table, &e.type_params, v.span, interner, diags);
            }
        }
    }

    // 1d. Resolve fn, theorem, axiom, and const signatures in their owning modules.
    for &(fid, in_mod, f) in &collected.fns {
        let fn_idx = fid.0 as usize;
        let active_params = table.fns[fn_idx].type_params.clone();
        let mut params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let ty = resolve_type_expr(
                &p.ty,
                &table,
                in_mod,
                &active_params,
                true,
                sources,
                interner,
                diags,
            );
            if f.kind != FnKind::Spec && !p.is_ghost && ty.contains_spec_only() {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "non-ghost parameter `{}` of runtime function cannot have erased spec type",
                            interner.resolve(p.name)
                        ),
                        p.ty.span(),
                    )
                    .with_code("E0204")
                    .with_note("mark the parameter `ghost` or use a machine integer type"),
                );
            }
            params.push(ParamSig {
                name: p.name,
                ty,
                is_ghost: p.is_ghost,
                is_mut: p.is_mut,
                span: p.span,
            });
        }
        let ret = match &f.return_type {
            Some(rt) => {
                let ty = resolve_type_expr(
                    rt,
                    &table,
                    in_mod,
                    &active_params,
                    true,
                    sources,
                    interner,
                    diags,
                );
                if f.kind != FnKind::Spec && ty.contains_spec_only() {
                    diags.push(
                        Diagnostic::error(
                            "runtime function cannot return an erased specification sort",
                            rt.span(),
                        )
                        .with_code("E0204"),
                    );
                }
                if f.kind != FnKind::Spec && ty.contains_mut_ref() {
                    diags.push(
                        Diagnostic::error(
                            "returning `&mut` references is not supported in Sigillum v0",
                            rt.span(),
                        )
                        .with_code("E0205"),
                    );
                }
                ty
            }
            None => Ty::Unit,
        };
        table.fns[fn_idx].params = params;
        table.fns[fn_idx].ret = ret;
    }

    for &(tid, in_mod, t) in &collected.theorems {
        let thm_idx = tid.0 as usize;
        let active_params = table.theorems[thm_idx].type_params.clone();
        let params = t
            .params
            .iter()
            .map(|p| ParamSig {
                name: p.name,
                ty: resolve_type_expr(
                    &p.ty,
                    &table,
                    in_mod,
                    &active_params,
                    true,
                    sources,
                    interner,
                    diags,
                ),
                is_ghost: true,
                is_mut: false,
                span: p.span,
            })
            .collect();
        table.theorems[thm_idx].params = params;
    }

    for &(aid, in_mod, a) in &collected.axioms {
        let ax_idx = aid.0 as usize;
        let active_params = table.axioms[ax_idx].type_params.clone();
        let params = a
            .params
            .iter()
            .map(|p| ParamSig {
                name: p.name,
                ty: resolve_type_expr(
                    &p.ty,
                    &table,
                    in_mod,
                    &active_params,
                    true,
                    sources,
                    interner,
                    diags,
                ),
                is_ghost: true,
                is_mut: false,
                span: p.span,
            })
            .collect();
        table.axioms[ax_idx].params = params;
    }

    for &(cid, in_mod, c) in &collected.consts {
        let ty = resolve_type_expr(&c.ty, &table, in_mod, &[], true, sources, interner, diags);
        table.consts[cid.0 as usize].ty = ty;
    }

    table
}

fn extract_type_params(
    generics: &[GenericParam],
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> Vec<TypeParamDef> {
    let mut out = Vec::new();
    let mut seen: HashMap<Symbol, Span> = HashMap::new();
    for gp in generics {
        match gp {
            GenericParam::Lifetime { .. } => {
                // Lifetimes are accepted and erased in Sigillum v0.
            }
            GenericParam::Type {
                name,
                is_copy,
                span,
            } => {
                if let Some(&prev) = seen.get(name) {
                    diags.push(
                        Diagnostic::error(
                            format!("duplicate type parameter `{}`", interner.resolve(*name)),
                            *span,
                        )
                        .with_code("E0201")
                        .with_label(prev, "previous type parameter declared here"),
                    );
                } else {
                    seen.insert(*name, *span);
                    out.push(TypeParamDef {
                        name: *name,
                        is_copy: *is_copy,
                        span: *span,
                    });
                }
            }
            GenericParam::Const { span, .. } => {
                diags.push(
                    Diagnostic::error(
                        "const generic parameters are not yet supported in Sigillum v0",
                        *span,
                    )
                    .with_code("E0207"),
                );
            }
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn register_in_mod(
    table: &mut SymbolTable,
    in_mod: ModuleId,
    name: Symbol,
    def: DefId,
    vis: Visibility,
    span: Span,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    if let Some(prev) = table.modules[in_mod.0 as usize].entries.get(&name) {
        let msg = if in_mod == ModuleId::ROOT {
            format!(
                "duplicate top-level definition `{}`",
                interner.resolve(name)
            )
        } else {
            format!(
                "duplicate definition `{}` in module",
                interner.resolve(name)
            )
        };
        diags.push(
            Diagnostic::error(msg, span)
                .with_code("E0201")
                .with_label(prev.span, "previous definition here"),
        );
    } else {
        table.modules[in_mod.0 as usize].entries.insert(
            name,
            ScopeEntry {
                def,
                vis,
                vis_mod: in_mod,
                span,
            },
        );
        if in_mod == ModuleId::ROOT {
            table.top_level.insert(name, (def, span));
        }
    }
}

fn collect_alias_refs_in_type_expr(
    ty_expr: &TypeExpr,
    from_mod: ModuleId,
    active_params: &[TypeParamDef],
    table: &SymbolTable,
    out: &mut Vec<usize>,
) {
    match ty_expr {
        TypeExpr::Path {
            segments, generics, ..
        } => {
            let is_type_param =
                segments.len() == 1 && active_params.iter().any(|tp| tp.name == segments[0]);
            if !is_type_param
                && let Some(ResolvedPath::Item {
                    def: DefId::TypeAlias(target),
                    ..
                }) = table.peek_path_in_mod(segments, from_mod)
            {
                let idx = target.0 as usize;
                if !out.contains(&idx) {
                    out.push(idx);
                }
            }
            for ga in generics {
                if let GenericArg::Type(t) = ga {
                    collect_alias_refs_in_type_expr(t, from_mod, active_params, table, out);
                }
            }
        }
        TypeExpr::Seq { elem, .. }
        | TypeExpr::Slice { elem, .. }
        | TypeExpr::Array { elem, .. }
        | TypeExpr::Ref { inner: elem, .. }
        | TypeExpr::RawPtr { inner: elem, .. } => {
            collect_alias_refs_in_type_expr(elem, from_mod, active_params, table, out);
        }
        TypeExpr::Tuple { elems, .. } => {
            for e in elems {
                collect_alias_refs_in_type_expr(e, from_mod, active_params, table, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_alias_rec(
    idx: usize,
    alias_asts: &[(TypeAliasId, ModuleId, &TypeAliasDecl)],
    visiting: &mut [bool],
    resolved: &mut [bool],
    table: &mut SymbolTable,
    sources: &dyn SourceProvider,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    if resolved[idx] {
        return;
    }
    if visiting[idx] {
        let (_, _, decl) = alias_asts[idx];
        diags.push(
            Diagnostic::error(
                format!("cyclic type alias `{}`", interner.resolve(decl.name)),
                decl.span,
            )
            .with_code("E0202"),
        );
        table.type_aliases[idx].ty = Ty::Error;
        resolved[idx] = true;
        return;
    }
    visiting[idx] = true;
    let (_, in_mod, decl) = alias_asts[idx];
    let active_params = table.type_aliases[idx].type_params.clone();

    let mut referenced = Vec::new();
    collect_alias_refs_in_type_expr(&decl.ty, in_mod, &active_params, table, &mut referenced);
    for target_idx in referenced {
        resolve_alias_rec(
            target_idx, alias_asts, visiting, resolved, table, sources, interner, diags,
        );
    }

    let ty = resolve_type_expr(
        &decl.ty,
        table,
        in_mod,
        &active_params,
        false,
        sources,
        interner,
        diags,
    );
    table.type_aliases[idx].ty = ty;
    visiting[idx] = false;
    resolved[idx] = true;
}

/// Resolve surface generic arguments (`<'a, u64, ...>`), erasing lifetimes and
/// rejecting const generic arguments with `E0207`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_generic_args(
    generics: &[GenericArg],
    table: &SymbolTable,
    from_mod: ModuleId,
    active_params: &[TypeParamDef],
    check_bounds: bool,
    sources: &dyn SourceProvider,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> Vec<Ty> {
    let mut out = Vec::new();
    for ga in generics {
        match ga {
            GenericArg::Lifetime { .. } => {
                // Lifetimes are accepted and erased in Sigillum v0.
            }
            GenericArg::Type(t) => {
                out.push(resolve_type_expr(
                    t,
                    table,
                    from_mod,
                    active_params,
                    check_bounds,
                    sources,
                    interner,
                    diags,
                ));
            }
            GenericArg::Const(expr) => {
                diags.push(
                    Diagnostic::error(
                        "const generic arguments are not yet supported in Sigillum v0",
                        expr.span(),
                    )
                    .with_code("E0207"),
                );
            }
        }
    }
    out
}

/// Validate `: Copy` bounds on every `Ty::Struct` / `Ty::Enum` application inside `ty`.
pub(crate) fn check_ty_copy_bounds(
    ty: &Ty,
    table: &SymbolTable,
    active_params: &[TypeParamDef],
    span: Span,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    match ty {
        Ty::Struct(sid, args) => {
            let sdef = &table.structs[sid.0 as usize];
            for (tp, arg) in sdef.type_params.iter().zip(args.iter()) {
                if tp.is_copy && *arg != Ty::Error && !table.is_ty_copy(arg, active_params) {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "type argument `{}` does not satisfy `: Copy` bound on type parameter `{}` of `{}`",
                                arg.display_with(
                                    &|id| table.struct_name(id, interner),
                                    &|id| table.enum_name(id, interner),
                                    &|sym| interner.resolve(sym).to_string(),
                                ),
                                interner.resolve(tp.name),
                                interner.resolve(sdef.name)
                            ),
                            span,
                        )
                        .with_code("E0401"),
                    );
                }
                check_ty_copy_bounds(arg, table, active_params, span, interner, diags);
            }
        }
        Ty::Enum(eid, args) => {
            let edef = &table.enums[eid.0 as usize];
            for (tp, arg) in edef.type_params.iter().zip(args.iter()) {
                if tp.is_copy && *arg != Ty::Error && !table.is_ty_copy(arg, active_params) {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "type argument `{}` does not satisfy `: Copy` bound on type parameter `{}` of `{}`",
                                arg.display_with(
                                    &|id| table.struct_name(id, interner),
                                    &|id| table.enum_name(id, interner),
                                    &|sym| interner.resolve(sym).to_string(),
                                ),
                                interner.resolve(tp.name),
                                interner.resolve(edef.name)
                            ),
                            span,
                        )
                        .with_code("E0401"),
                    );
                }
                check_ty_copy_bounds(arg, table, active_params, span, interner, diags);
            }
        }
        Ty::Seq(e)
        | Ty::Array(e, _)
        | Ty::Slice(e)
        | Ty::Ref { inner: e, .. }
        | Ty::RawPtr { inner: e, .. } => {
            check_ty_copy_bounds(e, table, active_params, span, interner, diags);
        }
        Ty::Tuple(elems) | Ty::StructView(_, elems) | Ty::EnumView(_, elems) => {
            for e in elems {
                check_ty_copy_bounds(e, table, active_params, span, interner, diags);
            }
        }
        _ => {}
    }
}

/// Resolve a surface [`TypeExpr`] into a canonical [`Ty`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_type_expr(
    ty_expr: &TypeExpr,
    table: &SymbolTable,
    from_mod: ModuleId,
    active_params: &[TypeParamDef],
    check_bounds: bool,
    sources: &dyn SourceProvider,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> Ty {
    match ty_expr {
        TypeExpr::Primitive { prim, .. } => Ty::from_prim(*prim),
        TypeExpr::Unit { .. } => Ty::Unit,
        TypeExpr::Never { .. } => Ty::Never,
        TypeExpr::Seq { elem, .. } => Ty::Seq(Box::new(resolve_type_expr(
            elem,
            table,
            from_mod,
            active_params,
            check_bounds,
            sources,
            interner,
            diags,
        ))),
        TypeExpr::Tuple { elems, .. } => Ty::Tuple(
            elems
                .iter()
                .map(|e| {
                    resolve_type_expr(
                        e,
                        table,
                        from_mod,
                        active_params,
                        check_bounds,
                        sources,
                        interner,
                        diags,
                    )
                })
                .collect(),
        ),
        TypeExpr::Slice { elem, .. } => Ty::Slice(Box::new(resolve_type_expr(
            elem,
            table,
            from_mod,
            active_params,
            check_bounds,
            sources,
            interner,
            diags,
        ))),
        TypeExpr::Array { elem, len, span } => {
            let elem_ty = resolve_type_expr(
                elem,
                table,
                from_mod,
                active_params,
                check_bounds,
                sources,
                interner,
                diags,
            );
            let count = eval_array_len(len, sources, diags, *span).unwrap_or(0);
            Ty::Array(Box::new(elem_ty), count)
        }
        TypeExpr::Ref { is_mut, inner, .. } => Ty::Ref {
            is_mut: *is_mut,
            inner: Box::new(resolve_type_expr(
                inner,
                table,
                from_mod,
                active_params,
                check_bounds,
                sources,
                interner,
                diags,
            )),
        },
        TypeExpr::RawPtr { is_mut, inner, .. } => Ty::RawPtr {
            is_mut: *is_mut,
            inner: Box::new(resolve_type_expr(
                inner,
                table,
                from_mod,
                active_params,
                check_bounds,
                sources,
                interner,
                diags,
            )),
        },
        TypeExpr::Path {
            segments,
            generics,
            span,
        } => {
            // Check active generic type parameters first (shadowing module scope).
            if segments.len() == 1 {
                let sym = segments[0];
                if let Some((idx, _)) = active_params
                    .iter()
                    .enumerate()
                    .find(|(_, tp)| tp.name == sym)
                {
                    if !generics.is_empty() {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "type parameter `{}` does not accept generic arguments",
                                    interner.resolve(sym)
                                ),
                                *span,
                            )
                            .with_code("E0310"),
                        );
                    }
                    return Ty::Param {
                        index: idx as u32,
                        name: sym,
                    };
                }
            }

            let Some(resolved) =
                table.resolve_path_in_mod(segments, from_mod, *span, interner, diags)
            else {
                return Ty::Error;
            };

            let type_args = resolve_generic_args(
                generics,
                table,
                from_mod,
                active_params,
                check_bounds,
                sources,
                interner,
                diags,
            );

            match resolved {
                ResolvedPath::Item {
                    def: DefId::Struct(id),
                    ..
                } => {
                    let sdef = &table.structs[id.0 as usize];
                    if type_args.len() != sdef.type_params.len() {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "struct `{}` expects {} type argument(s), found {}",
                                    table.struct_display_name(id, interner),
                                    sdef.type_params.len(),
                                    type_args.len()
                                ),
                                *span,
                            )
                            .with_code("E0310"),
                        );
                        return Ty::Error;
                    }
                    for (tp, arg) in sdef.type_params.iter().zip(type_args.iter()) {
                        if arg.contains_mut_ref() {
                            diags.push(
                                Diagnostic::error(
                                    "exclusive `&mut` references cannot be passed as generic type arguments in Sigillum v0",
                                    *span,
                                )
                                .with_code("E0205"),
                            );
                        }
                        if check_bounds
                            && tp.is_copy
                            && *arg != Ty::Error
                            && !table.is_ty_copy(arg, active_params)
                        {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "type argument `{}` does not satisfy `: Copy` bound on type parameter `{}` of `{}`",
                                        arg.display_with(
                                            &|sid| table.struct_display_name(sid, interner),
                                            &|eid| table.enum_display_name(eid, interner),
                                            &|s| interner.resolve(s).to_string(),
                                        ),
                                        interner.resolve(tp.name),
                                        table.struct_display_name(id, interner)
                                    ),
                                    *span,
                                )
                                .with_code("E0401"),
                            );
                        }
                    }
                    Ty::Struct(id, type_args)
                }
                ResolvedPath::Item {
                    def: DefId::Enum(id),
                    ..
                } => {
                    let edef = &table.enums[id.0 as usize];
                    if type_args.len() != edef.type_params.len() {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "enum `{}` expects {} type argument(s), found {}",
                                    table.enum_display_name(id, interner),
                                    edef.type_params.len(),
                                    type_args.len()
                                ),
                                *span,
                            )
                            .with_code("E0310"),
                        );
                        return Ty::Error;
                    }
                    for (tp, arg) in edef.type_params.iter().zip(type_args.iter()) {
                        if arg.contains_mut_ref() {
                            diags.push(
                                Diagnostic::error(
                                    "exclusive `&mut` references cannot be passed as generic type arguments in Sigillum v0",
                                    *span,
                                )
                                .with_code("E0205"),
                            );
                        }
                        if check_bounds
                            && tp.is_copy
                            && *arg != Ty::Error
                            && !table.is_ty_copy(arg, active_params)
                        {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "type argument `{}` does not satisfy `: Copy` bound on type parameter `{}` of `{}`",
                                        arg.display_with(
                                            &|sid| table.struct_display_name(sid, interner),
                                            &|eid| table.enum_display_name(eid, interner),
                                            &|s| interner.resolve(s).to_string(),
                                        ),
                                        interner.resolve(tp.name),
                                        table.enum_display_name(id, interner)
                                    ),
                                    *span,
                                )
                                .with_code("E0401"),
                            );
                        }
                    }
                    Ty::Enum(id, type_args)
                }
                ResolvedPath::Item {
                    def: DefId::TypeAlias(id),
                    ..
                } => {
                    let adef = &table.type_aliases[id.0 as usize];
                    if type_args.len() != adef.type_params.len() {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "type alias `{}` expects {} type argument(s), found {}",
                                    interner.resolve(adef.name),
                                    adef.type_params.len(),
                                    type_args.len()
                                ),
                                *span,
                            )
                            .with_code("E0310"),
                        );
                        return Ty::Error;
                    }
                    for (tp, arg) in adef.type_params.iter().zip(type_args.iter()) {
                        if arg.contains_mut_ref() {
                            diags.push(
                                Diagnostic::error(
                                    "exclusive `&mut` references cannot be passed as generic type arguments in Sigillum v0",
                                    *span,
                                )
                                .with_code("E0205"),
                            );
                        }
                        if check_bounds
                            && tp.is_copy
                            && *arg != Ty::Error
                            && !table.is_ty_copy(arg, active_params)
                        {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "type argument `{}` does not satisfy `: Copy` bound on type parameter `{}` of `{}`",
                                        arg.display_with(
                                            &|sid| table.struct_display_name(sid, interner),
                                            &|eid| table.enum_display_name(eid, interner),
                                            &|s| interner.resolve(s).to_string(),
                                        ),
                                        interner.resolve(tp.name),
                                        interner.resolve(adef.name)
                                    ),
                                    *span,
                                )
                                .with_code("E0401"),
                            );
                        }
                    }
                    let expanded = adef.ty.subst(&type_args);
                    if check_bounds {
                        check_ty_copy_bounds(
                            &expanded,
                            table,
                            active_params,
                            *span,
                            interner,
                            diags,
                        );
                    }
                    expanded
                }
                _ => {
                    let path_str = segments
                        .iter()
                        .map(|s| interner.resolve(*s))
                        .collect::<Vec<_>>()
                        .join("::");
                    diags.push(
                        Diagnostic::error(format!("`{path_str}` is not a type"), *span)
                            .with_code("E0206"),
                    );
                    Ty::Error
                }
            }
        }
        TypeExpr::Error { .. } => Ty::Error,
    }
}

pub(crate) fn eval_array_len(
    expr: &Expr,
    sources: &dyn SourceProvider,
    diags: &mut DiagnosticBag,
    span: Span,
) -> Option<u64> {
    if let Expr::IntLit {
        base, span: lit_sp, ..
    } = expr
    {
        let raw = sources.slice_span(*lit_sp);
        let stripped = strip_int_suffix(raw);
        let digits: String = stripped
            .trim_start_matches("0x")
            .trim_start_matches("0o")
            .trim_start_matches("0b")
            .chars()
            .filter(|&c| c != '_')
            .collect();
        let radix = *base as u32;
        if let Ok(val) = u64::from_str_radix(&digits, radix) {
            return Some(val);
        }
    }
    diags.push(
        Diagnostic::error(
            "array length must be a constant non-negative integer literal in v0",
            span,
        )
        .with_code("E0207"),
    );
    None
}

pub(crate) fn strip_int_suffix(raw: &str) -> &str {
    for suf in [
        "usize", "isize", "u64", "u32", "u16", "u8", "i64", "i32", "i16", "i8", "int", "nat",
    ] {
        if let Some(prefix) = raw.strip_suffix(suf) {
            return prefix.trim_end_matches('_');
        }
    }
    raw
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum AdtNode {
    Struct(StructId),
    Enum(EnumId),
}

fn mark_by_value_params_in_ty(
    ty: &Ty,
    by_value_params: &HashMap<AdtNode, Vec<bool>>,
    flags: &mut [bool],
) {
    match ty {
        Ty::Param { index, .. } => {
            if let Some(slot) = flags.get_mut(*index as usize) {
                *slot = true;
            }
        }
        Ty::Tuple(elems) => {
            for e in elems {
                mark_by_value_params_in_ty(e, by_value_params, flags);
            }
        }
        Ty::Array(elem, _) => {
            mark_by_value_params_in_ty(elem, by_value_params, flags);
        }
        Ty::Struct(id, args) => {
            if let Some(callee_flags) = by_value_params.get(&AdtNode::Struct(*id)) {
                for (arg, &is_bv) in args.iter().zip(callee_flags.iter()) {
                    if is_bv {
                        mark_by_value_params_in_ty(arg, by_value_params, flags);
                    }
                }
            }
        }
        Ty::Enum(id, args) => {
            if let Some(callee_flags) = by_value_params.get(&AdtNode::Enum(*id)) {
                for (arg, &is_bv) in args.iter().zip(callee_flags.iter()) {
                    if is_bv {
                        mark_by_value_params_in_ty(arg, by_value_params, flags);
                    }
                }
            }
        }
        // References and raw pointers introduce indirection with fixed pointer size.
        _ => {}
    }
}

fn collect_direct_adt_deps(
    ty: &Ty,
    by_value_params: &HashMap<AdtNode, Vec<bool>>,
    out: &mut Vec<AdtNode>,
) {
    match ty {
        Ty::Struct(id, args) => {
            let node = AdtNode::Struct(*id);
            out.push(node);
            if let Some(callee_flags) = by_value_params.get(&node) {
                for (arg, &is_bv) in args.iter().zip(callee_flags.iter()) {
                    if is_bv {
                        collect_direct_adt_deps(arg, by_value_params, out);
                    }
                }
            }
        }
        Ty::Enum(id, args) => {
            let node = AdtNode::Enum(*id);
            out.push(node);
            if let Some(callee_flags) = by_value_params.get(&node) {
                for (arg, &is_bv) in args.iter().zip(callee_flags.iter()) {
                    if is_bv {
                        collect_direct_adt_deps(arg, by_value_params, out);
                    }
                }
            }
        }
        Ty::Tuple(elems) => {
            for e in elems {
                collect_direct_adt_deps(e, by_value_params, out);
            }
        }
        Ty::Array(elem, _) => collect_direct_adt_deps(elem, by_value_params, out),
        // References and raw pointers introduce indirection with fixed pointer size.
        _ => {}
    }
}

fn collect_all_adt_edges(ty: &Ty, out: &mut Vec<(AdtNode, Vec<Ty>)>) {
    match ty {
        Ty::Struct(id, args) | Ty::StructView(id, args) => {
            out.push((AdtNode::Struct(*id), args.clone()));
            for a in args {
                collect_all_adt_edges(a, out);
            }
        }
        Ty::Enum(id, args) | Ty::EnumView(id, args) => {
            out.push((AdtNode::Enum(*id), args.clone()));
            for a in args {
                collect_all_adt_edges(a, out);
            }
        }
        Ty::Seq(e)
        | Ty::Array(e, _)
        | Ty::Slice(e)
        | Ty::Ref { inner: e, .. }
        | Ty::RawPtr { inner: e, .. } => {
            collect_all_adt_edges(e, out);
        }
        Ty::Tuple(elems) => {
            for e in elems {
                collect_all_adt_edges(e, out);
            }
        }
        _ => {}
    }
}

fn check_adt_cycles(table: &SymbolTable, interner: &Interner, diags: &mut DiagnosticBag) {
    // 1. Compute `by_value_params` fixed point: which type parameters each ADT
    // stores by value (directly or transitively through other ADTs/tuples/arrays).
    let mut by_value_params: HashMap<AdtNode, Vec<bool>> = HashMap::new();
    for s in &table.structs {
        by_value_params.insert(AdtNode::Struct(s.id), vec![false; s.type_params.len()]);
    }
    for e in &table.enums {
        by_value_params.insert(AdtNode::Enum(e.id), vec![false; e.type_params.len()]);
    }

    loop {
        let mut changed = false;
        for s in &table.structs {
            let node = AdtNode::Struct(s.id);
            let mut flags = by_value_params[&node].clone();
            for f in &s.fields {
                mark_by_value_params_in_ty(&f.ty, &by_value_params, &mut flags);
            }
            if flags != by_value_params[&node] {
                by_value_params.insert(node, flags);
                changed = true;
            }
        }
        for e in &table.enums {
            let node = AdtNode::Enum(e.id);
            let mut flags = by_value_params[&node].clone();
            for v in &e.variants {
                for fty in &v.fields {
                    mark_by_value_params_in_ty(fty, &by_value_params, &mut flags);
                }
            }
            if flags != by_value_params[&node] {
                by_value_params.insert(node, flags);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 2. Infinite-size by-value cycle detection (`E0202`).
    let mut state: HashMap<AdtNode, u8> = HashMap::new();
    let mut reported: HashSet<AdtNode> = HashSet::new();

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        node: AdtNode,
        table: &SymbolTable,
        by_value_params: &HashMap<AdtNode, Vec<bool>>,
        interner: &Interner,
        state: &mut HashMap<AdtNode, u8>,
        stack: &mut Vec<AdtNode>,
        reported: &mut HashSet<AdtNode>,
        diags: &mut DiagnosticBag,
    ) {
        state.insert(node, 1);
        stack.push(node);

        let mut deps = Vec::new();
        match node {
            AdtNode::Struct(sid) => {
                for f in &table.structs[sid.0 as usize].fields {
                    collect_direct_adt_deps(&f.ty, by_value_params, &mut deps);
                }
            }
            AdtNode::Enum(eid) => {
                for v in &table.enums[eid.0 as usize].variants {
                    for fty in &v.fields {
                        collect_direct_adt_deps(fty, by_value_params, &mut deps);
                    }
                }
            }
        }

        for dep in deps {
            match state.get(&dep).copied().unwrap_or(0) {
                0 => dfs(
                    dep,
                    table,
                    by_value_params,
                    interner,
                    state,
                    stack,
                    reported,
                    diags,
                ),
                1 => {
                    if let Some(pos) = stack.iter().position(|&n| n == dep) {
                        for &cyc in &stack[pos..] {
                            if reported.insert(cyc) {
                                let (name, span) = match cyc {
                                    AdtNode::Struct(sid) => {
                                        let s = &table.structs[sid.0 as usize];
                                        (interner.resolve(s.name), s.span)
                                    }
                                    AdtNode::Enum(eid) => {
                                        let e = &table.enums[eid.0 as usize];
                                        (interner.resolve(e.name), e.span)
                                    }
                                };
                                diags.push(
                                    Diagnostic::error(
                                        format!("recursive type `{name}` has infinite size"),
                                        span,
                                    )
                                    .with_code("E0202"),
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        stack.pop();
        state.insert(node, 2);
    }

    for s in &table.structs {
        let node = AdtNode::Struct(s.id);
        if state.get(&node).copied().unwrap_or(0) == 0 {
            let mut stack = Vec::new();
            dfs(
                node,
                table,
                &by_value_params,
                interner,
                &mut state,
                &mut stack,
                &mut reported,
                diags,
            );
        }
    }
    for e in &table.enums {
        let node = AdtNode::Enum(e.id);
        if state.get(&node).copied().unwrap_or(0) == 0 {
            let mut stack = Vec::new();
            dfs(
                node,
                table,
                &by_value_params,
                interner,
                &mut state,
                &mut stack,
                &mut reported,
                diags,
            );
        }
    }

    // 3. Non-regular polymorphic ADT cycle ban (`E0202`), even through `&` / `*const` / `*mut`.
    let mut full_edges: HashMap<AdtNode, Vec<(AdtNode, Vec<Ty>)>> = HashMap::new();
    let mut all_nodes: Vec<AdtNode> = Vec::new();
    for s in &table.structs {
        let node = AdtNode::Struct(s.id);
        all_nodes.push(node);
        let mut edges = Vec::new();
        for f in &s.fields {
            collect_all_adt_edges(&f.ty, &mut edges);
        }
        full_edges.insert(node, edges);
    }
    for e in &table.enums {
        let node = AdtNode::Enum(e.id);
        all_nodes.push(node);
        let mut edges = Vec::new();
        for v in &e.variants {
            for fty in &v.fields {
                collect_all_adt_edges(fty, &mut edges);
            }
        }
        full_edges.insert(node, edges);
    }

    // Compute reachability in the full ADT graph to detect intra-SCC edges.
    for &u in &all_nodes {
        if reported.contains(&u) {
            continue;
        }
        let Some(edges) = full_edges.get(&u) else {
            continue;
        };
        for (v, args) in edges {
            let has_non_regular = args
                .iter()
                .any(|a| a.has_param() && !matches!(a, Ty::Param { .. }));
            if !has_non_regular {
                continue;
            }
            // Check if `u` is reachable from `v` (meaning edge `u -> v` lies on a cycle).
            let mut seen = HashSet::new();
            let mut stack = vec![*v];
            let mut reaches_u = false;
            while let Some(cur) = stack.pop() {
                if cur == u {
                    reaches_u = true;
                    break;
                }
                if seen.insert(cur)
                    && let Some(nexts) = full_edges.get(&cur)
                {
                    for (nxt, _) in nexts {
                        stack.push(*nxt);
                    }
                }
            }
            if reaches_u && reported.insert(u) {
                let (name, span) = match u {
                    AdtNode::Struct(sid) => {
                        let s = &table.structs[sid.0 as usize];
                        (interner.resolve(s.name), s.span)
                    }
                    AdtNode::Enum(eid) => {
                        let e = &table.enums[eid.0 as usize];
                        (interner.resolve(e.name), e.span)
                    }
                };
                diags.push(
                    Diagnostic::error(
                        format!(
                            "non-regular recursive generic type `{name}` is not allowed (monomorphization would not terminate)"
                        ),
                        span,
                    )
                    .with_code("E0202"),
                );
            }
        }
    }
}
