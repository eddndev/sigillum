//! Unified symbol table and top-level item resolution (Pass 1).
//!
//! Single source of truth for all resolved definitions (`Struct`, `Fn`, `Theorem`,
//! `Axiom`, `Const`, `TypeAlias`) and dense side-tables keyed by `ExprId`.

use std::collections::{BTreeMap, HashMap, HashSet};

use diagnostics::{Diagnostic, DiagnosticBag, SourceProvider, Span};
use lexer::{IntSuffix, Interner, Symbol};
use parser::{
    AxiomDecl, BinOp, ConstDecl, ContractClause, EnumDecl, Expr, ExprId, ExternBlockDecl,
    ExternFnDecl, FnDecl, FnKind, GenericArg, GenericParam, ImplDecl, Item, PrimType, Program,
    SelfReceiver, StructDecl, TheoremDecl, TraitDecl, TypeAliasDecl, TypeExpr, UnaryOp, UseTree,
    Visibility,
};

use crate::ty::{
    AxiomId, ConstId, ConstVal, EnumId, ExternFnId, FnId, IntWidth, Layout, LocalId, Mode,
    ModuleId, PtrWidth, Signedness, StructId, TheoremId, TraitId, TraitImplId, Ty, TypeAliasId,
    align_up, repr_c_layout,
};

/// Any resolved definition referenced by an identifier or path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefId {
    Fn(FnId),
    ExternFn(ExternFnId),
    Struct(StructId),
    Enum(EnumId),
    Variant(EnumId, u32),
    Trait(TraitId),
    TraitMethod(TraitId, u32),
    Theorem(TheoremId),
    Axiom(AxiomId),
    Const(ConstId),
    ConstParam(u32),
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

/// Preset concrete generic arguments `(type_args, const_args)` from a type alias or `Self`.
pub type PresetGenericArgs = (Vec<Ty>, Vec<ConstVal>);

/// Outcome of resolving a single- or multi-segment item/variant/inherent-fn path in a module.
#[derive(Clone, Debug)]
pub enum ResolvedPath {
    Item {
        def: DefId,
        def_span: Span,
    },
    Variant {
        enum_id: EnumId,
        variant_idx: u32,
        preset_args: Option<PresetGenericArgs>,
    },
    InherentFn {
        fn_id: FnId,
        def_span: Span,
        preset_target_ty: Option<Ty>,
    },
    TraitMethod {
        trait_id: TraitId,
        method_idx: u32,
        def_span: Span,
    },
}

/// Generic type parameter declaration (`T`, `T: Copy`, `T: Ord + Copy`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeParamDef {
    pub name: Symbol,
    pub is_copy: bool,
    pub bounds: Vec<TraitId>,
    pub span: Span,
}

/// Generic const parameter declaration (`const N: usize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstParamDef {
    pub name: Symbol,
    pub ty: Ty,
    pub span: Span,
}

/// Declaration order mapping of non-lifetime generic parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GenericParamKind {
    Type(u32),
    Const(u32),
}

/// Owner ADT of an inherent `impl` method.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AdtOwner {
    Struct(StructId),
    Enum(EnumId),
}

/// Inherent method or associated function attached to a `struct` or `enum`.
#[derive(Clone, Debug)]
pub struct InherentMethod {
    pub name: Symbol,
    pub fn_id: FnId,
    pub vis: Visibility,
    pub impl_module: ModuleId,
    pub receiver: Option<SelfReceiver>,
    pub impl_target_ty: Ty,
    pub impl_type_param_count: usize,
    pub impl_const_param_count: usize,
    pub span: Span,
}

/// Resolved `type` alias declaration (`type Alias<T, const N: usize> = ...`).
#[derive(Clone, Debug)]
pub struct TypeAliasDef {
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub type_params: Vec<TypeParamDef>,
    pub const_params: Vec<ConstParamDef>,
    pub param_order: Vec<GenericParamKind>,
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
    pub const_params: Vec<ConstParamDef>,
    pub param_order: Vec<GenericParamKind>,
    pub impl_owner: Option<AdtOwner>,
    pub receiver: Option<SelfReceiver>,
    pub self_ty: Option<Ty>,
    pub params: Vec<ParamSig>,
    pub ret: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ExternFnSig {
    pub id: ExternFnId,
    pub name: Symbol,
    pub abi: String,
    pub module: ModuleId,
    pub vis: Visibility,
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
    pub const_params: Vec<ConstParamDef>,
    pub param_order: Vec<GenericParamKind>,
    pub fields: Vec<StructFieldDef>,
    pub inherent_methods: Vec<InherentMethod>,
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
    pub const_params: Vec<ConstParamDef>,
    pub param_order: Vec<GenericParamKind>,
    pub variants: Vec<VariantDef>,
    pub inherent_methods: Vec<InherentMethod>,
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
    pub const_params: Vec<ConstParamDef>,
    pub param_order: Vec<GenericParamKind>,
    pub self_ty: Option<Ty>,
    pub params: Vec<ParamSig>,
    pub span: Span,
}

/// Resolved signature of a method or `spec fn` declared inside a `trait`.
#[derive(Clone, Debug)]
pub struct TraitMethodSig {
    pub name: Symbol,
    pub kind: FnKind,
    pub is_unsafe: bool,
    pub receiver: Option<SelfReceiver>,
    pub params: Vec<ParamSig>,
    pub ret: Ty,
    pub span: Span,
}

/// Resolved signature of a mathematical law (`theorem ...;`) declared inside a `trait`.
#[derive(Clone, Debug)]
pub struct TraitLawSig {
    pub name: Symbol,
    pub params: Vec<ParamSig>,
    pub span: Span,
}

/// Resolved `trait` declaration (`Self` is represented as `Ty::Param { index: 0, .. }`).
#[derive(Clone, Debug)]
pub struct TraitDef {
    pub id: TraitId,
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub methods: Vec<TraitMethodSig>,
    pub laws: Vec<TraitLawSig>,
    pub span: Span,
}

/// Resolved `impl<...> Trait for TargetTy` block.
#[derive(Clone, Debug)]
pub struct TraitImplDef {
    pub id: TraitImplId,
    pub trait_id: TraitId,
    pub module: ModuleId,
    pub type_params: Vec<TypeParamDef>,
    pub const_params: Vec<ConstParamDef>,
    pub param_order: Vec<GenericParamKind>,
    pub target_ty: Ty,
    /// Indexed 1-to-1 with `TraitDef::methods` (`None` only after incomplete-impl recovery).
    pub methods: Vec<Option<FnId>>,
    /// Indexed 1-to-1 with `TraitDef::laws`.
    pub law_proofs: Vec<Option<TheoremId>>,
    pub span: Span,
}

/// Outcome of resolving `ty: Trait` in a given generic bound context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedTraitImpl {
    Param {
        param_index: u32,
        trait_id: TraitId,
    },
    Concrete {
        impl_id: TraitImplId,
        type_args: Vec<Ty>,
        const_args: Vec<ConstVal>,
    },
}

#[derive(Clone, Debug)]
pub struct AxiomSig {
    pub id: AxiomId,
    pub name: Symbol,
    pub module: ModuleId,
    pub vis: Visibility,
    pub type_params: Vec<TypeParamDef>,
    pub const_params: Vec<ConstParamDef>,
    pub param_order: Vec<GenericParamKind>,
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
    pub traits: Vec<TraitDef>,
    pub trait_impls: Vec<TraitImplDef>,
    pub impl_method_info: HashMap<FnId, (TraitImplId, u32)>,
    pub fns: Vec<FnSig>,
    pub extern_fns: Vec<ExternFnSig>,
    pub theorems: Vec<TheoremSig>,
    pub axioms: Vec<AxiomSig>,
    pub consts: Vec<ConstSig>,
    pub const_usize_values: Vec<Option<u64>>,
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

    pub fn trait_display_name(&self, id: TraitId, interner: &Interner) -> String {
        let Some(t) = self.traits.get(id.0 as usize) else {
            return format!("Trait#{}", id.0);
        };
        format!(
            "{}{}",
            self.module_prefix(t.module, "::", interner),
            interner.resolve(t.name)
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

    pub fn fn_display_name(&self, id: FnId, interner: &Interner) -> String {
        let Some(f) = self.fns.get(id.0 as usize) else {
            return format!("fn#{}", id.0);
        };
        if let Some(&(impl_id, _)) = self.impl_method_info.get(&id)
            && let Some(imp) = self.trait_impls.get(impl_id.0 as usize)
        {
            let target = imp.target_ty.display_with(
                &|sid| self.struct_display_name(sid, interner),
                &|eid| self.enum_display_name(eid, interner),
                &|sym| interner.resolve(sym).to_string(),
            );
            return format!(
                "<{} as {}>::{}",
                target,
                self.trait_display_name(imp.trait_id, interner),
                interner.resolve(f.name)
            );
        }
        match f.impl_owner {
            Some(AdtOwner::Struct(sid)) => format!(
                "{}::{}",
                self.struct_display_name(sid, interner),
                interner.resolve(f.name)
            ),
            Some(AdtOwner::Enum(eid)) => format!(
                "{}::{}",
                self.enum_display_name(eid, interner),
                interner.resolve(f.name)
            ),
            None => format!(
                "{}{}",
                self.module_prefix(f.module, "::", interner),
                interner.resolve(f.name)
            ),
        }
    }

    pub fn extern_fn_display_name(&self, id: ExternFnId, interner: &Interner) -> String {
        let Some(ef) = self.extern_fns.get(id.0 as usize) else {
            return format!("extern_fn#{}", id.0);
        };
        format!(
            "{}{}",
            self.module_prefix(ef.module, "::", interner),
            interner.resolve(ef.name)
        )
    }

    pub fn fn_mir_stem(&self, id: FnId, interner: &Interner) -> String {
        let Some(f) = self.fns.get(id.0 as usize) else {
            return format!("fn_{}", id.0);
        };
        if let Some(&(impl_id, _)) = self.impl_method_info.get(&id) {
            return format!("trait_impl_{}__{}", impl_id.0, interner.resolve(f.name));
        }
        match f.impl_owner {
            Some(AdtOwner::Struct(sid)) => format!(
                "{}__{}",
                self.struct_mir_stem(sid, interner),
                interner.resolve(f.name)
            ),
            Some(AdtOwner::Enum(eid)) => format!(
                "{}__{}",
                self.enum_mir_stem(eid, interner),
                interner.resolve(f.name)
            ),
            None => format!(
                "{}{}",
                self.module_prefix(f.module, "__", interner),
                interner.resolve(f.name)
            ),
        }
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
                DefId::Struct(sid) if i + 1 == last_idx => {
                    let sdef = self.structs.get(sid.0 as usize)?;
                    let m = sdef.inherent_methods.iter().find(|m| m.name == next_sym)?;
                    if !self.is_visible(m.vis, m.impl_module, from_mod) {
                        return None;
                    }
                    return Some(ResolvedPath::InherentFn {
                        fn_id: m.fn_id,
                        def_span: m.span,
                        preset_target_ty: None,
                    });
                }
                DefId::Enum(eid) if i + 1 == last_idx => {
                    let edef = self.enums.get(eid.0 as usize)?;
                    if let Some(v_idx) = edef.variants.iter().position(|v| v.name == next_sym) {
                        return Some(ResolvedPath::Variant {
                            enum_id: eid,
                            variant_idx: v_idx as u32,
                            preset_args: None,
                        });
                    }
                    let m = edef.inherent_methods.iter().find(|m| m.name == next_sym)?;
                    if !self.is_visible(m.vis, m.impl_module, from_mod) {
                        return None;
                    }
                    return Some(ResolvedPath::InherentFn {
                        fn_id: m.fn_id,
                        def_span: m.span,
                        preset_target_ty: None,
                    });
                }
                DefId::Trait(tid) if i + 1 == last_idx => {
                    let tdef = self.traits.get(tid.0 as usize)?;
                    let (m_idx, m) = tdef
                        .methods
                        .iter()
                        .enumerate()
                        .find(|(_, m)| m.name == next_sym)?;
                    return Some(ResolvedPath::TraitMethod {
                        trait_id: tid,
                        method_idx: m_idx as u32,
                        def_span: m.span,
                    });
                }
                DefId::TypeAlias(aid) if i + 1 == last_idx => {
                    let alias = self.type_aliases.get(aid.0 as usize)?;
                    let alias_is_concrete =
                        alias.type_params.is_empty() && alias.const_params.is_empty();
                    match &alias.ty {
                        Ty::Enum(eid, targs, cargs) => {
                            let edef = self.enums.get(eid.0 as usize)?;
                            if let Some(v_idx) =
                                edef.variants.iter().position(|v| v.name == next_sym)
                            {
                                let preset_args = if alias_is_concrete
                                    && (!targs.is_empty() || !cargs.is_empty())
                                {
                                    Some((targs.clone(), cargs.clone()))
                                } else {
                                    None
                                };
                                return Some(ResolvedPath::Variant {
                                    enum_id: *eid,
                                    variant_idx: v_idx as u32,
                                    preset_args,
                                });
                            }
                            let m = edef.inherent_methods.iter().find(|m| m.name == next_sym)?;
                            if !self.is_visible(m.vis, m.impl_module, from_mod) {
                                return None;
                            }
                            return Some(ResolvedPath::InherentFn {
                                fn_id: m.fn_id,
                                def_span: m.span,
                                preset_target_ty: if alias_is_concrete {
                                    Some(alias.ty.clone())
                                } else {
                                    None
                                },
                            });
                        }
                        Ty::Struct(sid, _, _) => {
                            let sdef = self.structs.get(sid.0 as usize)?;
                            let m = sdef.inherent_methods.iter().find(|m| m.name == next_sym)?;
                            if !self.is_visible(m.vis, m.impl_module, from_mod) {
                                return None;
                            }
                            return Some(ResolvedPath::InherentFn {
                                fn_id: m.fn_id,
                                def_span: m.span,
                                preset_target_ty: if alias_is_concrete {
                                    Some(alias.ty.clone())
                                } else {
                                    None
                                },
                            });
                        }
                        _ => return None,
                    }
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
                DefId::Struct(sid) if i + 1 == last_idx => {
                    let sdef = &self.structs[sid.0 as usize];
                    if let Some(m) = sdef.inherent_methods.iter().find(|m| m.name == next_sym) {
                        if !self.is_visible(m.vis, m.impl_module, from_mod) {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "associated function `{}::{}` is private",
                                        interner.resolve(seg),
                                        interner.resolve(next_sym)
                                    ),
                                    span,
                                )
                                .with_code("E0210")
                                .with_label(m.span, "defined as private here"),
                            );
                            return None;
                        }
                        return Some(ResolvedPath::InherentFn {
                            fn_id: m.fn_id,
                            def_span: m.span,
                            preset_target_ty: None,
                        });
                    }
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "struct `{}` has no associated function `{}`",
                                interner.resolve(seg),
                                interner.resolve(next_sym)
                            ),
                            span,
                        )
                        .with_code("E0206"),
                    );
                    return None;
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
                    if let Some(m) = edef.inherent_methods.iter().find(|m| m.name == next_sym) {
                        if !self.is_visible(m.vis, m.impl_module, from_mod) {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "associated function `{}::{}` is private",
                                        interner.resolve(seg),
                                        interner.resolve(next_sym)
                                    ),
                                    span,
                                )
                                .with_code("E0210")
                                .with_label(m.span, "defined as private here"),
                            );
                            return None;
                        }
                        return Some(ResolvedPath::InherentFn {
                            fn_id: m.fn_id,
                            def_span: m.span,
                            preset_target_ty: None,
                        });
                    }
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "enum `{}` has no variant or associated function `{}`",
                                interner.resolve(seg),
                                interner.resolve(next_sym)
                            ),
                            span,
                        )
                        .with_code("E0206"),
                    );
                    return None;
                }
                DefId::Trait(tid) if i + 1 == last_idx => {
                    let tdef = &self.traits[tid.0 as usize];
                    if let Some((m_idx, m)) = tdef
                        .methods
                        .iter()
                        .enumerate()
                        .find(|(_, m)| m.name == next_sym)
                    {
                        return Some(ResolvedPath::TraitMethod {
                            trait_id: tid,
                            method_idx: m_idx as u32,
                            def_span: m.span,
                        });
                    }
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "trait `{}` has no method `{}`",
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
                    let alias_is_concrete =
                        alias.type_params.is_empty() && alias.const_params.is_empty();
                    match &alias.ty {
                        Ty::Enum(eid, targs, cargs) => {
                            let edef = &self.enums[eid.0 as usize];
                            if let Some(v_idx) =
                                edef.variants.iter().position(|v| v.name == next_sym)
                            {
                                let preset_args = if alias_is_concrete
                                    && (!targs.is_empty() || !cargs.is_empty())
                                {
                                    Some((targs.clone(), cargs.clone()))
                                } else {
                                    None
                                };
                                return Some(ResolvedPath::Variant {
                                    enum_id: *eid,
                                    variant_idx: v_idx as u32,
                                    preset_args,
                                });
                            }
                            if let Some(m) =
                                edef.inherent_methods.iter().find(|m| m.name == next_sym)
                            {
                                if !self.is_visible(m.vis, m.impl_module, from_mod) {
                                    diags.push(
                                        Diagnostic::error(
                                            format!(
                                                "associated function `{}::{}` is private",
                                                interner.resolve(seg),
                                                interner.resolve(next_sym)
                                            ),
                                            span,
                                        )
                                        .with_code("E0210")
                                        .with_label(m.span, "defined as private here"),
                                    );
                                    return None;
                                }
                                return Some(ResolvedPath::InherentFn {
                                    fn_id: m.fn_id,
                                    def_span: m.span,
                                    preset_target_ty: if alias_is_concrete {
                                        Some(alias.ty.clone())
                                    } else {
                                        None
                                    },
                                });
                            }
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "enum `{}` has no variant or associated function `{}`",
                                        interner.resolve(seg),
                                        interner.resolve(next_sym)
                                    ),
                                    span,
                                )
                                .with_code("E0206"),
                            );
                            return None;
                        }
                        Ty::Struct(sid, _, _) => {
                            let sdef = &self.structs[sid.0 as usize];
                            if let Some(m) =
                                sdef.inherent_methods.iter().find(|m| m.name == next_sym)
                            {
                                if !self.is_visible(m.vis, m.impl_module, from_mod) {
                                    diags.push(
                                        Diagnostic::error(
                                            format!(
                                                "associated function `{}::{}` is private",
                                                interner.resolve(seg),
                                                interner.resolve(next_sym)
                                            ),
                                            span,
                                        )
                                        .with_code("E0210")
                                        .with_label(m.span, "defined as private here"),
                                    );
                                    return None;
                                }
                                return Some(ResolvedPath::InherentFn {
                                    fn_id: m.fn_id,
                                    def_span: m.span,
                                    preset_target_ty: if alias_is_concrete {
                                        Some(alias.ty.clone())
                                    } else {
                                        None
                                    },
                                });
                            }
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "struct `{}` has no associated function `{}`",
                                        interner.resolve(seg),
                                        interner.resolve(next_sym)
                                    ),
                                    span,
                                )
                                .with_code("E0206"),
                            );
                            return None;
                        }
                        _ => {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "`{}` is not a module, struct, or enum",
                                        interner.resolve(seg)
                                    ),
                                    span,
                                )
                                .with_code("E0206"),
                            );
                            return None;
                        }
                    }
                }
                _ => {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "`{}` is not a module, struct, or enum",
                                interner.resolve(seg)
                            ),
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
        visiting: &mut HashSet<(AdtNode, Vec<Ty>, Vec<ConstVal>)>,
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
            | Ty::StructView(_, _, _)
            | Ty::EnumView(_, _, _)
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
            Ty::Struct(id, args, cargs) => {
                let Some(sdef) = self.structs.get(id.0 as usize) else {
                    return false;
                };
                if !sdef.is_copy {
                    return false;
                }
                if args.len() != sdef.type_params.len() || cargs.len() != sdef.const_params.len() {
                    return true;
                }
                let key = (AdtNode::Struct(*id), args.clone(), cargs.clone());
                if !visiting.insert(key.clone()) {
                    return true;
                }
                let ok = sdef.fields.iter().all(|f| {
                    let fty = f.ty.subst(args, cargs);
                    self.is_ty_copy_inner(&fty, active_type_params, visiting, depth + 1)
                });
                visiting.remove(&key);
                ok
            }
            Ty::Enum(id, args, cargs) => {
                let Some(edef) = self.enums.get(id.0 as usize) else {
                    return false;
                };
                if !edef.is_copy {
                    return false;
                }
                if args.len() != edef.type_params.len() || cargs.len() != edef.const_params.len() {
                    return true;
                }
                let key = (AdtNode::Enum(*id), args.clone(), cargs.clone());
                if !visiting.insert(key.clone()) {
                    return true;
                }
                let ok = edef.variants.iter().all(|v| {
                    v.fields.iter().all(|f| {
                        let fty = f.subst(args, cargs);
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
    /// any preset generic arguments supplied by a non-generic type alias.
    pub fn lookup_struct_with_args(
        &self,
        sym: Symbol,
    ) -> Option<(StructId, Option<PresetGenericArgs>)> {
        match self.top_level.get(&sym).map(|&(d, _)| d)? {
            DefId::Struct(sid) => Some((sid, None)),
            DefId::TypeAlias(aid) => {
                let alias = self.type_aliases.get(aid.0 as usize)?;
                match &alias.ty {
                    Ty::Struct(sid, args, cargs) => {
                        if alias.type_params.is_empty()
                            && alias.const_params.is_empty()
                            && (!args.is_empty() || !cargs.is_empty())
                        {
                            Some((*sid, Some((args.clone(), cargs.clone()))))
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

    /// Resolve `EnumName::VariantName`, returning any preset generic arguments from a
    /// concrete non-generic type alias.
    pub fn lookup_variant_with_args(
        &self,
        enum_sym: Symbol,
        variant_sym: Symbol,
    ) -> Option<(EnumId, u32, Option<PresetGenericArgs>)> {
        let (eid, preset_args) = match self.top_level.get(&enum_sym).map(|&(d, _)| d)? {
            DefId::Enum(id) => (id, None),
            DefId::TypeAlias(aid) => {
                let alias = self.type_aliases.get(aid.0 as usize)?;
                match &alias.ty {
                    Ty::Enum(id, args, cargs) => {
                        if alias.type_params.is_empty()
                            && alias.const_params.is_empty()
                            && (!args.is_empty() || !cargs.is_empty())
                        {
                            (*id, Some((args.clone(), cargs.clone())))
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
        visiting_structs: &mut HashSet<(StructId, Vec<Ty>, Vec<ConstVal>)>,
        visiting_enums: &mut HashSet<(EnumId, Vec<Ty>, Vec<ConstVal>)>,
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
                let ConstVal::Value(n) = *len else {
                    return None;
                };
                let (es, ea) = self.size_align_rec(elem, w, visiting_structs, visiting_enums)?;
                Some((es.checked_mul(n)?, ea))
            }
            Ty::Tuple(elems) => {
                let fields: Option<Vec<(u64, u64)>> = elems
                    .iter()
                    .map(|e| self.size_align_rec(e, w, visiting_structs, visiting_enums))
                    .collect();
                let layout = repr_c_layout(&fields?);
                Some((layout.size, layout.align))
            }
            Ty::Struct(id, args, cargs) => {
                let layout =
                    self.struct_layout_rec(*id, args, cargs, w, visiting_structs, visiting_enums)?;
                Some((layout.size, layout.align))
            }
            Ty::Enum(id, args, cargs) => {
                let layout =
                    self.enum_layout_rec(*id, args, cargs, w, visiting_structs, visiting_enums)?;
                Some((layout.size, layout.align))
            }
            _ => None,
        }
    }

    /// Compute full `repr(C)` layout (offsets, size, alignment) for a struct instantiation.
    pub fn struct_layout(
        &self,
        id: StructId,
        type_args: &[Ty],
        const_args: &[ConstVal],
        w: PtrWidth,
    ) -> Option<Layout> {
        if type_args.iter().any(Ty::has_param)
            || const_args
                .iter()
                .any(|c| c.has_param() || *c == ConstVal::Error)
        {
            return None;
        }
        let mut visiting_structs = HashSet::new();
        let mut visiting_enums = HashSet::new();
        self.struct_layout_rec(
            id,
            type_args,
            const_args,
            w,
            &mut visiting_structs,
            &mut visiting_enums,
        )
    }

    fn struct_layout_rec(
        &self,
        id: StructId,
        type_args: &[Ty],
        const_args: &[ConstVal],
        w: PtrWidth,
        visiting_structs: &mut HashSet<(StructId, Vec<Ty>, Vec<ConstVal>)>,
        visiting_enums: &mut HashSet<(EnumId, Vec<Ty>, Vec<ConstVal>)>,
    ) -> Option<Layout> {
        let def = self.structs.get(id.0 as usize)?;
        if type_args.len() != def.type_params.len()
            || const_args.len() != def.const_params.len()
            || type_args.iter().any(Ty::has_param)
            || const_args
                .iter()
                .any(|c| c.has_param() || *c == ConstVal::Error)
        {
            return None;
        }
        let key = (id, type_args.to_vec(), const_args.to_vec());
        if !visiting_structs.insert(key.clone()) {
            return None;
        }
        let fields: Option<Vec<(u64, u64)>> = def
            .fields
            .iter()
            .map(|f| {
                let fty = f.ty.subst(type_args, const_args);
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
    pub fn enum_layout(
        &self,
        id: EnumId,
        type_args: &[Ty],
        const_args: &[ConstVal],
        w: PtrWidth,
    ) -> Option<EnumLayout> {
        if type_args.iter().any(Ty::has_param)
            || const_args
                .iter()
                .any(|c| c.has_param() || *c == ConstVal::Error)
        {
            return None;
        }
        let mut visiting_structs = HashSet::new();
        let mut visiting_enums = HashSet::new();
        self.enum_layout_rec(
            id,
            type_args,
            const_args,
            w,
            &mut visiting_structs,
            &mut visiting_enums,
        )
    }

    fn enum_layout_rec(
        &self,
        id: EnumId,
        type_args: &[Ty],
        const_args: &[ConstVal],
        w: PtrWidth,
        visiting_structs: &mut HashSet<(StructId, Vec<Ty>, Vec<ConstVal>)>,
        visiting_enums: &mut HashSet<(EnumId, Vec<Ty>, Vec<ConstVal>)>,
    ) -> Option<EnumLayout> {
        let def = self.enums.get(id.0 as usize)?;
        if type_args.len() != def.type_params.len()
            || const_args.len() != def.const_params.len()
            || type_args.iter().any(Ty::has_param)
            || const_args
                .iter()
                .any(|c| c.has_param() || *c == ConstVal::Error)
        {
            return None;
        }
        let key = (id, type_args.to_vec(), const_args.to_vec());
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
                    let fty = t.subst(type_args, const_args);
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

    /// Resolve whether `ty` satisfies `trait_id` given `active_param_bounds`.
    ///
    /// Normalizes `StructView`/`EnumView` -> `Struct`/`Enum` so `Spec`/`Proof` calls
    /// match trait impls cleanly, checks `Ty::Param` bounds first, then searches
    /// `self.trait_impls` recursively with a depth guard (<= 32).
    pub fn resolve_trait_impl_in_bounds(
        &self,
        ty: &Ty,
        trait_id: TraitId,
        active_param_bounds: &[TypeParamDef],
    ) -> Option<ResolvedTraitImpl> {
        let norm = normalize_view_to_exec(ty);
        self.resolve_trait_impl_rec(&norm, trait_id, active_param_bounds, 0)
    }

    fn resolve_trait_impl_rec(
        &self,
        norm_ty: &Ty,
        trait_id: TraitId,
        active_param_bounds: &[TypeParamDef],
        depth: usize,
    ) -> Option<ResolvedTraitImpl> {
        if depth > 32 {
            return None;
        }
        if *norm_ty == Ty::Error {
            return None;
        }
        if let Ty::Param { index, .. } = norm_ty {
            let tp = active_param_bounds.get(*index as usize)?;
            if tp.bounds.contains(&trait_id) {
                return Some(ResolvedTraitImpl::Param {
                    param_index: *index,
                    trait_id,
                });
            }
            return None;
        }

        for imp in &self.trait_impls {
            if imp.trait_id != trait_id {
                continue;
            }
            let mut type_slots: Vec<Option<Ty>> = vec![None; imp.type_params.len()];
            let mut const_slots: Vec<Option<ConstVal>> = vec![None; imp.const_params.len()];
            if !match_impl_pattern(&imp.target_ty, norm_ty, &mut type_slots, &mut const_slots) {
                continue;
            }
            let Some(type_args): Option<Vec<Ty>> = type_slots.into_iter().collect() else {
                continue;
            };
            let Some(const_args): Option<Vec<ConstVal>> = const_slots.into_iter().collect() else {
                continue;
            };

            let mut all_ok = true;
            for (tp, arg_ty) in imp.type_params.iter().zip(type_args.iter()) {
                if tp.is_copy && !self.is_ty_copy(arg_ty, active_param_bounds) {
                    all_ok = false;
                    break;
                }
                for &req_trait in &tp.bounds {
                    if self
                        .resolve_trait_impl_rec(arg_ty, req_trait, active_param_bounds, depth + 1)
                        .is_none()
                    {
                        all_ok = false;
                        break;
                    }
                }
                if !all_ok {
                    break;
                }
            }
            if all_ok {
                return Some(ResolvedTraitImpl::Concrete {
                    impl_id: imp.id,
                    type_args,
                    const_args,
                });
            }
        }
        None
    }
}

/// Normalize `StructView`/`EnumView` -> `Struct`/`Enum` recursively for trait impl lookup.
pub(crate) fn normalize_view_to_exec(ty: &Ty) -> Ty {
    match ty {
        Ty::StructView(id, targs, cargs) | Ty::Struct(id, targs, cargs) => Ty::Struct(
            *id,
            targs.iter().map(normalize_view_to_exec).collect(),
            cargs.clone(),
        ),
        Ty::EnumView(id, targs, cargs) | Ty::Enum(id, targs, cargs) => Ty::Enum(
            *id,
            targs.iter().map(normalize_view_to_exec).collect(),
            cargs.clone(),
        ),
        Ty::Tuple(es) => Ty::Tuple(es.iter().map(normalize_view_to_exec).collect()),
        Ty::Array(e, n) => Ty::Array(Box::new(normalize_view_to_exec(e)), *n),
        Ty::Slice(e) => Ty::Slice(Box::new(normalize_view_to_exec(e))),
        Ty::Seq(e) => Ty::Seq(Box::new(normalize_view_to_exec(e))),
        Ty::Ref { is_mut, inner } => Ty::Ref {
            is_mut: *is_mut,
            inner: Box::new(normalize_view_to_exec(inner)),
        },
        Ty::RawPtr { is_mut, inner } => Ty::RawPtr {
            is_mut: *is_mut,
            inner: Box::new(normalize_view_to_exec(inner)),
        },
        _ => ty.clone(),
    }
}

/// Normalize `Struct`/`Enum` -> `StructView`/`EnumView` recursively for `Mode::Spec` conformance comparison.
pub(crate) fn normalize_spec_views(ty: &Ty) -> Ty {
    match ty {
        Ty::Struct(id, targs, cargs) | Ty::StructView(id, targs, cargs) => Ty::StructView(
            *id,
            targs.iter().map(normalize_spec_views).collect(),
            cargs.clone(),
        ),
        Ty::Enum(id, targs, cargs) | Ty::EnumView(id, targs, cargs) => Ty::EnumView(
            *id,
            targs.iter().map(normalize_spec_views).collect(),
            cargs.clone(),
        ),
        Ty::Tuple(es) => Ty::Tuple(es.iter().map(normalize_spec_views).collect()),
        Ty::Array(e, n) => Ty::Array(Box::new(normalize_spec_views(e)), *n),
        Ty::Slice(e) => Ty::Slice(Box::new(normalize_spec_views(e))),
        Ty::Seq(e) => Ty::Seq(Box::new(normalize_spec_views(e))),
        Ty::Ref { is_mut, inner } => Ty::Ref {
            is_mut: *is_mut,
            inner: Box::new(normalize_spec_views(inner)),
        },
        Ty::RawPtr { is_mut, inner } => Ty::RawPtr {
            is_mut: *is_mut,
            inner: Box::new(normalize_spec_views(inner)),
        },
        _ => ty.clone(),
    }
}

fn match_const_pattern(
    pattern: ConstVal,
    target: ConstVal,
    const_slots: &mut [Option<ConstVal>],
) -> bool {
    match pattern {
        ConstVal::Param { index, .. } => {
            let idx = index as usize;
            let Some(slot) = const_slots.get_mut(idx) else {
                return false;
            };
            match slot {
                None => {
                    *slot = Some(target);
                    true
                }
                Some(existing) => *existing == target,
            }
        }
        ConstVal::Value(a) => matches!(target, ConstVal::Value(b) if a == b),
        ConstVal::Error => false,
    }
}

fn match_impl_pattern(
    pattern: &Ty,
    target: &Ty,
    type_slots: &mut [Option<Ty>],
    const_slots: &mut [Option<ConstVal>],
) -> bool {
    match pattern {
        Ty::Param { index, .. } => {
            let idx = *index as usize;
            let Some(slot) = type_slots.get_mut(idx) else {
                return false;
            };
            match slot {
                None => {
                    *slot = Some(target.clone());
                    true
                }
                Some(existing) => existing == target,
            }
        }
        Ty::Int(s1, w1) => matches!(target, Ty::Int(s2, w2) if s1 == s2 && w1 == w2),
        Ty::Bool => matches!(target, Ty::Bool),
        Ty::Struct(id1, ts1, cs1) => match target {
            Ty::Struct(id2, ts2, cs2)
                if id1 == id2 && ts1.len() == ts2.len() && cs1.len() == cs2.len() =>
            {
                ts1.iter()
                    .zip(ts2.iter())
                    .all(|(p, t)| match_impl_pattern(p, t, type_slots, const_slots))
                    && cs1
                        .iter()
                        .zip(cs2.iter())
                        .all(|(&p, &t)| match_const_pattern(p, t, const_slots))
            }
            _ => false,
        },
        Ty::Enum(id1, ts1, cs1) => match target {
            Ty::Enum(id2, ts2, cs2)
                if id1 == id2 && ts1.len() == ts2.len() && cs1.len() == cs2.len() =>
            {
                ts1.iter()
                    .zip(ts2.iter())
                    .all(|(p, t)| match_impl_pattern(p, t, type_slots, const_slots))
                    && cs1
                        .iter()
                        .zip(cs2.iter())
                        .all(|(&p, &t)| match_const_pattern(p, t, const_slots))
            }
            _ => false,
        },
        Ty::Tuple(es1) => match target {
            Ty::Tuple(es2) if es1.len() == es2.len() => es1
                .iter()
                .zip(es2.iter())
                .all(|(p, t)| match_impl_pattern(p, t, type_slots, const_slots)),
            _ => false,
        },
        Ty::Array(e1, n1) => match target {
            Ty::Array(e2, n2) => {
                match_impl_pattern(e1, e2, type_slots, const_slots)
                    && match_const_pattern(*n1, *n2, const_slots)
            }
            _ => false,
        },
        _ => pattern == target,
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
    pub expr_const_args: HashMap<ExprId, Vec<ConstVal>>,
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
    traits: Vec<(TraitId, ModuleId, &'a TraitDecl)>,
    impls: Vec<(ModuleId, &'a ImplDecl, Vec<FnId>, Vec<TheoremId>)>,
    fns: Vec<(FnId, ModuleId, &'a FnDecl)>,
    extern_fns: Vec<(ExternFnId, ModuleId, &'a ExternBlockDecl, &'a ExternFnDecl)>,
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
                let (type_params, const_params, param_order) =
                    extract_generic_params(&s.generics, interner, diags);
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
                    const_params,
                    param_order,
                    fields: Vec::new(),
                    inherent_methods: Vec::new(),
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
                let (type_params, const_params, param_order) =
                    extract_generic_params(&e.generics, interner, diags);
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
                    const_params,
                    param_order,
                    variants: Vec::new(),
                    inherent_methods: Vec::new(),
                    span: e.span,
                });
                collected.enums.push((id, cur_mod, e));
            }
            Item::Trait(tr) => {
                let id = TraitId(table.traits.len() as u32);
                if !tr.generics.is_empty() {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "generic parameters on `trait {}` are not supported in Phase 6B",
                                interner.resolve(tr.name)
                            ),
                            tr.span,
                        )
                        .with_code("E0222"),
                    );
                }
                register_in_mod(
                    table,
                    cur_mod,
                    tr.name,
                    DefId::Trait(id),
                    tr.vis,
                    tr.span,
                    interner,
                    diags,
                );
                table.traits.push(TraitDef {
                    id,
                    name: tr.name,
                    module: cur_mod,
                    vis: tr.vis,
                    methods: Vec::new(),
                    laws: Vec::new(),
                    span: tr.span,
                });
                collected.traits.push((id, cur_mod, tr));
            }
            Item::Impl(imp) => {
                // Allocate `FnId`s and `TheoremId`s in pre-order DFS matching
                // `Program::collect_fn_decls()` and `Program::collect_theorem_decls()`,
                // WITHOUT inserting methods or law proofs into `module.entries`.
                let mut method_fn_ids = Vec::with_capacity(imp.methods.len());
                for m in &imp.methods {
                    let id = FnId(table.fns.len() as u32);
                    table.fns.push(FnSig {
                        id,
                        name: m.name,
                        module: cur_mod,
                        vis: m.vis,
                        kind: m.kind,
                        is_unsafe: m.is_unsafe,
                        type_params: Vec::new(),
                        const_params: Vec::new(),
                        param_order: Vec::new(),
                        impl_owner: None,
                        receiver: m.receiver,
                        self_ty: None,
                        params: Vec::new(),
                        ret: Ty::Unit,
                        span: m.span,
                    });
                    method_fn_ids.push(id);
                }
                let mut proof_thm_ids = Vec::with_capacity(imp.proofs.len());
                for p in &imp.proofs {
                    let id = TheoremId(table.theorems.len() as u32);
                    table.theorems.push(TheoremSig {
                        id,
                        name: p.name,
                        module: cur_mod,
                        vis: p.vis,
                        type_params: Vec::new(),
                        const_params: Vec::new(),
                        param_order: Vec::new(),
                        self_ty: None,
                        params: Vec::new(),
                        span: p.span,
                    });
                    proof_thm_ids.push(id);
                }
                collected
                    .impls
                    .push((cur_mod, imp, method_fn_ids, proof_thm_ids));
            }
            Item::TypeAlias(ta) => {
                let id = TypeAliasId(table.type_aliases.len() as u32);
                let (type_params, const_params, param_order) =
                    extract_generic_params(&ta.generics, interner, diags);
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
                    const_params,
                    param_order,
                    ty: Ty::Error,
                    span: ta.span,
                });
                collected.aliases.push((id, cur_mod, ta));
            }
            Item::Fn(f) => {
                let id = FnId(table.fns.len() as u32);
                let (type_params, const_params, param_order) =
                    extract_generic_params(&f.generics, interner, diags);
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
                    const_params,
                    param_order,
                    impl_owner: None,
                    receiver: f.receiver,
                    self_ty: None,
                    params: Vec::new(),
                    ret: Ty::Unit,
                    span: f.span,
                });
                collected.fns.push((id, cur_mod, f));
            }
            Item::ExternBlock(eb) => {
                if eb.abi != "C" {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "unsupported `extern` ABI `\"{}\"` (only `\"C\"` is supported)",
                                eb.abi
                            ),
                            eb.abi_span,
                        )
                        .with_code("E0225"),
                    );
                }
                for f in &eb.fns {
                    let id = ExternFnId(table.extern_fns.len() as u32);
                    register_in_mod(
                        table,
                        cur_mod,
                        f.name,
                        DefId::ExternFn(id),
                        f.vis,
                        f.span,
                        interner,
                        diags,
                    );
                    table.extern_fns.push(ExternFnSig {
                        id,
                        name: f.name,
                        abi: eb.abi.clone(),
                        module: cur_mod,
                        vis: f.vis,
                        params: Vec::new(),
                        ret: Ty::Unit,
                        span: f.span,
                    });
                    collected.extern_fns.push((id, cur_mod, eb, f));
                }
            }
            Item::Theorem(t) => {
                let id = TheoremId(table.theorems.len() as u32);
                let (type_params, const_params, param_order) =
                    extract_generic_params(&t.generics, interner, diags);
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
                    const_params,
                    param_order,
                    self_ty: None,
                    params: Vec::new(),
                    span: t.span,
                });
                collected.theorems.push((id, cur_mod, t));
            }
            Item::Axiom(a) => {
                let id = AxiomId(table.axioms.len() as u32);
                let (type_params, const_params, param_order) =
                    extract_generic_params(&a.generics, interner, diags);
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
                    const_params,
                    param_order,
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

    // 1a2b. Resolve trait bounds on generic parameters of all top-level items.
    for &(aid, in_mod, ta) in &collected.aliases {
        let mut tps = table.type_aliases[aid.0 as usize].type_params.clone();
        resolve_trait_bounds_for_generics(&ta.generics, &mut tps, in_mod, &table, interner, diags);
        table.type_aliases[aid.0 as usize].type_params = tps;
    }
    for &(sid, in_mod, s) in &collected.structs {
        let mut tps = table.structs[sid.0 as usize].type_params.clone();
        resolve_trait_bounds_for_generics(&s.generics, &mut tps, in_mod, &table, interner, diags);
        table.structs[sid.0 as usize].type_params = tps;
    }
    for &(eid, in_mod, e) in &collected.enums {
        let mut tps = table.enums[eid.0 as usize].type_params.clone();
        resolve_trait_bounds_for_generics(&e.generics, &mut tps, in_mod, &table, interner, diags);
        table.enums[eid.0 as usize].type_params = tps;
    }
    for &(fid, in_mod, f) in &collected.fns {
        let mut tps = table.fns[fid.0 as usize].type_params.clone();
        resolve_trait_bounds_for_generics(&f.generics, &mut tps, in_mod, &table, interner, diags);
        table.fns[fid.0 as usize].type_params = tps;
    }
    for &(tid, in_mod, t) in &collected.theorems {
        let mut tps = table.theorems[tid.0 as usize].type_params.clone();
        resolve_trait_bounds_for_generics(&t.generics, &mut tps, in_mod, &table, interner, diags);
        table.theorems[tid.0 as usize].type_params = tps;
    }
    for &(aid, in_mod, a) in &collected.axioms {
        let mut tps = table.axioms[aid.0 as usize].type_params.clone();
        resolve_trait_bounds_for_generics(&a.generics, &mut tps, in_mod, &table, interner, diags);
        table.axioms[aid.0 as usize].type_params = tps;
    }

    // 1a3. Evaluate `const ...: usize` declarations with cycle detection (`E0202`)
    // BEFORE resolving type aliases & ADTs so `const CAP: usize = 8;` works in
    // `[u64; CAP]` and `RingBuffer<u64, CAP>`.
    table.const_usize_values = vec![None; collected.consts.len()];
    {
        let mut visiting_consts = vec![false; collected.consts.len()];
        let mut resolved_consts = vec![false; collected.consts.len()];
        for i in 0..collected.consts.len() {
            eval_const_decl_rec(
                i,
                &collected.consts,
                &mut visiting_consts,
                &mut resolved_consts,
                &mut table,
                sources,
                interner,
                diags,
            );
        }
    }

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
        let active_const_params = table.structs[sid.0 as usize].const_params.clone();
        let mut fields = Vec::with_capacity(sdecl.fields.len());
        for f in &sdecl.fields {
            let ty = resolve_type_expr(
                &f.ty,
                &table,
                in_mod,
                &active_params,
                &active_const_params,
                None,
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
        let active_const_params = table.enums[eid.0 as usize].const_params.clone();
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
                    &active_const_params,
                    None,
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

    // 1c4b. Lower `TraitDef` method & law signatures (`Self` = `Ty::Param { index: 0, .. }`).
    for &(tid, in_mod, tr) in &collected.traits {
        let self_sym = interner
            .lookup("Self")
            .or_else(|| interner.lookup("self"))
            .unwrap_or(tr.name);
        let self_ty = Ty::Param {
            index: 0,
            name: self_sym,
        };
        let mut seen_members: HashMap<Symbol, Span> = HashMap::new();
        let mut methods = Vec::with_capacity(tr.methods.len());
        let mut laws = Vec::with_capacity(tr.laws.len());

        for m in &tr.methods {
            if let Some(&prev) = seen_members.get(&m.name) {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "duplicate member `{}` in trait `{}`",
                            interner.resolve(m.name),
                            interner.resolve(tr.name)
                        ),
                        m.span,
                    )
                    .with_code("E0201")
                    .with_label(prev, "previous member declared here"),
                );
                continue;
            }
            seen_members.insert(m.name, m.span);

            if !m.generics.is_empty() {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "generic parameters on trait method `{}` are not supported in Phase 6B",
                            interner.resolve(m.name)
                        ),
                        m.span,
                    )
                    .with_code("E0222"),
                );
            }
            if m.kind == FnKind::Spec {
                for clause in &m.contracts {
                    if let ContractClause::Requires { span, .. }
                    | ContractClause::Ensures { span, .. } = clause
                    {
                        diags.push(
                            Diagnostic::error(
                                "`requires`/`ensures` clauses are not allowed on trait `spec fn`",
                                *span,
                            )
                            .with_code("E0222"),
                        );
                    }
                }
                if let Some(SelfReceiver::Ref {
                    is_mut: true,
                    span: rspan,
                    ..
                }) = m.receiver
                {
                    diags.push(
                        Diagnostic::error(
                            "`&mut self` receiver is not allowed on `spec fn`",
                            rspan,
                        )
                        .with_code("E0303"),
                    );
                }
            }

            let mut params = Vec::with_capacity(m.params.len());
            for p in &m.params {
                let ty = resolve_type_expr(
                    &p.ty,
                    &table,
                    in_mod,
                    &[],
                    &[],
                    Some(&self_ty),
                    false,
                    sources,
                    interner,
                    diags,
                );
                if m.kind != FnKind::Spec && !p.is_ghost && ty.contains_spec_only() {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "non-ghost parameter `{}` of runtime trait method cannot have erased spec type",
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
                    is_ghost: p.is_ghost || m.kind == FnKind::Spec,
                    is_mut: p.is_mut,
                    span: p.span,
                });
            }
            let ret = match &m.return_type {
                Some(rt) => {
                    let ty = resolve_type_expr(
                        rt,
                        &table,
                        in_mod,
                        &[],
                        &[],
                        Some(&self_ty),
                        false,
                        sources,
                        interner,
                        diags,
                    );
                    if m.kind != FnKind::Spec && ty.contains_spec_only() {
                        diags.push(
                            Diagnostic::error(
                                "runtime trait method cannot return an erased specification sort",
                                rt.span(),
                            )
                            .with_code("E0204"),
                        );
                    }
                    if m.kind != FnKind::Spec && ty.contains_mut_ref() {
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

            methods.push(TraitMethodSig {
                name: m.name,
                kind: m.kind,
                is_unsafe: m.is_unsafe,
                receiver: m.receiver,
                params,
                ret,
                span: m.span,
            });
        }

        for law in &tr.laws {
            if let Some(&prev) = seen_members.get(&law.name) {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "duplicate member `{}` in trait `{}`",
                            interner.resolve(law.name),
                            interner.resolve(tr.name)
                        ),
                        law.span,
                    )
                    .with_code("E0201")
                    .with_label(prev, "previous member declared here"),
                );
                continue;
            }
            seen_members.insert(law.name, law.span);

            if !law.generics.is_empty() {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "generic parameters on trait law `{}` are not supported in Phase 6B",
                            interner.resolve(law.name)
                        ),
                        law.span,
                    )
                    .with_code("E0222"),
                );
            }
            let params = law
                .params
                .iter()
                .map(|p| ParamSig {
                    name: p.name,
                    ty: resolve_type_expr(
                        &p.ty,
                        &table,
                        in_mod,
                        &[],
                        &[],
                        Some(&self_ty),
                        false,
                        sources,
                        interner,
                        diags,
                    ),
                    is_ghost: true,
                    is_mut: false,
                    span: p.span,
                })
                .collect();
            laws.push(TraitLawSig {
                name: law.name,
                params,
                span: law.span,
            });
        }

        table.traits[tid.0 as usize].methods = methods;
        table.traits[tid.0 as usize].laws = laws;
    }

    // 1c6. Resolve inherent `impl` blocks and trait `impl Trait for Type` blocks.
    let mut inherent_impl_targets: Vec<(Ty, Vec<TypeParamDef>, Span)> = Vec::new();
    let mut impl_fn_ids_for_bounds: Vec<FnId> = Vec::new();
    let mut impl_thm_ids_for_bounds: Vec<TheoremId> = Vec::new();

    for (in_mod, imp, method_fn_ids, proof_thm_ids) in &collected.impls {
        let in_mod = *in_mod;
        let (mut impl_tps, impl_cps, impl_order) =
            extract_generic_params(&imp.generics, interner, diags);
        resolve_trait_bounds_for_generics(
            &imp.generics,
            &mut impl_tps,
            in_mod,
            &table,
            interner,
            diags,
        );
        let impl_target_ty = resolve_type_expr(
            &imp.target_ty,
            &table,
            in_mod,
            &impl_tps,
            &impl_cps,
            None,
            false,
            sources,
            interner,
            diags,
        );

        if let Some(trait_ref) = &imp.trait_ref {
            // ── Trait `impl<...> TraitRef for TargetTy` ──
            let resolved_trait_id = resolve_trait_ref(trait_ref, &table, in_mod, interner, diags);

            // Coherence & target rules (`E0220`).
            let mut target_ok = resolved_trait_id.is_some();
            if impl_target_ty == Ty::Error {
                target_ok = false;
            } else if matches!(impl_target_ty, Ty::Param { .. }) {
                diags.push(
                    Diagnostic::error(
                        "blanket trait implementation `impl<T> Trait for T` is not supported",
                        imp.target_ty.span(),
                    )
                    .with_code("E0220"),
                );
                target_ok = false;
            } else if !is_supported_trait_impl_target(&impl_target_ty) {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "unsupported target type `{}` for trait implementation",
                            impl_target_ty.display_with(
                                &|sid| table.struct_display_name(sid, interner),
                                &|eid| table.enum_display_name(eid, interner),
                                &|sym| interner.resolve(sym).to_string(),
                            )
                        ),
                        imp.target_ty.span(),
                    )
                    .with_code("E0220"),
                );
                target_ok = false;
            }

            if target_ok {
                // Every generic parameter on `impl<...>` must be constrained by `target_ty`.
                let mut used_tp = vec![false; impl_tps.len()];
                let mut used_cp = vec![false; impl_cps.len()];
                collect_used_params_in_ty(&impl_target_ty, &mut used_tp, &mut used_cp);
                for (i, tp) in impl_tps.iter().enumerate() {
                    if !used_tp[i] {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "type parameter `{}` is not constrained by the trait `impl` target type",
                                    interner.resolve(tp.name)
                                ),
                                tp.span,
                            )
                            .with_code("E0220"),
                        );
                        target_ok = false;
                    }
                }
                for (i, cp) in impl_cps.iter().enumerate() {
                    if !used_cp[i] {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "const parameter `{}` is not constrained by the trait `impl` target type",
                                    interner.resolve(cp.name)
                                ),
                                cp.span,
                            )
                            .with_code("E0220"),
                        );
                        target_ok = false;
                    }
                }
            }

            // Orphan rule (`E0220`): user code outside `core` cannot implement a `core` trait
            // for primitive types or `core` ADTs.
            if let Some(tid) = resolved_trait_id
                && target_ok
                && !is_in_core_mod(&table, in_mod, interner)
                && is_in_core_mod(&table, table.traits[tid.0 as usize].module, interner)
                && is_orphan_target_for_core_trait(&impl_target_ty, &table, interner)
            {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "orphan rule violation: cannot implement `core` trait `{}` for foreign or primitive type `{}` outside `core`",
                            table.trait_display_name(tid, interner),
                            impl_target_ty.display_with(
                                &|sid| table.struct_display_name(sid, interner),
                                &|eid| table.enum_display_name(eid, interner),
                                &|sym| interner.resolve(sym).to_string(),
                            )
                        ),
                        imp.span,
                    )
                    .with_code("E0220"),
                );
                target_ok = false;
            }

            // Overlap check via structural unification (`E0220`).
            let mut overlaps = false;
            if let Some(tid) = resolved_trait_id
                && target_ok
            {
                for prev in &table.trait_impls {
                    if prev.trait_id == tid && types_overlap(&prev.target_ty, &impl_target_ty) {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "conflicting implementations of trait `{}` for type `{}`",
                                    table.trait_display_name(tid, interner),
                                    impl_target_ty.display_with(
                                        &|sid| table.struct_display_name(sid, interner),
                                        &|eid| table.enum_display_name(eid, interner),
                                        &|sym| interner.resolve(sym).to_string(),
                                    )
                                ),
                                imp.span,
                            )
                            .with_code("E0220")
                            .with_label(prev.span, "conflicting implementation here"),
                        );
                        overlaps = true;
                        break;
                    }
                }
            }

            let trait_def_opt = resolved_trait_id.map(|tid| table.traits[tid.0 as usize].clone());
            let mut impl_methods: Vec<Option<FnId>> = trait_def_opt
                .as_ref()
                .map(|td| vec![None; td.methods.len()])
                .unwrap_or_default();
            let mut impl_law_proofs: Vec<Option<TheoremId>> = trait_def_opt
                .as_ref()
                .map(|td| vec![None; td.laws.len()])
                .unwrap_or_default();

            let self_ty_opt = if impl_target_ty != Ty::Error {
                Some(impl_target_ty.clone())
            } else {
                None
            };

            for (m, &fid) in imp.methods.iter().zip(method_fn_ids.iter()) {
                let fn_idx = fid.0 as usize;
                impl_fn_ids_for_bounds.push(fid);
                if !m.generics.is_empty() {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "generic parameters on trait `impl` method `{}` are not supported in Phase 6B",
                                interner.resolve(m.name)
                            ),
                            m.span,
                        )
                        .with_code("E0222"),
                    );
                }

                // Forbid `requires` clauses on trait-impl methods.
                for clause in &m.contracts {
                    if let ContractClause::Requires { span: rspan, .. } = clause {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "trait implementation method `{}` cannot declare a `requires` clause; preconditions are inherited from the trait",
                                    interner.resolve(m.name)
                                ),
                                *rspan,
                            )
                            .with_code("E0222"),
                        );
                    }
                }

                if m.kind == FnKind::Spec
                    && let Some(SelfReceiver::Ref {
                        is_mut: true,
                        span: rspan,
                        ..
                    }) = m.receiver
                {
                    diags.push(
                        Diagnostic::error(
                            "`&mut self` receiver is not allowed on `spec fn`",
                            rspan,
                        )
                        .with_code("E0303"),
                    );
                }

                let mut params = Vec::with_capacity(m.params.len());
                for p in &m.params {
                    let ty = resolve_type_expr(
                        &p.ty,
                        &table,
                        in_mod,
                        &impl_tps,
                        &impl_cps,
                        self_ty_opt.as_ref(),
                        false,
                        sources,
                        interner,
                        diags,
                    );
                    if m.kind != FnKind::Spec && !p.is_ghost && ty.contains_spec_only() {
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
                        is_ghost: p.is_ghost || m.kind == FnKind::Spec,
                        is_mut: p.is_mut,
                        span: p.span,
                    });
                }
                let ret = match &m.return_type {
                    Some(rt) => {
                        let ty = resolve_type_expr(
                            rt,
                            &table,
                            in_mod,
                            &impl_tps,
                            &impl_cps,
                            self_ty_opt.as_ref(),
                            false,
                            sources,
                            interner,
                            diags,
                        );
                        if m.kind != FnKind::Spec && ty.contains_spec_only() {
                            diags.push(
                                Diagnostic::error(
                                    "runtime function cannot return an erased specification sort",
                                    rt.span(),
                                )
                                .with_code("E0204"),
                            );
                        }
                        if m.kind != FnKind::Spec && ty.contains_mut_ref() {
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

                table.fns[fn_idx].type_params = impl_tps.clone();
                table.fns[fn_idx].const_params = impl_cps.clone();
                table.fns[fn_idx].param_order = impl_order.clone();
                table.fns[fn_idx].impl_owner = None;
                table.fns[fn_idx].self_ty = self_ty_opt.clone();
                table.fns[fn_idx].params = params.clone();
                table.fns[fn_idx].ret = ret.clone();

                // Conformance checks against `TraitDef::methods`.
                if let Some(tdef) = &trait_def_opt {
                    let trait_name = table.trait_display_name(tdef.id, interner);
                    let m_name = interner.resolve(m.name);
                    if let Some((midx, tm)) = tdef
                        .methods
                        .iter()
                        .enumerate()
                        .find(|(_, tm)| tm.name == m.name)
                    {
                        if let Some(prev_fid) = impl_methods[midx] {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "duplicate implementation of method `{m_name}` in `impl {trait_name}`"
                                    ),
                                    m.span,
                                )
                                .with_code("E0201")
                                .with_label(
                                    table.fns[prev_fid.0 as usize].span,
                                    "previous method implementation here",
                                ),
                            );
                        } else {
                            impl_methods[midx] = Some(fid);
                            check_trait_method_conformance(
                                tm,
                                m,
                                &params,
                                &ret,
                                &impl_target_ty,
                                &trait_name,
                                &table,
                                interner,
                                diags,
                            );
                        }
                    } else {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "method `{m_name}` is not a member of trait `{trait_name}`"
                                ),
                                m.span,
                            )
                            .with_code("E0222"),
                        );
                    }
                }
            }

            // Completeness check (`E0221`): every required trait method must be implemented.
            if let Some(tdef) = &trait_def_opt {
                let trait_name = table.trait_display_name(tdef.id, interner);
                let target_str = impl_target_ty.display_with(
                    &|sid| table.struct_display_name(sid, interner),
                    &|eid| table.enum_display_name(eid, interner),
                    &|sym| interner.resolve(sym).to_string(),
                );
                for (midx, slot) in impl_methods.iter().enumerate() {
                    if slot.is_none() {
                        let tm = &tdef.methods[midx];
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "missing trait item `{}` in implementation of `{trait_name}` for `{target_str}`",
                                    interner.resolve(tm.name)
                                ),
                                imp.span,
                            )
                            .with_code("E0221")
                            .with_label(tm.span, "required item declared here"),
                        );
                    }
                }
            }

            // Optional explicit law proofs inside trait `impl`.
            for (proof, &thid) in imp.proofs.iter().zip(proof_thm_ids.iter()) {
                let thm_idx = thid.0 as usize;
                impl_thm_ids_for_bounds.push(thid);
                if !proof.generics.is_empty() {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "generic parameters on trait law proof `{}` are not supported in Phase 6B",
                                interner.resolve(proof.name)
                            ),
                            proof.span,
                        )
                        .with_code("E0222"),
                    );
                }
                let params: Vec<ParamSig> = proof
                    .params
                    .iter()
                    .map(|p| ParamSig {
                        name: p.name,
                        ty: resolve_type_expr(
                            &p.ty,
                            &table,
                            in_mod,
                            &impl_tps,
                            &impl_cps,
                            self_ty_opt.as_ref(),
                            false,
                            sources,
                            interner,
                            diags,
                        ),
                        is_ghost: true,
                        is_mut: false,
                        span: p.span,
                    })
                    .collect();

                table.theorems[thm_idx].type_params = impl_tps.clone();
                table.theorems[thm_idx].const_params = impl_cps.clone();
                table.theorems[thm_idx].param_order = impl_order.clone();
                table.theorems[thm_idx].self_ty = self_ty_opt.clone();
                table.theorems[thm_idx].params = params.clone();

                if let Some(tdef) = &trait_def_opt {
                    let trait_name = table.trait_display_name(tdef.id, interner);
                    let p_name = interner.resolve(proof.name);
                    if let Some((lidx, law)) = tdef
                        .laws
                        .iter()
                        .enumerate()
                        .find(|(_, l)| l.name == proof.name)
                    {
                        if let Some(prev_thid) = impl_law_proofs[lidx] {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "duplicate proof for law `{p_name}` in `impl {trait_name}`"
                                    ),
                                    proof.span,
                                )
                                .with_code("E0201")
                                .with_label(
                                    table.theorems[prev_thid.0 as usize].span,
                                    "previous law proof here",
                                ),
                            );
                        } else {
                            impl_law_proofs[lidx] = Some(thid);
                            if params.len() != law.params.len() {
                                diags.push(
                                    Diagnostic::error(
                                        format!(
                                            "law proof `{p_name}` has {} parameter(s), but trait `{trait_name}` law declares {}",
                                            params.len(),
                                            law.params.len()
                                        ),
                                        proof.span,
                                    )
                                    .with_code("E0222")
                                    .with_label(law.span, "trait law declared here"),
                                );
                            } else if impl_target_ty != Ty::Error {
                                let subst_self = [impl_target_ty.clone()];
                                for (actual_p, expected_p) in params.iter().zip(law.params.iter()) {
                                    let exp_ty = expected_p.ty.subst(&subst_self, &[]);
                                    if actual_p.ty != Ty::Error
                                        && exp_ty != Ty::Error
                                        && normalize_spec_views(&actual_p.ty)
                                            != normalize_spec_views(&exp_ty)
                                    {
                                        diags.push(
                                            Diagnostic::error(
                                                format!(
                                                    "parameter `{}` of law proof `{p_name}` has type `{}`, expected `{}`",
                                                    interner.resolve(actual_p.name),
                                                    actual_p.ty.display_with(
                                                        &|sid| table.struct_display_name(sid, interner),
                                                        &|eid| table.enum_display_name(eid, interner),
                                                        &|sym| interner.resolve(sym).to_string(),
                                                    ),
                                                    exp_ty.display_with(
                                                        &|sid| table.struct_display_name(sid, interner),
                                                        &|eid| table.enum_display_name(eid, interner),
                                                        &|sym| interner.resolve(sym).to_string(),
                                                    ),
                                                ),
                                                actual_p.span,
                                            )
                                            .with_code("E0222")
                                            .with_label(law.span, "trait law declared here"),
                                        );
                                    }
                                }
                            }
                        }
                    } else {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "theorem `{p_name}` does not match any law in trait `{trait_name}`"
                                ),
                                proof.span,
                            )
                            .with_code("E0222"),
                        );
                    }
                }
            }

            if let Some(tid) = resolved_trait_id
                && target_ok
                && !overlaps
            {
                let impl_id = TraitImplId(table.trait_impls.len() as u32);
                for (midx, opt_fid) in impl_methods.iter().enumerate() {
                    if let Some(fid) = opt_fid {
                        table.impl_method_info.insert(*fid, (impl_id, midx as u32));
                    }
                }
                table.trait_impls.push(TraitImplDef {
                    id: impl_id,
                    trait_id: tid,
                    module: in_mod,
                    type_params: impl_tps,
                    const_params: impl_cps,
                    param_order: impl_order,
                    target_ty: impl_target_ty,
                    methods: impl_methods,
                    law_proofs: impl_law_proofs,
                    span: imp.span,
                });
            }
            continue;
        }

        // ── Inherent `impl<...> TargetTy` ──
        let owner = match &impl_target_ty {
            Ty::Struct(sid, _, _) => Some(AdtOwner::Struct(*sid)),
            Ty::Enum(eid, _, _) => Some(AdtOwner::Enum(*eid)),
            Ty::Error => None,
            _ => {
                diags.push(
                    Diagnostic::error(
                        "inherent `impl` target must be a `struct` or `enum`",
                        imp.target_ty.span(),
                    )
                    .with_code("E0206"),
                );
                None
            }
        };

        if owner.is_some() {
            inherent_impl_targets.push((
                impl_target_ty.clone(),
                impl_tps.clone(),
                imp.target_ty.span(),
            ));
            // Every generic parameter declared on `impl<...>` must be constrained by `target_ty`.
            let mut used_tp = vec![false; impl_tps.len()];
            let mut used_cp = vec![false; impl_cps.len()];
            collect_used_params_in_ty(&impl_target_ty, &mut used_tp, &mut used_cp);
            for (i, tp) in impl_tps.iter().enumerate() {
                if !used_tp[i] {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "type parameter `{}` is not constrained by the `impl` target type",
                                interner.resolve(tp.name)
                            ),
                            tp.span,
                        )
                        .with_code("E0207"),
                    );
                }
            }
            for (i, cp) in impl_cps.iter().enumerate() {
                if !used_cp[i] {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "const parameter `{}` is not constrained by the `impl` target type",
                                interner.resolve(cp.name)
                            ),
                            cp.span,
                        )
                        .with_code("E0207"),
                    );
                }
            }
        }

        for (m, &fid) in imp.methods.iter().zip(method_fn_ids.iter()) {
            let fn_idx = fid.0 as usize;
            impl_fn_ids_for_bounds.push(fid);
            let (mut m_tps, m_cps, m_order) = extract_generic_params(&m.generics, interner, diags);
            resolve_trait_bounds_for_generics(
                &m.generics,
                &mut m_tps,
                in_mod,
                &table,
                interner,
                diags,
            );

            // Reject method generic params that shadow an `impl` generic param.
            for tp in &m_tps {
                if let Some(prev) = impl_tps
                    .iter()
                    .find(|p| p.name == tp.name)
                    .map(|p| p.span)
                    .or_else(|| impl_cps.iter().find(|p| p.name == tp.name).map(|p| p.span))
                {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "generic parameter `{}` shadows parameter from enclosing `impl` block",
                                interner.resolve(tp.name)
                            ),
                            tp.span,
                        )
                        .with_code("E0201")
                        .with_label(prev, "enclosing `impl` parameter declared here"),
                    );
                }
            }
            for cp in &m_cps {
                if let Some(prev) = impl_tps
                    .iter()
                    .find(|p| p.name == cp.name)
                    .map(|p| p.span)
                    .or_else(|| impl_cps.iter().find(|p| p.name == cp.name).map(|p| p.span))
                {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "generic parameter `{}` shadows parameter from enclosing `impl` block",
                                interner.resolve(cp.name)
                            ),
                            cp.span,
                        )
                        .with_code("E0201")
                        .with_label(prev, "enclosing `impl` parameter declared here"),
                    );
                }
            }

            let impl_tp_count = impl_tps.len();
            let impl_cp_count = impl_cps.len();
            let mut combined_tps = impl_tps.clone();
            combined_tps.extend(m_tps);
            let mut combined_cps = impl_cps.clone();
            combined_cps.extend(m_cps);
            let mut combined_order = impl_order.clone();
            for kind in m_order {
                match kind {
                    GenericParamKind::Type(i) => {
                        combined_order.push(GenericParamKind::Type(impl_tp_count as u32 + i));
                    }
                    GenericParamKind::Const(j) => {
                        combined_order.push(GenericParamKind::Const(impl_cp_count as u32 + j));
                    }
                }
            }

            // Reject `&mut self` receiver on `spec fn`.
            if m.kind == FnKind::Spec
                && let Some(SelfReceiver::Ref {
                    is_mut: true,
                    span: rspan,
                    ..
                }) = m.receiver
            {
                diags.push(
                    Diagnostic::error("`&mut self` receiver is not allowed on `spec fn`", rspan)
                        .with_code("E0303"),
                );
            }

            let self_ty_ref = if owner.is_some() {
                Some(&impl_target_ty)
            } else {
                None
            };
            let mut params = Vec::with_capacity(m.params.len());
            for p in &m.params {
                let ty = resolve_type_expr(
                    &p.ty,
                    &table,
                    in_mod,
                    &combined_tps,
                    &combined_cps,
                    self_ty_ref,
                    false,
                    sources,
                    interner,
                    diags,
                );
                if m.kind != FnKind::Spec && !p.is_ghost && ty.contains_spec_only() {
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
            let ret = match &m.return_type {
                Some(rt) => {
                    let ty = resolve_type_expr(
                        rt,
                        &table,
                        in_mod,
                        &combined_tps,
                        &combined_cps,
                        self_ty_ref,
                        false,
                        sources,
                        interner,
                        diags,
                    );
                    if m.kind != FnKind::Spec && ty.contains_spec_only() {
                        diags.push(
                            Diagnostic::error(
                                "runtime function cannot return an erased specification sort",
                                rt.span(),
                            )
                            .with_code("E0204"),
                        );
                    }
                    if m.kind != FnKind::Spec && ty.contains_mut_ref() {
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

            table.fns[fn_idx].type_params = combined_tps;
            table.fns[fn_idx].const_params = combined_cps;
            table.fns[fn_idx].param_order = combined_order;
            table.fns[fn_idx].impl_owner = owner;
            table.fns[fn_idx].self_ty = self_ty_ref.cloned();
            table.fns[fn_idx].params = params;
            table.fns[fn_idx].ret = ret;

            if let Some(own) = owner {
                let mut is_dup = false;
                match own {
                    AdtOwner::Struct(sid) => {
                        let sdef = &table.structs[sid.0 as usize];
                        if let Some(prev) =
                            sdef.inherent_methods.iter().find(|im| im.name == m.name)
                        {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "duplicate inherent method `{}` on struct `{}`",
                                        interner.resolve(m.name),
                                        interner.resolve(sdef.name)
                                    ),
                                    m.span,
                                )
                                .with_code("E0201")
                                .with_label(prev.span, "previous method definition here"),
                            );
                            is_dup = true;
                        }
                    }
                    AdtOwner::Enum(eid) => {
                        let edef = &table.enums[eid.0 as usize];
                        if let Some(v) = edef.variants.iter().find(|v| v.name == m.name) {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "method `{}` collides with variant of enum `{}`",
                                        interner.resolve(m.name),
                                        interner.resolve(edef.name)
                                    ),
                                    m.span,
                                )
                                .with_code("E0201")
                                .with_label(v.span, "enum variant declared here"),
                            );
                            is_dup = true;
                        } else if let Some(prev) =
                            edef.inherent_methods.iter().find(|im| im.name == m.name)
                        {
                            diags.push(
                                Diagnostic::error(
                                    format!(
                                        "duplicate inherent method `{}` on enum `{}`",
                                        interner.resolve(m.name),
                                        interner.resolve(edef.name)
                                    ),
                                    m.span,
                                )
                                .with_code("E0201")
                                .with_label(prev.span, "previous method definition here"),
                            );
                            is_dup = true;
                        }
                    }
                }
                if !is_dup {
                    let entry = InherentMethod {
                        name: m.name,
                        fn_id: fid,
                        vis: m.vis,
                        impl_module: in_mod,
                        receiver: m.receiver,
                        impl_target_ty: impl_target_ty.clone(),
                        impl_type_param_count: impl_tp_count,
                        impl_const_param_count: impl_cp_count,
                        span: m.span,
                    };
                    match own {
                        AdtOwner::Struct(sid) => {
                            table.structs[sid.0 as usize].inherent_methods.push(entry);
                        }
                        AdtOwner::Enum(eid) => {
                            table.enums[eid.0 as usize].inherent_methods.push(entry);
                        }
                    }
                }
            }
        }
    }

    // 1c7. Validate `: Copy` (`E0401`) AND trait bounds (`E0405`) on generic type arguments
    // across aliases, structs, enums, traits, and `impl` blocks now that all trait `impl`s are registered.
    for ta in &table.type_aliases {
        check_ty_bounds(&ta.ty, &table, &ta.type_params, ta.span, interner, diags);
    }
    for s in &table.structs {
        for f in &s.fields {
            check_ty_bounds(&f.ty, &table, &s.type_params, f.span, interner, diags);
        }
    }
    for e in &table.enums {
        for v in &e.variants {
            for fty in &v.fields {
                check_ty_bounds(fty, &table, &e.type_params, v.span, interner, diags);
            }
        }
    }
    for tr in &table.traits {
        let self_sym = interner
            .lookup("Self")
            .or_else(|| interner.lookup("self"))
            .unwrap_or(tr.name);
        let self_params = [TypeParamDef {
            name: self_sym,
            is_copy: false,
            bounds: vec![tr.id],
            span: tr.span,
        }];
        for m in &tr.methods {
            for p in &m.params {
                check_ty_bounds(&p.ty, &table, &self_params, p.span, interner, diags);
            }
            check_ty_bounds(&m.ret, &table, &self_params, m.span, interner, diags);
        }
        for l in &tr.laws {
            for p in &l.params {
                check_ty_bounds(&p.ty, &table, &self_params, p.span, interner, diags);
            }
        }
    }
    for (target_ty, tps, sp) in &inherent_impl_targets {
        check_ty_bounds(target_ty, &table, tps, *sp, interner, diags);
    }
    for imp in &table.trait_impls {
        check_ty_bounds(
            &imp.target_ty,
            &table,
            &imp.type_params,
            imp.span,
            interner,
            diags,
        );
    }
    for fid in impl_fn_ids_for_bounds {
        let f = &table.fns[fid.0 as usize];
        for p in &f.params {
            check_ty_bounds(&p.ty, &table, &f.type_params, p.span, interner, diags);
        }
        check_ty_bounds(&f.ret, &table, &f.type_params, f.span, interner, diags);
    }
    for thid in impl_thm_ids_for_bounds {
        let t = &table.theorems[thid.0 as usize];
        for p in &t.params {
            check_ty_bounds(&p.ty, &table, &t.type_params, p.span, interner, diags);
        }
    }

    // 1d. Resolve fn, theorem, axiom, and const signatures in their owning modules.
    for &(fid, in_mod, f) in &collected.fns {
        let fn_idx = fid.0 as usize;
        let active_params = table.fns[fn_idx].type_params.clone();
        let active_const_params = table.fns[fn_idx].const_params.clone();
        let mut params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let ty = resolve_type_expr(
                &p.ty,
                &table,
                in_mod,
                &active_params,
                &active_const_params,
                None,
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
                    &active_const_params,
                    None,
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

    for &(efid, in_mod, _eb, f) in &collected.extern_fns {
        let ef_idx = efid.0 as usize;
        for gp in &f.generics {
            match gp {
                GenericParam::Lifetime { .. } => {}
                GenericParam::Type { name, span, .. } => {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "`extern \"C\"` function `{}` cannot have generic type parameter `{}`",
                                interner.resolve(f.name),
                                interner.resolve(*name)
                            ),
                            *span,
                        )
                        .with_code("E0225"),
                    );
                }
                GenericParam::Const { name, span, .. } => {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "`extern \"C\"` function `{}` cannot have const generic parameter `{}`",
                                interner.resolve(f.name),
                                interner.resolve(*name)
                            ),
                            *span,
                        )
                        .with_code("E0225"),
                    );
                }
            }
        }

        let mut params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            if p.is_ghost {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "`extern \"C\"` function `{}` cannot have `ghost` parameter `{}`",
                            interner.resolve(f.name),
                            interner.resolve(p.name)
                        ),
                        p.span,
                    )
                    .with_code("E0225"),
                );
            }
            let ty = resolve_type_expr(
                &p.ty,
                &table,
                in_mod,
                &[],
                &[],
                None,
                true,
                sources,
                interner,
                diags,
            );
            if ty.contains_spec_only() {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "parameter `{}` of `extern \"C\"` function cannot have erased spec type",
                            interner.resolve(p.name)
                        ),
                        p.ty.span(),
                    )
                    .with_code("E0204"),
                );
            }
            if contains_non_c_abi_fat_type(&ty) {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "parameter `{}` of `extern \"C\"` function uses non-C-ABI fat slice or `str` type `{}`",
                            interner.resolve(p.name),
                            ty.display_with(
                                &|sid| table.struct_display_name(sid, interner),
                                &|eid| table.enum_display_name(eid, interner),
                                &|sym| interner.resolve(sym).to_string(),
                            )
                        ),
                        p.ty.span(),
                    )
                    .with_code("E0225")
                    .with_note("pass a raw pointer via `.as_ptr()` / `.as_mut_ptr()` alongside an explicit `usize` length instead"),
                );
            }
            check_ty_bounds(&ty, &table, &[], p.span, interner, diags);
            params.push(ParamSig {
                name: p.name,
                ty,
                is_ghost: false,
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
                    &[],
                    &[],
                    None,
                    true,
                    sources,
                    interner,
                    diags,
                );
                if ty.contains_spec_only() {
                    diags.push(
                        Diagnostic::error(
                            "`extern \"C\"` function cannot return an erased specification sort",
                            rt.span(),
                        )
                        .with_code("E0204"),
                    );
                }
                if ty.contains_mut_ref() {
                    diags.push(
                        Diagnostic::error(
                            "returning `&mut` references is not supported in Sigillum v0",
                            rt.span(),
                        )
                        .with_code("E0205"),
                    );
                }
                if contains_non_c_abi_fat_type(&ty) {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "`extern \"C\"` function cannot return non-C-ABI fat slice or `str` type `{}`",
                                ty.display_with(
                                    &|sid| table.struct_display_name(sid, interner),
                                    &|eid| table.enum_display_name(eid, interner),
                                    &|sym| interner.resolve(sym).to_string(),
                                )
                            ),
                            rt.span(),
                        )
                        .with_code("E0225")
                        .with_note("return a raw pointer (`*const T` / `*mut T`) and pass length separately using `.as_ptr()` + `usize`"),
                    );
                }
                check_ty_bounds(&ty, &table, &[], rt.span(), interner, diags);
                ty
            }
            None => Ty::Unit,
        };
        table.extern_fns[ef_idx].params = params;
        table.extern_fns[ef_idx].ret = ret;
    }

    // Reject conflicting cross-module `extern "C"` signatures for the same C symbol name (`E0225`).
    {
        let mut seen_c_symbols: HashMap<Symbol, usize> = HashMap::new();
        for (idx, cur) in table.extern_fns.iter().enumerate() {
            if cur.abi != "C"
                || cur.ret == Ty::Error
                || cur.params.iter().any(|p| p.ty == Ty::Error)
            {
                continue;
            }
            if let Some(&prev_idx) = seen_c_symbols.get(&cur.name) {
                let prev = &table.extern_fns[prev_idx];
                if prev.module != cur.module {
                    let same_sig = prev.params.len() == cur.params.len()
                        && prev
                            .params
                            .iter()
                            .zip(cur.params.iter())
                            .all(|(a, b)| a.ty == b.ty)
                        && prev.ret == cur.ret;
                    if !same_sig {
                        diags.push(
                            Diagnostic::error(
                                format!(
                                    "conflicting `extern \"C\"` declarations for symbol `{}`",
                                    interner.resolve(cur.name)
                                ),
                                cur.span,
                            )
                            .with_code("E0225")
                            .with_label(prev.span, "previous `extern \"C\"` declaration here"),
                        );
                    }
                }
            } else {
                seen_c_symbols.insert(cur.name, idx);
            }
        }
    }

    for &(tid, in_mod, t) in &collected.theorems {
        let thm_idx = tid.0 as usize;
        let active_params = table.theorems[thm_idx].type_params.clone();
        let active_const_params = table.theorems[thm_idx].const_params.clone();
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
                    &active_const_params,
                    None,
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
        let active_const_params = table.axioms[ax_idx].const_params.clone();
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
                    &active_const_params,
                    None,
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
        let ty = resolve_type_expr(
            &c.ty,
            &table,
            in_mod,
            &[],
            &[],
            None,
            true,
            sources,
            interner,
            diags,
        );
        table.consts[cid.0 as usize].ty = ty.clone();
        if ty == Ty::usize() && table.const_usize_values[cid.0 as usize].is_none() {
            table.const_usize_values[cid.0 as usize] =
                peek_const_usize(&c.value, &table, in_mod, &[], sources).and_then(ConstVal::as_u64);
        }
    }

    table
}

fn contains_non_c_abi_fat_type(ty: &Ty) -> bool {
    match ty {
        Ty::Slice(_) | Ty::Str => true,
        Ty::Ref { inner, .. } | Ty::RawPtr { inner, .. } | Ty::Array(inner, _) => {
            contains_non_c_abi_fat_type(inner)
        }
        Ty::Tuple(elems) => elems.iter().any(contains_non_c_abi_fat_type),
        _ => false,
    }
}

fn collect_used_params_in_ty(ty: &Ty, used_tp: &mut [bool], used_cp: &mut [bool]) {
    match ty {
        Ty::Param { index, .. } => {
            if let Some(slot) = used_tp.get_mut(*index as usize) {
                *slot = true;
            }
        }
        Ty::Array(e, n) => {
            collect_used_params_in_ty(e, used_tp, used_cp);
            if let ConstVal::Param { index, .. } = n
                && let Some(slot) = used_cp.get_mut(*index as usize)
            {
                *slot = true;
            }
        }
        Ty::Seq(e) | Ty::Slice(e) | Ty::Ref { inner: e, .. } | Ty::RawPtr { inner: e, .. } => {
            collect_used_params_in_ty(e, used_tp, used_cp);
        }
        Ty::Tuple(elems) => {
            for e in elems {
                collect_used_params_in_ty(e, used_tp, used_cp);
            }
        }
        Ty::Struct(_, targs, cargs)
        | Ty::StructView(_, targs, cargs)
        | Ty::Enum(_, targs, cargs)
        | Ty::EnumView(_, targs, cargs) => {
            for t in targs {
                collect_used_params_in_ty(t, used_tp, used_cp);
            }
            for c in cargs {
                if let ConstVal::Param { index, .. } = c
                    && let Some(slot) = used_cp.get_mut(*index as usize)
                {
                    *slot = true;
                }
            }
        }
        _ => {}
    }
}

fn collect_const_refs_in_expr(
    expr: &Expr,
    from_mod: ModuleId,
    table: &SymbolTable,
    out: &mut Vec<usize>,
) {
    match expr {
        Expr::Path { segments, .. } => {
            if let Some(ResolvedPath::Item {
                def: DefId::Const(cid),
                ..
            }) = table.peek_path_in_mod(segments, from_mod)
            {
                let idx = cid.0 as usize;
                if !out.contains(&idx) {
                    out.push(idx);
                }
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_const_refs_in_expr(lhs, from_mod, table, out);
            collect_const_refs_in_expr(rhs, from_mod, table, out);
        }
        Expr::Unary { operand, .. } => {
            collect_const_refs_in_expr(operand, from_mod, table, out);
        }
        Expr::Block { block, .. } => {
            if let Some(tail) = &block.tail {
                collect_const_refs_in_expr(tail, from_mod, table, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_const_decl_rec(
    idx: usize,
    const_asts: &[(ConstId, ModuleId, &ConstDecl)],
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
        let (_, _, decl) = const_asts[idx];
        diags.push(
            Diagnostic::error(
                format!(
                    "cyclic `const` definition `{}`",
                    interner.resolve(decl.name)
                ),
                decl.span,
            )
            .with_code("E0202"),
        );
        table.const_usize_values[idx] = None;
        resolved[idx] = true;
        return;
    }
    let (_, in_mod, decl) = const_asts[idx];
    // Evaluate `const` declarations annotated as `usize` early; other types resolve in Pass 1d.
    if !matches!(
        decl.ty,
        TypeExpr::Primitive {
            prim: PrimType::Usize,
            ..
        }
    ) {
        resolved[idx] = true;
        return;
    }
    visiting[idx] = true;
    table.consts[idx].ty = Ty::usize();

    let mut referenced = Vec::new();
    collect_const_refs_in_expr(&decl.value, in_mod, table, &mut referenced);
    for target_idx in referenced {
        eval_const_decl_rec(
            target_idx, const_asts, visiting, resolved, table, sources, interner, diags,
        );
    }

    if !resolved[idx] {
        table.const_usize_values[idx] =
            peek_const_usize(&decl.value, table, in_mod, &[], sources).and_then(ConstVal::as_u64);
        resolved[idx] = true;
    }
    visiting[idx] = false;
}

fn extract_generic_params(
    generics: &[GenericParam],
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> (Vec<TypeParamDef>, Vec<ConstParamDef>, Vec<GenericParamKind>) {
    let mut type_params = Vec::new();
    let mut const_params = Vec::new();
    let mut param_order = Vec::new();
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
                ..
            } => {
                if let Some(&prev) = seen.get(name) {
                    diags.push(
                        Diagnostic::error(
                            format!("duplicate generic parameter `{}`", interner.resolve(*name)),
                            *span,
                        )
                        .with_code("E0201")
                        .with_label(prev, "previous generic parameter declared here"),
                    );
                } else {
                    seen.insert(*name, *span);
                    let idx = type_params.len() as u32;
                    type_params.push(TypeParamDef {
                        name: *name,
                        is_copy: *is_copy,
                        bounds: Vec::new(),
                        span: *span,
                    });
                    param_order.push(GenericParamKind::Type(idx));
                }
            }
            GenericParam::Const { name, ty, span } => {
                if !matches!(
                    ty,
                    TypeExpr::Primitive {
                        prim: PrimType::Usize,
                        ..
                    }
                ) {
                    diags.push(
                        Diagnostic::error(
                            "const generic parameters must have type `usize` in Sigillum v0",
                            ty.span(),
                        )
                        .with_code("E0207"),
                    );
                }
                if let Some(&prev) = seen.get(name) {
                    diags.push(
                        Diagnostic::error(
                            format!("duplicate generic parameter `{}`", interner.resolve(*name)),
                            *span,
                        )
                        .with_code("E0201")
                        .with_label(prev, "previous generic parameter declared here"),
                    );
                } else {
                    seen.insert(*name, *span);
                    let idx = const_params.len() as u32;
                    const_params.push(ConstParamDef {
                        name: *name,
                        ty: Ty::usize(),
                        span: *span,
                    });
                    param_order.push(GenericParamKind::Const(idx));
                }
            }
        }
    }
    (type_params, const_params, param_order)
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
    let active_const_params = table.type_aliases[idx].const_params.clone();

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
        &active_const_params,
        None,
        false,
        sources,
        interner,
        diags,
    );
    table.type_aliases[idx].ty = ty;
    visiting[idx] = false;
    resolved[idx] = true;
}

/// Context-directed resolution of surface generic arguments (`<'a, u64, 8>`, `<T, N>`,
/// `<u64, CAP>`, `<u64, { 4 + 4 }>`) against a target item's `param_order`.
///
/// Bare identifiers/paths in const slots (which the parser produces as `GenericArg::Type(Path)`)
/// are evaluated via `eval_const_usize_path`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_generic_args_for(
    generics: &[GenericArg],
    param_order: &[GenericParamKind],
    type_param_count: usize,
    const_param_count: usize,
    item_name: &str,
    span: Span,
    table: &SymbolTable,
    from_mod: ModuleId,
    active_type_params: &[TypeParamDef],
    active_const_params: &[ConstParamDef],
    active_self_ty: Option<&Ty>,
    check_bounds: bool,
    sources: &dyn SourceProvider,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> (Vec<Ty>, Vec<ConstVal>, bool) {
    let non_lt: Vec<&GenericArg> = generics
        .iter()
        .filter(|ga| !matches!(ga, GenericArg::Lifetime { .. }))
        .collect();
    let mut type_args = vec![Ty::Error; type_param_count];
    let mut const_args = vec![ConstVal::Error; const_param_count];

    if non_lt.len() != param_order.len() {
        diags.push(
            Diagnostic::error(
                format!(
                    "`{item_name}` expects {} generic argument(s), found {}",
                    param_order.len(),
                    non_lt.len()
                ),
                span,
            )
            .with_code("E0310"),
        );
        return (type_args, const_args, false);
    }

    for (ga, &kind) in non_lt.iter().zip(param_order.iter()) {
        match (kind, ga) {
            (GenericParamKind::Type(t_idx), GenericArg::Type(ty_expr)) => {
                type_args[t_idx as usize] = resolve_type_expr(
                    ty_expr,
                    table,
                    from_mod,
                    active_type_params,
                    active_const_params,
                    active_self_ty,
                    check_bounds,
                    sources,
                    interner,
                    diags,
                );
            }
            (GenericParamKind::Type(t_idx), GenericArg::Const(expr)) => {
                diags.push(
                    Diagnostic::error(
                        "expected type argument, found const expression",
                        expr.span(),
                    )
                    .with_code("E0310"),
                );
                type_args[t_idx as usize] = Ty::Error;
            }
            (GenericParamKind::Const(c_idx), GenericArg::Const(expr)) => {
                const_args[c_idx as usize] = eval_const_usize(
                    expr,
                    table,
                    from_mod,
                    active_const_params,
                    sources,
                    interner,
                    diags,
                    expr.span(),
                );
            }
            (GenericParamKind::Const(c_idx), GenericArg::Type(ty_expr)) => {
                if let TypeExpr::Path {
                    segments,
                    generics: inner_gens,
                    span: path_sp,
                } = ty_expr
                    && inner_gens.is_empty()
                {
                    const_args[c_idx as usize] = eval_const_usize_path(
                        segments,
                        *path_sp,
                        table,
                        from_mod,
                        active_const_params,
                        interner,
                        diags,
                    );
                } else {
                    diags.push(
                        Diagnostic::error(
                            "expected const `usize` argument, found type",
                            ty_expr.span(),
                        )
                        .with_code("E0310"),
                    );
                    const_args[c_idx as usize] = ConstVal::Error;
                }
            }
            (_, GenericArg::Lifetime { .. }) => unreachable!(),
        }
    }

    (type_args, const_args, true)
}

/// Validate `: Copy` (`E0401`) AND trait bounds (`E0405`) on every `Ty::Struct` / `Ty::Enum`
/// application inside `ty`.
pub(crate) fn check_ty_bounds(
    ty: &Ty,
    table: &SymbolTable,
    active_params: &[TypeParamDef],
    span: Span,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    match ty {
        Ty::Struct(sid, args, _) => {
            let sdef = &table.structs[sid.0 as usize];
            let item_name = table.struct_display_name(*sid, interner);
            for (tp, arg) in sdef.type_params.iter().zip(args.iter()) {
                if *arg != Ty::Error {
                    check_single_type_arg_bounds(
                        tp,
                        arg,
                        &item_name,
                        table,
                        active_params,
                        span,
                        interner,
                        diags,
                    );
                }
                check_ty_bounds(arg, table, active_params, span, interner, diags);
            }
        }
        Ty::Enum(eid, args, _) => {
            let edef = &table.enums[eid.0 as usize];
            let item_name = table.enum_display_name(*eid, interner);
            for (tp, arg) in edef.type_params.iter().zip(args.iter()) {
                if *arg != Ty::Error {
                    check_single_type_arg_bounds(
                        tp,
                        arg,
                        &item_name,
                        table,
                        active_params,
                        span,
                        interner,
                        diags,
                    );
                }
                check_ty_bounds(arg, table, active_params, span, interner, diags);
            }
        }
        Ty::Seq(e)
        | Ty::Array(e, _)
        | Ty::Slice(e)
        | Ty::Ref { inner: e, .. }
        | Ty::RawPtr { inner: e, .. } => {
            check_ty_bounds(e, table, active_params, span, interner, diags);
        }
        Ty::Tuple(elems) | Ty::StructView(_, elems, _) | Ty::EnumView(_, elems, _) => {
            for e in elems {
                check_ty_bounds(e, table, active_params, span, interner, diags);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_single_type_arg_bounds(
    tp: &TypeParamDef,
    arg: &Ty,
    item_name: &str,
    table: &SymbolTable,
    active_params: &[TypeParamDef],
    span: Span,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    if tp.is_copy && !table.is_ty_copy(arg, active_params) {
        diags.push(
            Diagnostic::error(
                format!(
                    "type argument `{}` does not satisfy `: Copy` bound on type parameter `{}` of `{item_name}`",
                    arg.display_with(
                        &|id| table.struct_display_name(id, interner),
                        &|id| table.enum_display_name(id, interner),
                        &|sym| interner.resolve(sym).to_string(),
                    ),
                    interner.resolve(tp.name),
                ),
                span,
            )
            .with_code("E0401"),
        );
    }
    for &bound_tid in &tp.bounds {
        if table
            .resolve_trait_impl_in_bounds(arg, bound_tid, active_params)
            .is_none()
        {
            diags.push(
                Diagnostic::error(
                    format!(
                        "type argument `{}` does not satisfy trait bound `{}` on type parameter `{}` of `{item_name}`",
                        arg.display_with(
                            &|id| table.struct_display_name(id, interner),
                            &|id| table.enum_display_name(id, interner),
                            &|sym| interner.resolve(sym).to_string(),
                        ),
                        table.trait_display_name(bound_tid, interner),
                        interner.resolve(tp.name),
                    ),
                    span,
                )
                .with_code("E0405"),
            );
        }
    }
}

fn resolve_trait_bounds_for_generics(
    generics: &[GenericParam],
    type_params: &mut [TypeParamDef],
    in_mod: ModuleId,
    table: &SymbolTable,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    for gp in generics {
        let GenericParam::Type {
            name, bounds, span, ..
        } = gp
        else {
            continue;
        };
        let Some(tp) = type_params
            .iter_mut()
            .find(|tp| tp.name == *name && tp.span == *span)
        else {
            continue;
        };
        for bound in bounds {
            let Some(resolved) =
                table.resolve_path_in_mod(&bound.path, in_mod, bound.span, interner, diags)
            else {
                continue;
            };
            match resolved {
                ResolvedPath::Item {
                    def: DefId::Trait(tid),
                    ..
                } => {
                    if !tp.bounds.contains(&tid) {
                        tp.bounds.push(tid);
                    }
                }
                _ => {
                    let path_str = bound
                        .path
                        .iter()
                        .map(|s| interner.resolve(*s))
                        .collect::<Vec<_>>()
                        .join("::");
                    diags.push(
                        Diagnostic::error(format!("`{path_str}` is not a trait"), bound.span)
                            .with_code("E0206"),
                    );
                }
            }
        }
    }
}

fn resolve_trait_ref(
    trait_ref: &TypeExpr,
    table: &SymbolTable,
    in_mod: ModuleId,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> Option<TraitId> {
    let TypeExpr::Path {
        segments,
        generics,
        span,
    } = trait_ref
    else {
        diags.push(
            Diagnostic::error(
                "expected a trait name in `impl Trait for Type`",
                trait_ref.span(),
            )
            .with_code("E0206"),
        );
        return None;
    };
    if !generics.is_empty() {
        diags.push(
            Diagnostic::error(
                "generic arguments on trait references are not supported in Phase 6B",
                *span,
            )
            .with_code("E0222"),
        );
    }
    let resolved = table.resolve_path_in_mod(segments, in_mod, *span, interner, diags)?;
    match resolved {
        ResolvedPath::Item {
            def: DefId::Trait(tid),
            ..
        } => Some(tid),
        _ => {
            let path_str = segments
                .iter()
                .map(|s| interner.resolve(*s))
                .collect::<Vec<_>>()
                .join("::");
            diags.push(
                Diagnostic::error(format!("`{path_str}` is not a trait"), *span).with_code("E0206"),
            );
            None
        }
    }
}

fn is_supported_trait_impl_target(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Int(_, _)
            | Ty::Bool
            | Ty::Struct(_, _, _)
            | Ty::Enum(_, _, _)
            | Ty::Tuple(_)
            | Ty::Array(_, _)
    )
}

fn is_in_core_mod(table: &SymbolTable, mod_id: ModuleId, interner: &Interner) -> bool {
    table
        .modules
        .get(mod_id.0 as usize)
        .and_then(|m| m.path.first())
        .is_some_and(|&seg| interner.resolve(seg) == "core")
}

fn ty_has_non_core_adt(ty: &Ty, table: &SymbolTable, interner: &Interner) -> bool {
    match ty {
        Ty::Struct(sid, _, _) => {
            !is_in_core_mod(table, table.structs[sid.0 as usize].module, interner)
        }
        Ty::Enum(eid, _, _) => !is_in_core_mod(table, table.enums[eid.0 as usize].module, interner),
        Ty::Tuple(es) => es.iter().any(|e| ty_has_non_core_adt(e, table, interner)),
        Ty::Array(e, _) => ty_has_non_core_adt(e, table, interner),
        _ => false,
    }
}

/// Returns `true` if `target_ty` violates the orphan rule for implementing a `core` trait
/// from user code outside `core`.
fn is_orphan_target_for_core_trait(
    target_ty: &Ty,
    table: &SymbolTable,
    interner: &Interner,
) -> bool {
    match target_ty {
        Ty::Int(_, _) | Ty::Bool => true,
        Ty::Struct(sid, _, _) => {
            is_in_core_mod(table, table.structs[sid.0 as usize].module, interner)
        }
        Ty::Enum(eid, _, _) => is_in_core_mod(table, table.enums[eid.0 as usize].module, interner),
        Ty::Tuple(es) => !es.iter().any(|e| ty_has_non_core_adt(e, table, interner)),
        Ty::Array(e, _) => !ty_has_non_core_adt(e, table, interner),
        _ => true,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum UnifyConst {
    Val(u64),
    Var(bool, u32),
    Error,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum UnifyTy {
    Var(bool, u32),
    Int(Signedness, IntWidth),
    Bool,
    Struct(StructId, Vec<UnifyTy>, Vec<UnifyConst>),
    Enum(EnumId, Vec<UnifyTy>, Vec<UnifyConst>),
    Tuple(Vec<UnifyTy>),
    Array(Box<UnifyTy>, UnifyConst),
    Other(Ty),
}

fn to_unify_const(cv: ConstVal, is_right: bool) -> UnifyConst {
    match cv {
        ConstVal::Value(v) => UnifyConst::Val(v),
        ConstVal::Param { index, .. } => UnifyConst::Var(is_right, index),
        ConstVal::Error => UnifyConst::Error,
    }
}

fn to_unify_ty(ty: &Ty, is_right: bool) -> UnifyTy {
    match ty {
        Ty::Param { index, .. } => UnifyTy::Var(is_right, *index),
        Ty::Int(s, w) => UnifyTy::Int(*s, *w),
        Ty::Bool => UnifyTy::Bool,
        Ty::Struct(id, ts, cs) => UnifyTy::Struct(
            *id,
            ts.iter().map(|t| to_unify_ty(t, is_right)).collect(),
            cs.iter().map(|&c| to_unify_const(c, is_right)).collect(),
        ),
        Ty::Enum(id, ts, cs) => UnifyTy::Enum(
            *id,
            ts.iter().map(|t| to_unify_ty(t, is_right)).collect(),
            cs.iter().map(|&c| to_unify_const(c, is_right)).collect(),
        ),
        Ty::Tuple(es) => UnifyTy::Tuple(es.iter().map(|e| to_unify_ty(e, is_right)).collect()),
        Ty::Array(e, n) => UnifyTy::Array(
            Box::new(to_unify_ty(e, is_right)),
            to_unify_const(*n, is_right),
        ),
        other => UnifyTy::Other(other.clone()),
    }
}

fn deref_unify_const(c: &UnifyConst, csubst: &HashMap<(bool, u32), UnifyConst>) -> UnifyConst {
    let mut cur = c.clone();
    while let UnifyConst::Var(s, i) = cur {
        if let Some(next) = csubst.get(&(s, i)) {
            cur = next.clone();
        } else {
            break;
        }
    }
    cur
}

fn unify_consts(
    a: &UnifyConst,
    b: &UnifyConst,
    csubst: &mut HashMap<(bool, u32), UnifyConst>,
) -> bool {
    let a = deref_unify_const(a, csubst);
    let b = deref_unify_const(b, csubst);
    if a == b {
        return true;
    }
    match (a, b) {
        (UnifyConst::Error, _) | (_, UnifyConst::Error) => true,
        (UnifyConst::Var(s, i), other) | (other, UnifyConst::Var(s, i)) => {
            csubst.insert((s, i), other);
            true
        }
        _ => false,
    }
}

fn deref_unify_ty(t: &UnifyTy, tsubst: &HashMap<(bool, u32), UnifyTy>) -> UnifyTy {
    let mut cur = t.clone();
    while let UnifyTy::Var(s, i) = cur {
        if let Some(next) = tsubst.get(&(s, i)) {
            cur = next.clone();
        } else {
            break;
        }
    }
    cur
}

fn occurs_in_unify_ty(
    var: (bool, u32),
    t: &UnifyTy,
    tsubst: &HashMap<(bool, u32), UnifyTy>,
) -> bool {
    let t = deref_unify_ty(t, tsubst);
    match t {
        UnifyTy::Var(s, i) => (s, i) == var,
        UnifyTy::Struct(_, ts, _) | UnifyTy::Enum(_, ts, _) | UnifyTy::Tuple(ts) => {
            ts.iter().any(|x| occurs_in_unify_ty(var, x, tsubst))
        }
        UnifyTy::Array(e, _) => occurs_in_unify_ty(var, &e, tsubst),
        _ => false,
    }
}

fn unify_tys(
    a: &UnifyTy,
    b: &UnifyTy,
    tsubst: &mut HashMap<(bool, u32), UnifyTy>,
    csubst: &mut HashMap<(bool, u32), UnifyConst>,
) -> bool {
    let a = deref_unify_ty(a, tsubst);
    let b = deref_unify_ty(b, tsubst);
    if a == b {
        return true;
    }
    match (a, b) {
        (UnifyTy::Var(s, i), other) | (other, UnifyTy::Var(s, i)) => {
            if occurs_in_unify_ty((s, i), &other, tsubst) {
                return false;
            }
            tsubst.insert((s, i), other);
            true
        }
        (UnifyTy::Struct(id1, ts1, cs1), UnifyTy::Struct(id2, ts2, cs2))
            if id1 == id2 && ts1.len() == ts2.len() && cs1.len() == cs2.len() =>
        {
            ts1.iter()
                .zip(ts2.iter())
                .all(|(x, y)| unify_tys(x, y, tsubst, csubst))
                && cs1
                    .iter()
                    .zip(cs2.iter())
                    .all(|(x, y)| unify_consts(x, y, csubst))
        }
        (UnifyTy::Enum(id1, ts1, cs1), UnifyTy::Enum(id2, ts2, cs2))
            if id1 == id2 && ts1.len() == ts2.len() && cs1.len() == cs2.len() =>
        {
            ts1.iter()
                .zip(ts2.iter())
                .all(|(x, y)| unify_tys(x, y, tsubst, csubst))
                && cs1
                    .iter()
                    .zip(cs2.iter())
                    .all(|(x, y)| unify_consts(x, y, csubst))
        }
        (UnifyTy::Tuple(es1), UnifyTy::Tuple(es2)) if es1.len() == es2.len() => es1
            .iter()
            .zip(es2.iter())
            .all(|(x, y)| unify_tys(x, y, tsubst, csubst)),
        (UnifyTy::Array(e1, n1), UnifyTy::Array(e2, n2)) => {
            unify_tys(&e1, &e2, tsubst, csubst) && unify_consts(&n1, &n2, csubst)
        }
        _ => false,
    }
}

/// Structural unification overlap test between two trait `impl` target types.
fn types_overlap(lhs: &Ty, rhs: &Ty) -> bool {
    let a = to_unify_ty(lhs, false);
    let b = to_unify_ty(rhs, true);
    let mut tsubst = HashMap::new();
    let mut csubst = HashMap::new();
    unify_tys(&a, &b, &mut tsubst, &mut csubst)
}

fn receiver_kinds_match(a: Option<SelfReceiver>, b: Option<SelfReceiver>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(SelfReceiver::Value { .. }), Some(SelfReceiver::Value { .. })) => true,
        (
            Some(SelfReceiver::Ref { is_mut: m1, .. }),
            Some(SelfReceiver::Ref { is_mut: m2, .. }),
        ) => m1 == m2,
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_trait_method_conformance(
    tm: &TraitMethodSig,
    impl_m: &FnDecl,
    impl_params: &[ParamSig],
    impl_ret: &Ty,
    impl_target_ty: &Ty,
    trait_name: &str,
    table: &SymbolTable,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    let m_name = interner.resolve(impl_m.name);

    // `spec fn` vs runtime `fn`
    if (impl_m.kind == FnKind::Spec) != (tm.kind == FnKind::Spec) {
        diags.push(
            Diagnostic::error(
                format!("method `{m_name}` in `impl {trait_name}` has mismatched `spec`/`fn` kind"),
                impl_m.span,
            )
            .with_code("E0222")
            .with_label(tm.span, "trait method declared here"),
        );
    }

    // `sealed fn` in trait requires `sealed fn` in impl
    if tm.kind == FnKind::Sealed && impl_m.kind != FnKind::Sealed {
        diags.push(
            Diagnostic::error(
                format!(
                    "trait method `{m_name}` in `{trait_name}` is `sealed fn`, so implementation must also be `sealed fn`"
                ),
                impl_m.span,
            )
            .with_code("E0222")
            .with_label(tm.span, "declared `sealed fn` here"),
        );
    }

    // `unsafe` in impl forbidden when trait method is safe
    if impl_m.is_unsafe && !tm.is_unsafe {
        diags.push(
            Diagnostic::error(
                format!(
                    "trait method `{m_name}` in `{trait_name}` is safe, so implementation cannot be `unsafe`"
                ),
                impl_m.span,
            )
            .with_code("E0222")
            .with_label(tm.span, "declared safe here"),
        );
    }

    // Receiver kind
    if !receiver_kinds_match(tm.receiver, impl_m.receiver) {
        diags.push(
            Diagnostic::error(
                format!("receiver of method `{m_name}` does not match trait `{trait_name}`"),
                impl_m.span,
            )
            .with_code("E0222")
            .with_label(tm.span, "trait method receiver declared here"),
        );
    }

    if *impl_target_ty == Ty::Error {
        return;
    }

    let subst_self = [impl_target_ty.clone()];
    let is_spec = tm.kind == FnKind::Spec;
    let tys_conform = |actual: &Ty, expected: &Ty| -> bool {
        if *actual == Ty::Error || *expected == Ty::Error {
            return true;
        }
        if is_spec {
            normalize_spec_views(actual) == normalize_spec_views(expected)
        } else {
            actual == expected
        }
    };

    if impl_params.len() != tm.params.len() {
        diags.push(
            Diagnostic::error(
                format!(
                    "method `{m_name}` has {} parameter(s), but trait `{trait_name}` declares {}",
                    impl_params.len(),
                    tm.params.len()
                ),
                impl_m.span,
            )
            .with_code("E0222")
            .with_label(tm.span, "trait method declared here"),
        );
    } else {
        for (actual_p, trait_p) in impl_params.iter().zip(tm.params.iter()) {
            let exp_ty = trait_p.ty.subst(&subst_self, &[]);
            if !is_spec && actual_p.is_ghost != trait_p.is_ghost {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "parameter `{}` of method `{m_name}` has mismatched `ghost` qualifier",
                            interner.resolve(actual_p.name)
                        ),
                        actual_p.span,
                    )
                    .with_code("E0222")
                    .with_label(trait_p.span, "trait parameter declared here"),
                );
            }
            if !tys_conform(&actual_p.ty, &exp_ty) {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "parameter `{}` of method `{m_name}` has type `{}`, expected `{}`",
                            interner.resolve(actual_p.name),
                            actual_p.ty.display_with(
                                &|sid| table.struct_display_name(sid, interner),
                                &|eid| table.enum_display_name(eid, interner),
                                &|sym| interner.resolve(sym).to_string(),
                            ),
                            exp_ty.display_with(
                                &|sid| table.struct_display_name(sid, interner),
                                &|eid| table.enum_display_name(eid, interner),
                                &|sym| interner.resolve(sym).to_string(),
                            ),
                        ),
                        actual_p.span,
                    )
                    .with_code("E0222")
                    .with_label(trait_p.span, "trait parameter declared here"),
                );
            }
        }
    }

    let exp_ret = tm.ret.subst(&subst_self, &[]);
    if !tys_conform(impl_ret, &exp_ret) {
        diags.push(
            Diagnostic::error(
                format!(
                    "return type of method `{m_name}` is `{}`, expected `{}`",
                    impl_ret.display_with(
                        &|sid| table.struct_display_name(sid, interner),
                        &|eid| table.enum_display_name(eid, interner),
                        &|sym| interner.resolve(sym).to_string(),
                    ),
                    exp_ret.display_with(
                        &|sid| table.struct_display_name(sid, interner),
                        &|eid| table.enum_display_name(eid, interner),
                        &|sym| interner.resolve(sym).to_string(),
                    ),
                ),
                impl_m.span,
            )
            .with_code("E0222")
            .with_label(tm.span, "trait method return type declared here"),
        );
    }
}

/// Resolve a surface [`TypeExpr`] into a canonical [`Ty`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_type_expr(
    ty_expr: &TypeExpr,
    table: &SymbolTable,
    from_mod: ModuleId,
    active_params: &[TypeParamDef],
    active_const_params: &[ConstParamDef],
    active_self_ty: Option<&Ty>,
    check_bounds: bool,
    sources: &dyn SourceProvider,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> Ty {
    match ty_expr {
        TypeExpr::Primitive { prim, .. } => Ty::from_prim(*prim),
        TypeExpr::Unit { .. } => Ty::Unit,
        TypeExpr::Never { .. } => Ty::Never,
        TypeExpr::SelfType { span } => match active_self_ty {
            Some(self_ty) => self_ty.clone(),
            None => {
                diags.push(
                    Diagnostic::error(
                        "`Self` is only valid inside an `impl` block or `struct` invariant",
                        *span,
                    )
                    .with_code("E0206"),
                );
                Ty::Error
            }
        },
        TypeExpr::Seq { elem, .. } => Ty::Seq(Box::new(resolve_type_expr(
            elem,
            table,
            from_mod,
            active_params,
            active_const_params,
            active_self_ty,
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
                        active_const_params,
                        active_self_ty,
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
            active_const_params,
            active_self_ty,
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
                active_const_params,
                active_self_ty,
                check_bounds,
                sources,
                interner,
                diags,
            );
            let count = eval_const_usize(
                len,
                table,
                from_mod,
                active_const_params,
                sources,
                interner,
                diags,
                *span,
            );
            Ty::Array(Box::new(elem_ty), count)
        }
        TypeExpr::Ref { is_mut, inner, .. } => Ty::Ref {
            is_mut: *is_mut,
            inner: Box::new(resolve_type_expr(
                inner,
                table,
                from_mod,
                active_params,
                active_const_params,
                active_self_ty,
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
                active_const_params,
                active_self_ty,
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
                let skip_index_0 = matches!(active_self_ty, Some(Ty::Param { index: 0, .. }));
                if let Some((idx, _)) = active_params
                    .iter()
                    .enumerate()
                    .find(|(idx, tp)| !(*idx == 0 && skip_index_0) && tp.name == sym)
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
                if active_const_params.iter().any(|cp| cp.name == sym) {
                    diags.push(
                        Diagnostic::error(
                            format!(
                                "`{}` is a const parameter, not a type",
                                interner.resolve(sym)
                            ),
                            *span,
                        )
                        .with_code("E0206"),
                    );
                    return Ty::Error;
                }
            }

            let Some(resolved) =
                table.resolve_path_in_mod(segments, from_mod, *span, interner, diags)
            else {
                return Ty::Error;
            };

            match resolved {
                ResolvedPath::Item {
                    def: DefId::Struct(id),
                    ..
                } => {
                    let sdef = &table.structs[id.0 as usize];
                    let item_name = table.struct_display_name(id, interner);
                    let (type_args, const_args, ok) = resolve_generic_args_for(
                        generics,
                        &sdef.param_order,
                        sdef.type_params.len(),
                        sdef.const_params.len(),
                        &item_name,
                        *span,
                        table,
                        from_mod,
                        active_params,
                        active_const_params,
                        active_self_ty,
                        check_bounds,
                        sources,
                        interner,
                        diags,
                    );
                    if !ok {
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
                        if check_bounds && *arg != Ty::Error {
                            check_single_type_arg_bounds(
                                tp,
                                arg,
                                &item_name,
                                table,
                                active_params,
                                *span,
                                interner,
                                diags,
                            );
                        }
                    }
                    Ty::Struct(id, type_args, const_args)
                }
                ResolvedPath::Item {
                    def: DefId::Enum(id),
                    ..
                } => {
                    let edef = &table.enums[id.0 as usize];
                    let item_name = table.enum_display_name(id, interner);
                    let (type_args, const_args, ok) = resolve_generic_args_for(
                        generics,
                        &edef.param_order,
                        edef.type_params.len(),
                        edef.const_params.len(),
                        &item_name,
                        *span,
                        table,
                        from_mod,
                        active_params,
                        active_const_params,
                        active_self_ty,
                        check_bounds,
                        sources,
                        interner,
                        diags,
                    );
                    if !ok {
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
                        if check_bounds && *arg != Ty::Error {
                            check_single_type_arg_bounds(
                                tp,
                                arg,
                                &item_name,
                                table,
                                active_params,
                                *span,
                                interner,
                                diags,
                            );
                        }
                    }
                    Ty::Enum(id, type_args, const_args)
                }
                ResolvedPath::Item {
                    def: DefId::TypeAlias(id),
                    ..
                } => {
                    let adef = &table.type_aliases[id.0 as usize];
                    let item_name = interner.resolve(adef.name).to_string();
                    let (type_args, const_args, ok) = resolve_generic_args_for(
                        generics,
                        &adef.param_order,
                        adef.type_params.len(),
                        adef.const_params.len(),
                        &item_name,
                        *span,
                        table,
                        from_mod,
                        active_params,
                        active_const_params,
                        active_self_ty,
                        check_bounds,
                        sources,
                        interner,
                        diags,
                    );
                    if !ok {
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
                        if check_bounds && *arg != Ty::Error {
                            check_single_type_arg_bounds(
                                tp,
                                arg,
                                &item_name,
                                table,
                                active_params,
                                *span,
                                interner,
                                diags,
                            );
                        }
                    }
                    let expanded = adef.ty.subst(&type_args, &const_args);
                    if check_bounds {
                        check_ty_bounds(&expanded, table, active_params, *span, interner, diags);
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

/// Evaluate a path (`N`, `CAP`, `m::CAP`) as a compile-time `usize` const value or const param.
#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_const_usize_path(
    segments: &[Symbol],
    span: Span,
    table: &SymbolTable,
    from_mod: ModuleId,
    active_const_params: &[ConstParamDef],
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> ConstVal {
    if segments.len() == 1 {
        let sym = segments[0];
        if let Some((idx, _)) = active_const_params
            .iter()
            .enumerate()
            .find(|(_, cp)| cp.name == sym)
        {
            return ConstVal::Param {
                index: idx as u32,
                name: sym,
            };
        }
    }
    let Some(resolved) = table.resolve_path_in_mod(segments, from_mod, span, interner, diags)
    else {
        return ConstVal::Error;
    };
    match resolved {
        ResolvedPath::Item {
            def: DefId::Const(cid),
            ..
        } => match table
            .const_usize_values
            .get(cid.0 as usize)
            .copied()
            .flatten()
        {
            Some(v) => ConstVal::Value(v),
            None => {
                diags.push(
                    Diagnostic::error(
                        format!(
                            "constant `{}` is not a compile-time `usize` constant",
                            interner.resolve(*segments.last().unwrap())
                        ),
                        span,
                    )
                    .with_code("E0207"),
                );
                ConstVal::Error
            }
        },
        _ => {
            let path_str = segments
                .iter()
                .map(|s| interner.resolve(*s))
                .collect::<Vec<_>>()
                .join("::");
            diags.push(
                Diagnostic::error(
                    format!(
                        "`{path_str}` is not a compile-time `usize` constant or const parameter"
                    ),
                    span,
                )
                .with_code("E0207"),
            );
            ConstVal::Error
        }
    }
}

/// Evaluate a compile-time `usize` constant expression for array lengths and const generic args.
///
/// Supports non-negative `usize`/unsuffixed integer literals, active `ConstParam`s,
/// `DefId::Const` of type `usize`, `{ expr }` blocks, and concrete checked `u64`
/// arithmetic (`+ - * / % << >> & | ^`). Arithmetic over `ConstVal::Param` emits `E0207`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_const_usize(
    expr: &Expr,
    table: &SymbolTable,
    from_mod: ModuleId,
    active_const_params: &[ConstParamDef],
    sources: &dyn SourceProvider,
    interner: &Interner,
    diags: &mut DiagnosticBag,
    span: Span,
) -> ConstVal {
    match expr {
        Expr::Block {
            block, span: bsp, ..
        } => {
            if block.stmts.is_empty()
                && let Some(tail) = &block.tail
            {
                return eval_const_usize(
                    tail,
                    table,
                    from_mod,
                    active_const_params,
                    sources,
                    interner,
                    diags,
                    *bsp,
                );
            }
            diags.push(
                Diagnostic::error(
                    "const generic block must contain a single constant `usize` expression",
                    *bsp,
                )
                .with_code("E0207"),
            );
            ConstVal::Error
        }
        Expr::IntLit {
            base,
            suffix,
            span: lit_sp,
            ..
        } => {
            if let Some(suf) = suffix
                && *suf != IntSuffix::Usize
            {
                diags.push(
                    Diagnostic::error(
                        "const generic integer literal must be unsuffixed or have `usize` suffix",
                        *lit_sp,
                    )
                    .with_code("E0207"),
                );
                return ConstVal::Error;
            }
            let raw = sources.slice_span(*lit_sp);
            let stripped = strip_int_suffix(raw);
            let digits: String = stripped
                .trim_start_matches("0x")
                .trim_start_matches("0o")
                .trim_start_matches("0b")
                .chars()
                .filter(|&c| c != '_')
                .collect();
            match u64::from_str_radix(&digits, *base as u32) {
                Ok(val) => ConstVal::Value(val),
                Err(_) => {
                    diags.push(
                        Diagnostic::error("const `usize` integer literal out of range", *lit_sp)
                            .with_code("E0207"),
                    );
                    ConstVal::Error
                }
            }
        }
        Expr::Path {
            segments,
            generics,
            span: psp,
            ..
        } => {
            if !generics.is_empty() {
                diags.push(
                    Diagnostic::error("const expression path cannot have generic arguments", *psp)
                        .with_code("E0207"),
                );
                return ConstVal::Error;
            }
            eval_const_usize_path(
                segments,
                *psp,
                table,
                from_mod,
                active_const_params,
                interner,
                diags,
            )
        }
        Expr::Binary {
            op,
            lhs,
            rhs,
            span: bsp,
            ..
        } => {
            let lv = eval_const_usize(
                lhs,
                table,
                from_mod,
                active_const_params,
                sources,
                interner,
                diags,
                lhs.span(),
            );
            let rv = eval_const_usize(
                rhs,
                table,
                from_mod,
                active_const_params,
                sources,
                interner,
                diags,
                rhs.span(),
            );
            match (lv, rv) {
                (ConstVal::Error, _) | (_, ConstVal::Error) => ConstVal::Error,
                (ConstVal::Param { .. }, _) | (_, ConstVal::Param { .. }) => {
                    diags.push(
                        Diagnostic::error(
                            "arithmetic over generic const parameters is not supported in Sigillum v0",
                            *bsp,
                        )
                        .with_code("E0207"),
                    );
                    ConstVal::Error
                }
                (ConstVal::Value(a), ConstVal::Value(b)) => match eval_const_binop(*op, a, b) {
                    Some(v) => ConstVal::Value(v),
                    None => {
                        diags.push(
                            Diagnostic::error(
                                "const `usize` expression overflow, division by zero, or unsupported operator",
                                *bsp,
                            )
                            .with_code("E0207"),
                        );
                        ConstVal::Error
                    }
                },
            }
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            span: usp,
            ..
        } => {
            diags.push(
                Diagnostic::error("const `usize` expression cannot be negative", *usp)
                    .with_code("E0207"),
            );
            ConstVal::Error
        }
        _ => {
            diags.push(
                Diagnostic::error(
                    "expected a compile-time `usize` constant expression or const parameter",
                    span,
                )
                .with_code("E0207"),
            );
            ConstVal::Error
        }
    }
}

/// Silent best-effort const `usize` evaluator (emits no diagnostics).
pub(crate) fn peek_const_usize(
    expr: &Expr,
    table: &SymbolTable,
    from_mod: ModuleId,
    active_const_params: &[ConstParamDef],
    sources: &dyn SourceProvider,
) -> Option<ConstVal> {
    match expr {
        Expr::Block { block, .. } => {
            if block.stmts.is_empty()
                && let Some(tail) = &block.tail
            {
                peek_const_usize(tail, table, from_mod, active_const_params, sources)
            } else {
                None
            }
        }
        Expr::IntLit {
            base,
            suffix,
            span: lit_sp,
            ..
        } => {
            if let Some(suf) = suffix
                && *suf != IntSuffix::Usize
            {
                return None;
            }
            let raw = sources.slice_span(*lit_sp);
            let stripped = strip_int_suffix(raw);
            let digits: String = stripped
                .trim_start_matches("0x")
                .trim_start_matches("0o")
                .trim_start_matches("0b")
                .chars()
                .filter(|&c| c != '_')
                .collect();
            u64::from_str_radix(&digits, *base as u32)
                .ok()
                .map(ConstVal::Value)
        }
        Expr::Path {
            segments, generics, ..
        } => {
            if !generics.is_empty() {
                return None;
            }
            peek_const_usize_path(segments, table, from_mod, active_const_params)
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let ConstVal::Value(a) =
                peek_const_usize(lhs, table, from_mod, active_const_params, sources)?
            else {
                return None;
            };
            let ConstVal::Value(b) =
                peek_const_usize(rhs, table, from_mod, active_const_params, sources)?
            else {
                return None;
            };
            eval_const_binop(*op, a, b).map(ConstVal::Value)
        }
        _ => None,
    }
}

pub(crate) fn peek_const_usize_path(
    segments: &[Symbol],
    table: &SymbolTable,
    from_mod: ModuleId,
    active_const_params: &[ConstParamDef],
) -> Option<ConstVal> {
    if segments.len() == 1 {
        let sym = segments[0];
        if let Some((idx, _)) = active_const_params
            .iter()
            .enumerate()
            .find(|(_, cp)| cp.name == sym)
        {
            return Some(ConstVal::Param {
                index: idx as u32,
                name: sym,
            });
        }
    }
    match table.peek_path_in_mod(segments, from_mod)? {
        ResolvedPath::Item {
            def: DefId::Const(cid),
            ..
        } => table
            .const_usize_values
            .get(cid.0 as usize)
            .copied()
            .flatten()
            .map(ConstVal::Value),
        _ => None,
    }
}

fn eval_const_binop(op: BinOp, a: u64, b: u64) -> Option<u64> {
    match op {
        BinOp::Add => a.checked_add(b),
        BinOp::Sub => a.checked_sub(b),
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div => a.checked_div(b),
        BinOp::Rem => a.checked_rem(b),
        BinOp::Shl => u32::try_from(b).ok().and_then(|s| a.checked_shl(s)),
        BinOp::Shr => u32::try_from(b).ok().and_then(|s| a.checked_shr(s)),
        BinOp::BitAnd => Some(a & b),
        BinOp::BitOr => Some(a | b),
        BinOp::BitXor => Some(a ^ b),
        _ => None,
    }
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
        Ty::Struct(id, args, _) => {
            if let Some(callee_flags) = by_value_params.get(&AdtNode::Struct(*id)) {
                for (arg, &is_bv) in args.iter().zip(callee_flags.iter()) {
                    if is_bv {
                        mark_by_value_params_in_ty(arg, by_value_params, flags);
                    }
                }
            }
        }
        Ty::Enum(id, args, _) => {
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
        Ty::Struct(id, args, _) => {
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
        Ty::Enum(id, args, _) => {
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
        Ty::Struct(id, args, _) | Ty::StructView(id, args, _) => {
            out.push((AdtNode::Struct(*id), args.clone()));
            for a in args {
                collect_all_adt_edges(a, out);
            }
        }
        Ty::Enum(id, args, _) | Ty::EnumView(id, args, _) => {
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
