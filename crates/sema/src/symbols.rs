//! Unified symbol table and top-level item resolution (Pass 1).
//!
//! Single source of truth for all resolved definitions (`Struct`, `Fn`, `Theorem`,
//! `Axiom`, `Const`, `TypeAlias`) and dense side-tables keyed by `ExprId`.

use std::collections::{BTreeMap, HashMap};

use diagnostics::{Diagnostic, DiagnosticBag, Span};
use lexer::{Interner, Symbol};
use parser::{Expr, ExprId, FnKind, Item, Program, StructDecl, TypeExpr};

use crate::ty::{
    AxiomId, ConstId, FnId, Layout, LocalId, Mode, PtrWidth, StructId, TheoremId, Ty, TypeAliasId,
    align_up, repr_c_layout,
};

/// Any resolved definition referenced by an identifier or path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefId {
    Fn(FnId),
    Struct(StructId),
    Theorem(TheoremId),
    Axiom(AxiomId),
    Const(ConstId),
    TypeAlias(TypeAliasId),
    Local(LocalId),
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
    pub kind: FnKind,
    pub is_unsafe: bool,
    pub params: Vec<ParamSig>,
    pub ret: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct StructFieldDef {
    pub name: Symbol,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct StructDef {
    pub id: StructId,
    pub name: Symbol,
    pub is_copy: bool,
    pub fields: Vec<StructFieldDef>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct TheoremSig {
    pub id: TheoremId,
    pub name: Symbol,
    pub params: Vec<ParamSig>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct AxiomSig {
    pub id: AxiomId,
    pub name: Symbol,
    pub params: Vec<ParamSig>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ConstSig {
    pub id: ConstId,
    pub name: Symbol,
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

/// Authoritative symbol table for a single module/program.
#[derive(Clone, Debug, Default)]
pub struct SymbolTable {
    pub top_level: BTreeMap<Symbol, (DefId, Span)>,
    pub structs: Vec<StructDef>,
    pub fns: Vec<FnSig>,
    pub theorems: Vec<TheoremSig>,
    pub axioms: Vec<AxiomSig>,
    pub consts: Vec<ConstSig>,
    pub type_aliases: Vec<(Symbol, Ty, Span)>,
}

impl SymbolTable {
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

    /// Compute deterministic `repr(C)` size and alignment for an executable type.
    pub fn size_align(&self, ty: &Ty, w: PtrWidth) -> Option<(u64, u64)> {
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
                let (es, ea) = self.size_align(elem, w)?;
                Some((es.checked_mul(*len)?, ea))
            }
            Ty::Tuple(elems) => {
                let fields: Option<Vec<(u64, u64)>> =
                    elems.iter().map(|e| self.size_align(e, w)).collect();
                let layout = repr_c_layout(&fields?);
                Some((layout.size, layout.align))
            }
            Ty::Struct(id) => {
                let layout = self.struct_layout(*id, w)?;
                Some((layout.size, layout.align))
            }
            _ => None,
        }
    }

    /// Compute full `repr(C)` layout (offsets, size, alignment) for a struct.
    pub fn struct_layout(&self, id: StructId, w: PtrWidth) -> Option<Layout> {
        let def = self.structs.get(id.0 as usize)?;
        let fields: Option<Vec<(u64, u64)>> = def
            .fields
            .iter()
            .map(|f| self.size_align(&f.ty, w))
            .collect();
        let layout = repr_c_layout(&fields?);
        debug_assert_eq!(layout.size, align_up(layout.size, layout.align));
        Some(layout)
    }
}

/// Complete output of semantic analysis (Pass 1 + Pass 2).
///
/// The AST remains immutable; all resolved types, definitions, and modes live
/// in dense external side-tables keyed by [`ExprId`].
#[derive(Clone, Debug, Default)]
pub struct SemaResult {
    pub symbols: SymbolTable,
    pub expr_types: HashMap<ExprId, Ty>,
    pub expr_defs: HashMap<ExprId, DefId>,
    pub expr_modes: HashMap<ExprId, Mode>,
    pub locals: Vec<LocalInfo>,
}

/// Pass 1: collect all top-level items, resolve type expressions, and validate
/// structural v0 invariants (`#[copy]` rules, no `&mut` in structs/returns,
/// no spec-only sorts in `Exec` signatures).
pub(crate) fn collect_items(
    program: &Program,
    src: &str,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> SymbolTable {
    let mut table = SymbolTable::default();

    // 1a. Register every top-level name so forward references work cleanly.
    let mut alias_asts: Vec<(TypeAliasId, &parser::TypeAliasDecl)> = Vec::new();
    let mut struct_asts: Vec<(StructId, &StructDecl)> = Vec::new();

    for item in &program.items {
        match item {
            Item::Struct(s) => {
                let id = StructId(table.structs.len() as u32);
                let has_copy = s
                    .attrs
                    .iter()
                    .any(|a| !a.is_inner && interner.resolve(a.name) == "copy");
                register_top_level(
                    &mut table,
                    s.name,
                    DefId::Struct(id),
                    s.span,
                    interner,
                    diags,
                );
                table.structs.push(StructDef {
                    id,
                    name: s.name,
                    is_copy: has_copy,
                    fields: Vec::new(),
                    span: s.span,
                });
                struct_asts.push((id, s));
            }
            Item::TypeAlias(ta) => {
                let id = TypeAliasId(table.type_aliases.len() as u32);
                register_top_level(
                    &mut table,
                    ta.name,
                    DefId::TypeAlias(id),
                    ta.span,
                    interner,
                    diags,
                );
                table.type_aliases.push((ta.name, Ty::Error, ta.span));
                alias_asts.push((id, ta));
            }
            Item::Fn(f) => {
                let id = FnId(table.fns.len() as u32);
                register_top_level(&mut table, f.name, DefId::Fn(id), f.span, interner, diags);
                table.fns.push(FnSig {
                    id,
                    name: f.name,
                    kind: f.kind,
                    is_unsafe: f.is_unsafe,
                    params: Vec::new(),
                    ret: Ty::Unit,
                    span: f.span,
                });
            }
            Item::Theorem(t) => {
                let id = TheoremId(table.theorems.len() as u32);
                register_top_level(
                    &mut table,
                    t.name,
                    DefId::Theorem(id),
                    t.span,
                    interner,
                    diags,
                );
                table.theorems.push(TheoremSig {
                    id,
                    name: t.name,
                    params: Vec::new(),
                    span: t.span,
                });
            }
            Item::Axiom(a) => {
                let id = AxiomId(table.axioms.len() as u32);
                register_top_level(
                    &mut table,
                    a.name,
                    DefId::Axiom(id),
                    a.span,
                    interner,
                    diags,
                );
                table.axioms.push(AxiomSig {
                    id,
                    name: a.name,
                    params: Vec::new(),
                    span: a.span,
                });
            }
            Item::Const(c) => {
                let id = ConstId(table.consts.len() as u32);
                register_top_level(
                    &mut table,
                    c.name,
                    DefId::Const(id),
                    c.span,
                    interner,
                    diags,
                );
                table.consts.push(ConstSig {
                    id,
                    name: c.name,
                    ty: Ty::Error,
                    span: c.span,
                });
            }
            Item::Error { .. } => {}
        }
    }

    // 1b. Resolve type aliases with cycle detection.
    let mut visiting_aliases = vec![false; alias_asts.len()];
    let mut resolved_aliases = vec![false; alias_asts.len()];
    for i in 0..alias_asts.len() {
        resolve_alias_rec(
            i,
            &alias_asts,
            &mut visiting_aliases,
            &mut resolved_aliases,
            &mut table,
            src,
            interner,
            diags,
        );
    }

    // 1c. Resolve struct fields and validate v0 struct invariants.
    for &(sid, sdecl) in &struct_asts {
        let mut fields = Vec::with_capacity(sdecl.fields.len());
        for f in &sdecl.fields {
            let ty = resolve_type_expr(&f.ty, &table, src, interner, diags);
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
                ty,
                span: f.span,
            });
        }
        table.structs[sid.0 as usize].fields = fields;
    }

    // Validate `#[copy] struct`: every field must itself be `Copy`.
    let copy_flags: Vec<bool> = table.structs.iter().map(|s| s.is_copy).collect();
    for s in &table.structs {
        if s.is_copy {
            for f in &s.fields {
                if !f.ty.is_copy(&|id| copy_flags[id.0 as usize]) {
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

    // 1d. Resolve fn, theorem, axiom, and const signatures.
    let mut fn_idx = 0usize;
    let mut thm_idx = 0usize;
    let mut ax_idx = 0usize;
    let mut const_idx = 0usize;

    for item in &program.items {
        match item {
            Item::Fn(f) => {
                let mut params = Vec::with_capacity(f.params.len());
                for p in &f.params {
                    let ty = resolve_type_expr(&p.ty, &table, src, interner, diags);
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
                        let ty = resolve_type_expr(rt, &table, src, interner, diags);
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
                fn_idx += 1;
            }
            Item::Theorem(t) => {
                let params = t
                    .params
                    .iter()
                    .map(|p| ParamSig {
                        name: p.name,
                        ty: resolve_type_expr(&p.ty, &table, src, interner, diags),
                        is_ghost: true,
                        is_mut: false,
                        span: p.span,
                    })
                    .collect();
                table.theorems[thm_idx].params = params;
                thm_idx += 1;
            }
            Item::Axiom(a) => {
                let params = a
                    .params
                    .iter()
                    .map(|p| ParamSig {
                        name: p.name,
                        ty: resolve_type_expr(&p.ty, &table, src, interner, diags),
                        is_ghost: true,
                        is_mut: false,
                        span: p.span,
                    })
                    .collect();
                table.axioms[ax_idx].params = params;
                ax_idx += 1;
            }
            Item::Const(c) => {
                let ty = resolve_type_expr(&c.ty, &table, src, interner, diags);
                table.consts[const_idx].ty = ty;
                const_idx += 1;
            }
            _ => {}
        }
    }

    table
}

fn register_top_level(
    table: &mut SymbolTable,
    name: Symbol,
    def: DefId,
    span: Span,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    if let Some(&(_, prev_span)) = table.top_level.get(&name) {
        diags.push(
            Diagnostic::error(
                format!(
                    "duplicate top-level definition `{}`",
                    interner.resolve(name)
                ),
                span,
            )
            .with_code("E0201")
            .with_label(prev_span, "previous definition here"),
        );
    } else {
        table.top_level.insert(name, (def, span));
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_alias_rec(
    idx: usize,
    alias_asts: &[(TypeAliasId, &parser::TypeAliasDecl)],
    visiting: &mut [bool],
    resolved: &mut [bool],
    table: &mut SymbolTable,
    src: &str,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) {
    if resolved[idx] {
        return;
    }
    if visiting[idx] {
        let (_, decl) = alias_asts[idx];
        diags.push(
            Diagnostic::error(
                format!("cyclic type alias `{}`", interner.resolve(decl.name)),
                decl.span,
            )
            .with_code("E0202"),
        );
        table.type_aliases[idx].1 = Ty::Error;
        resolved[idx] = true;
        return;
    }
    visiting[idx] = true;
    let (_, decl) = alias_asts[idx];

    // If the alias RHS points directly to another alias, resolve that alias first.
    if let TypeExpr::Path { segments, .. } = &decl.ty
        && segments.len() == 1
        && let Some(&(DefId::TypeAlias(target), _)) = table.top_level.get(&segments[0])
    {
        resolve_alias_rec(
            target.0 as usize,
            alias_asts,
            visiting,
            resolved,
            table,
            src,
            interner,
            diags,
        );
    }

    let ty = resolve_type_expr(&decl.ty, table, src, interner, diags);
    table.type_aliases[idx].1 = ty;
    visiting[idx] = false;
    resolved[idx] = true;
}

/// Resolve a surface [`TypeExpr`] into a canonical [`Ty`].
pub(crate) fn resolve_type_expr(
    ty_expr: &TypeExpr,
    table: &SymbolTable,
    src: &str,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> Ty {
    match ty_expr {
        TypeExpr::Primitive { prim, .. } => Ty::from_prim(*prim),
        TypeExpr::Unit { .. } => Ty::Unit,
        TypeExpr::Never { .. } => Ty::Never,
        TypeExpr::Seq { elem, .. } => Ty::Seq(Box::new(resolve_type_expr(
            elem, table, src, interner, diags,
        ))),
        TypeExpr::Tuple { elems, .. } => Ty::Tuple(
            elems
                .iter()
                .map(|e| resolve_type_expr(e, table, src, interner, diags))
                .collect(),
        ),
        TypeExpr::Slice { elem, .. } => Ty::Slice(Box::new(resolve_type_expr(
            elem, table, src, interner, diags,
        ))),
        TypeExpr::Array { elem, len, span } => {
            let elem_ty = resolve_type_expr(elem, table, src, interner, diags);
            let count = eval_array_len(len, src, diags, *span).unwrap_or(0);
            Ty::Array(Box::new(elem_ty), count)
        }
        TypeExpr::Ref { is_mut, inner, .. } => Ty::Ref {
            is_mut: *is_mut,
            inner: Box::new(resolve_type_expr(inner, table, src, interner, diags)),
        },
        TypeExpr::RawPtr { is_mut, inner, .. } => Ty::RawPtr {
            is_mut: *is_mut,
            inner: Box::new(resolve_type_expr(inner, table, src, interner, diags)),
        },
        TypeExpr::Path { segments, span, .. } => {
            if segments.len() == 1 {
                let sym = segments[0];
                match table.top_level.get(&sym).map(|&(d, _)| d) {
                    Some(DefId::Struct(id)) => Ty::Struct(id),
                    Some(DefId::TypeAlias(id)) => table.type_aliases[id.0 as usize].1.clone(),
                    Some(_) => {
                        diags.push(
                            Diagnostic::error(
                                format!("`{}` is not a type", interner.resolve(sym)),
                                *span,
                            )
                            .with_code("E0206"),
                        );
                        Ty::Error
                    }
                    None => {
                        diags.push(
                            Diagnostic::error(
                                format!("unknown type `{}`", interner.resolve(sym)),
                                *span,
                            )
                            .with_code("E0206"),
                        );
                        Ty::Error
                    }
                }
            } else {
                diags.push(
                    Diagnostic::error("qualified module paths are not yet supported in v0", *span)
                        .with_code("E0206"),
                );
                Ty::Error
            }
        }
        TypeExpr::Error { .. } => Ty::Error,
    }
}

pub(crate) fn eval_array_len(
    expr: &Expr,
    src: &str,
    diags: &mut DiagnosticBag,
    span: Span,
) -> Option<u64> {
    if let Expr::IntLit {
        base, span: lit_sp, ..
    } = expr
    {
        let raw = &src[lit_sp.range()];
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
