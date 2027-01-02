//! Resolved types, `Copy` vs `Move` partition, logical view projection, and
//! deterministic `repr(C)` layout — mirroring `lean/Sigillum/Types.lean`.

use lexer::Symbol;
use parser::PrimType;

/// Target architecture pointer width (32-bit or 64-bit).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PtrWidth {
    W32,
    W64,
}

impl PtrWidth {
    #[inline]
    pub const fn bytes(self) -> u64 {
        match self {
            Self::W32 => 4,
            Self::W64 => 8,
        }
    }

    #[inline]
    pub const fn bits(self) -> u32 {
        (self.bytes() * 8) as u32
    }
}

/// Fixed-width or pointer-sized integer width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntWidth {
    B8,
    B16,
    B32,
    B64,
    Ptr,
}

impl IntWidth {
    #[inline]
    pub const fn bytes(self, w: PtrWidth) -> u64 {
        match self {
            Self::B8 => 1,
            Self::B16 => 2,
            Self::B32 => 4,
            Self::B64 => 8,
            Self::Ptr => w.bytes(),
        }
    }
}

/// Signedness of a machine integer type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Signedness {
    Unsigned,
    Signed,
}

/// Static verification mode mirroring `Sigillum.Mode` in Lean 4.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    /// Compiled bare-metal runtime code.
    Exec,
    /// Pure total mathematical specification (erased).
    Spec,
    /// Total proof reasoning block (erased).
    Proof,
}

impl Mode {
    #[inline]
    pub const fn is_erased(self) -> bool {
        !matches!(self, Self::Exec)
    }
}

/// Dense identifier for a resolved module (`ModuleId::ROOT` is the crate root).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(pub u32);

impl ModuleId {
    pub const ROOT: Self = Self(0);
}

/// Dense identifier for a resolved `struct` declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructId(pub u32);

/// Dense identifier for a resolved `enum` declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EnumId(pub u32);

/// Dense identifier for a resolved `fn` / `sealed fn` / `spec fn`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FnId(pub u32);

/// Dense identifier for a resolved `extern "C"` function declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExternFnId(pub u32);

/// Dense identifier for a resolved `theorem`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TheoremId(pub u32);

/// Dense identifier for a resolved `axiom`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AxiomId(pub u32);

/// Dense identifier for a resolved `const`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConstId(pub u32);

/// Dense identifier for a resolved `type` alias.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeAliasId(pub u32);

/// Dense identifier for a resolved `trait` declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TraitId(pub u32);

/// Dense identifier for a resolved `impl Trait for Type` block.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TraitImplId(pub u32);

/// Dense identifier for a resolved local binding or parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LocalId(pub u32);

/// Resolved compile-time `usize` const value or const generic parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstVal {
    Value(u64),
    Param { index: u32, name: Symbol },
    Error,
}

impl ConstVal {
    pub fn subst(self, const_args: &[ConstVal]) -> ConstVal {
        match self {
            Self::Param { index, .. } => const_args.get(index as usize).copied().unwrap_or(self),
            other => other,
        }
    }

    pub const fn has_param(self) -> bool {
        matches!(self, Self::Param { .. })
    }

    pub const fn as_u64(self) -> Option<u64> {
        match self {
            Self::Value(n) => Some(n),
            _ => None,
        }
    }

    pub fn display_with<FP>(&self, param_name: &FP) -> String
    where
        FP: Fn(Symbol) -> String,
    {
        match self {
            Self::Value(n) => n.to_string(),
            Self::Param { name, .. } => param_name(*name),
            Self::Error => "<const-error>".into(),
        }
    }
}

/// Resolved type covering both executable machine types (`Ty_exec`) and
/// erased mathematical sorts (`Sort_spec`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Unit,
    Never,
    Bool,
    Char,
    Str,
    /// Fixed-width or pointer-sized machine integer (`u8..usize`, `i8..isize`).
    Int(Signedness, IntWidth),
    /// Unconstrained integer literal before contextual unification.
    IntVar,
    /// Erased mathematical integer `int` (Z).
    MathInt,
    /// Erased mathematical natural `nat` (N).
    MathNat,
    /// Erased logical proposition `prop` (Lean `Prop`).
    Prop,
    /// Erased finite immutable mathematical sequence `seq<S>`.
    Seq(Box<Ty>),
    /// Fixed-size array `[T; N]`.
    Array(Box<Ty>, ConstVal),
    /// Dynamically sized slice `[T]` (only valid behind `&` / `&mut`).
    Slice(Box<Ty>),
    /// Tuple `(T1, ..., Tk)`.
    Tuple(Vec<Ty>),
    /// Type parameter bound in the enclosing generic item (`T`, `A`, ...).
    Param {
        index: u32,
        name: Symbol,
    },
    /// User-defined `struct` (executable physical type).
    Struct(StructId, Vec<Ty>, Vec<ConstVal>),
    /// Logical view `S#` of a `struct` produced by `@` in `Spec`/`Proof`.
    StructView(StructId, Vec<Ty>, Vec<ConstVal>),
    /// User-defined `enum` (executable tagged-union type).
    Enum(EnumId, Vec<Ty>, Vec<ConstVal>),
    /// Logical view `E#` of an `enum` produced by `@` in `Spec`/`Proof`.
    EnumView(EnumId, Vec<Ty>, Vec<ConstVal>),
    /// Reference `&T` (`is_mut = false`) or `&mut T` (`is_mut = true`).
    Ref {
        is_mut: bool,
        inner: Box<Ty>,
    },
    /// Raw pointer `*const T` or `*mut T`.
    RawPtr {
        is_mut: bool,
        inner: Box<Ty>,
    },
    /// Error recovery poison type (suppresses cascading diagnostics).
    Error,
}

impl Ty {
    pub fn from_prim(p: PrimType) -> Self {
        match p {
            PrimType::U8 => Self::Int(Signedness::Unsigned, IntWidth::B8),
            PrimType::U16 => Self::Int(Signedness::Unsigned, IntWidth::B16),
            PrimType::U32 => Self::Int(Signedness::Unsigned, IntWidth::B32),
            PrimType::U64 => Self::Int(Signedness::Unsigned, IntWidth::B64),
            PrimType::Usize => Self::Int(Signedness::Unsigned, IntWidth::Ptr),
            PrimType::I8 => Self::Int(Signedness::Signed, IntWidth::B8),
            PrimType::I16 => Self::Int(Signedness::Signed, IntWidth::B16),
            PrimType::I32 => Self::Int(Signedness::Signed, IntWidth::B32),
            PrimType::I64 => Self::Int(Signedness::Signed, IntWidth::B64),
            PrimType::Isize => Self::Int(Signedness::Signed, IntWidth::Ptr),
            PrimType::Bool => Self::Bool,
            PrimType::Char => Self::Char,
            PrimType::Str => Self::Str,
            PrimType::Int => Self::MathInt,
            PrimType::Nat => Self::MathNat,
            PrimType::Prop => Self::Prop,
        }
    }

    pub const fn usize() -> Self {
        Self::Int(Signedness::Unsigned, IntWidth::Ptr)
    }

    pub const fn u32() -> Self {
        Self::Int(Signedness::Unsigned, IntWidth::B32)
    }

    pub fn is_machine_int(&self) -> bool {
        matches!(self, Self::Int(_, _))
    }

    pub fn is_math_int(&self) -> bool {
        matches!(self, Self::MathInt | Self::MathNat)
    }

    pub fn is_any_int(&self) -> bool {
        matches!(
            self,
            Self::Int(_, _) | Self::IntVar | Self::MathInt | Self::MathNat
        )
    }

    pub fn is_bool_or_prop(&self) -> bool {
        matches!(self, Self::Bool | Self::Prop)
    }

    /// Simultaneous type and const parameter substitution `self[type_args / type_params, const_args / const_params]`.
    pub fn subst(&self, type_args: &[Ty], const_args: &[ConstVal]) -> Ty {
        match self {
            Self::Param { index, .. } => type_args
                .get(*index as usize)
                .cloned()
                .unwrap_or_else(|| self.clone()),
            Self::Seq(e) => Self::Seq(Box::new(e.subst(type_args, const_args))),
            Self::Array(e, n) => Self::Array(
                Box::new(e.subst(type_args, const_args)),
                n.subst(const_args),
            ),
            Self::Slice(e) => Self::Slice(Box::new(e.subst(type_args, const_args))),
            Self::Tuple(elems) => Self::Tuple(
                elems
                    .iter()
                    .map(|e| e.subst(type_args, const_args))
                    .collect(),
            ),
            Self::Struct(id, targs, cargs) => Self::Struct(
                *id,
                targs
                    .iter()
                    .map(|a| a.subst(type_args, const_args))
                    .collect(),
                cargs.iter().map(|c| c.subst(const_args)).collect(),
            ),
            Self::StructView(id, targs, cargs) => Self::StructView(
                *id,
                targs
                    .iter()
                    .map(|a| a.subst(type_args, const_args))
                    .collect(),
                cargs.iter().map(|c| c.subst(const_args)).collect(),
            ),
            Self::Enum(id, targs, cargs) => Self::Enum(
                *id,
                targs
                    .iter()
                    .map(|a| a.subst(type_args, const_args))
                    .collect(),
                cargs.iter().map(|c| c.subst(const_args)).collect(),
            ),
            Self::EnumView(id, targs, cargs) => Self::EnumView(
                *id,
                targs
                    .iter()
                    .map(|a| a.subst(type_args, const_args))
                    .collect(),
                cargs.iter().map(|c| c.subst(const_args)).collect(),
            ),
            Self::Ref { is_mut, inner } => Self::Ref {
                is_mut: *is_mut,
                inner: Box::new(inner.subst(type_args, const_args)),
            },
            Self::RawPtr { is_mut, inner } => Self::RawPtr {
                is_mut: *is_mut,
                inner: Box::new(inner.subst(type_args, const_args)),
            },
            _ => self.clone(),
        }
    }

    /// Returns `true` if this type contains any unresolved `Ty::Param` or `ConstVal::Param`.
    pub fn has_param(&self) -> bool {
        match self {
            Self::Param { .. } => true,
            Self::Array(e, n) => e.has_param() || n.has_param(),
            Self::Seq(e)
            | Self::Slice(e)
            | Self::Ref { inner: e, .. }
            | Self::RawPtr { inner: e, .. } => e.has_param(),
            Self::Tuple(elems) => elems.iter().any(Self::has_param),
            Self::Struct(_, elems, cargs)
            | Self::StructView(_, elems, cargs)
            | Self::Enum(_, elems, cargs)
            | Self::EnumView(_, elems, cargs) => {
                elems.iter().any(Self::has_param) || cargs.iter().any(|c| c.has_param())
            }
            _ => false,
        }
    }

    /// Returns `true` if this type contains any erased specification-only sort
    /// (`int`, `nat`, `prop`, `seq<S>`, `StructView`, `EnumView`) and therefore cannot
    /// exist in compiled runtime (`Exec`) code.
    pub fn contains_spec_only(&self) -> bool {
        match self {
            Self::MathInt
            | Self::MathNat
            | Self::Prop
            | Self::Seq(_)
            | Self::StructView(_, _, _)
            | Self::EnumView(_, _, _) => true,
            Self::Array(e, _) | Self::Slice(e) => e.contains_spec_only(),
            Self::Ref { inner, .. } | Self::RawPtr { inner, .. } => inner.contains_spec_only(),
            Self::Tuple(elems) | Self::Struct(_, elems, _) | Self::Enum(_, elems, _) => {
                elems.iter().any(Self::contains_spec_only)
            }
            Self::Unit
            | Self::Never
            | Self::Bool
            | Self::Char
            | Self::Str
            | Self::Int(_, _)
            | Self::IntVar
            | Self::Param { .. }
            | Self::Error => false,
        }
    }

    /// Returns `true` if this type contains an exclusive mutable reference `&mut T`.
    /// Used to enforce Sigillum v0's constructive loan-restore boundary (no `&mut`
    /// inside struct fields, enum variants, generic type arguments, or return types).
    pub fn contains_mut_ref(&self) -> bool {
        match self {
            Self::Ref { is_mut: true, .. } => true,
            Self::Ref {
                is_mut: false,
                inner,
            } => inner.contains_mut_ref(),
            Self::Array(e, _) | Self::Slice(e) => e.contains_mut_ref(),
            Self::Tuple(elems)
            | Self::Struct(_, elems, _)
            | Self::StructView(_, elems, _)
            | Self::Enum(_, elems, _)
            | Self::EnumView(_, elems, _) => elems.iter().any(Self::contains_mut_ref),
            _ => false,
        }
    }

    /// Canonical logical view sort `τ#` produced by the postfix `@` operator,
    /// matching `TyExec.viewSort` in `lean/Sigillum/Types.lean`.
    pub fn view_sort(&self) -> Self {
        match self {
            Self::Unit | Self::Never => Self::Unit,
            Self::Bool => Self::Bool,
            Self::Char => Self::Char,
            Self::Str => Self::Seq(Box::new(Self::Char)),
            Self::Int(_, _) | Self::IntVar | Self::MathInt | Self::MathNat => Self::MathInt,
            Self::Prop => Self::Prop,
            Self::Seq(e) => Self::Seq(e.clone()),
            Self::Array(e, _) | Self::Slice(e) => Self::Seq(Box::new(e.view_sort())),
            Self::Tuple(elems) => Self::Tuple(elems.iter().map(Self::view_sort).collect()),
            Self::Param { index, name } => Self::Param {
                index: *index,
                name: *name,
            },
            Self::Struct(id, args, cargs) | Self::StructView(id, args, cargs) => Self::StructView(
                *id,
                args.iter().map(Self::view_sort).collect(),
                cargs.clone(),
            ),
            Self::Enum(id, args, cargs) | Self::EnumView(id, args, cargs) => Self::EnumView(
                *id,
                args.iter().map(Self::view_sort).collect(),
                cargs.clone(),
            ),
            Self::Ref { inner, .. } => inner.view_sort(),
            Self::RawPtr { .. } => Self::MathInt,
            Self::Error => Self::Error,
        }
    }

    /// Human-readable type name for diagnostics.
    pub fn display_with<FS, FE, FP>(
        &self,
        struct_name: &FS,
        enum_name: &FE,
        param_name: &FP,
    ) -> String
    where
        FS: Fn(StructId) -> String,
        FE: Fn(EnumId) -> String,
        FP: Fn(Symbol) -> String,
    {
        match self {
            Self::Unit => "()".into(),
            Self::Never => "!".into(),
            Self::Bool => "bool".into(),
            Self::Char => "char".into(),
            Self::Str => "str".into(),
            Self::Int(Signedness::Unsigned, IntWidth::B8) => "u8".into(),
            Self::Int(Signedness::Unsigned, IntWidth::B16) => "u16".into(),
            Self::Int(Signedness::Unsigned, IntWidth::B32) => "u32".into(),
            Self::Int(Signedness::Unsigned, IntWidth::B64) => "u64".into(),
            Self::Int(Signedness::Unsigned, IntWidth::Ptr) => "usize".into(),
            Self::Int(Signedness::Signed, IntWidth::B8) => "i8".into(),
            Self::Int(Signedness::Signed, IntWidth::B16) => "i16".into(),
            Self::Int(Signedness::Signed, IntWidth::B32) => "i32".into(),
            Self::Int(Signedness::Signed, IntWidth::B64) => "i64".into(),
            Self::Int(Signedness::Signed, IntWidth::Ptr) => "isize".into(),
            Self::IntVar => "{integer}".into(),
            Self::MathInt => "int".into(),
            Self::MathNat => "nat".into(),
            Self::Prop => "prop".into(),
            Self::Seq(e) => format!(
                "seq<{}>",
                e.display_with(struct_name, enum_name, param_name)
            ),
            Self::Array(e, n) => {
                format!(
                    "[{}; {}]",
                    e.display_with(struct_name, enum_name, param_name),
                    n.display_with(param_name)
                )
            }
            Self::Slice(e) => {
                format!("[{}]", e.display_with(struct_name, enum_name, param_name))
            }
            Self::Tuple(elems) => {
                let inner: Vec<String> = elems
                    .iter()
                    .map(|e| e.display_with(struct_name, enum_name, param_name))
                    .collect();
                format!("({})", inner.join(", "))
            }
            Self::Param { name, .. } => param_name(*name),
            Self::Struct(id, args, cargs) => {
                let base = struct_name(*id);
                if args.is_empty() && cargs.is_empty() {
                    base
                } else {
                    let mut rendered: Vec<String> = args
                        .iter()
                        .map(|a| a.display_with(struct_name, enum_name, param_name))
                        .collect();
                    rendered.extend(cargs.iter().map(|c| c.display_with(param_name)));
                    format!("{base}<{}>", rendered.join(", "))
                }
            }
            Self::StructView(id, args, cargs) => {
                let base = struct_name(*id);
                if args.is_empty() && cargs.is_empty() {
                    format!("{base}#")
                } else {
                    let mut rendered: Vec<String> = args
                        .iter()
                        .map(|a| a.display_with(struct_name, enum_name, param_name))
                        .collect();
                    rendered.extend(cargs.iter().map(|c| c.display_with(param_name)));
                    format!("{base}<{}>#", rendered.join(", "))
                }
            }
            Self::Enum(id, args, cargs) => {
                let base = enum_name(*id);
                if args.is_empty() && cargs.is_empty() {
                    base
                } else {
                    let mut rendered: Vec<String> = args
                        .iter()
                        .map(|a| a.display_with(struct_name, enum_name, param_name))
                        .collect();
                    rendered.extend(cargs.iter().map(|c| c.display_with(param_name)));
                    format!("{base}<{}>", rendered.join(", "))
                }
            }
            Self::EnumView(id, args, cargs) => {
                let base = enum_name(*id);
                if args.is_empty() && cargs.is_empty() {
                    format!("{base}#")
                } else {
                    let mut rendered: Vec<String> = args
                        .iter()
                        .map(|a| a.display_with(struct_name, enum_name, param_name))
                        .collect();
                    rendered.extend(cargs.iter().map(|c| c.display_with(param_name)));
                    format!("{base}<{}>#", rendered.join(", "))
                }
            }
            Self::Ref { is_mut, inner } => {
                if *is_mut {
                    format!(
                        "&mut {}",
                        inner.display_with(struct_name, enum_name, param_name)
                    )
                } else {
                    format!(
                        "&{}",
                        inner.display_with(struct_name, enum_name, param_name)
                    )
                }
            }
            Self::RawPtr { is_mut, inner } => {
                if *is_mut {
                    format!(
                        "*mut {}",
                        inner.display_with(struct_name, enum_name, param_name)
                    )
                } else {
                    format!(
                        "*const {}",
                        inner.display_with(struct_name, enum_name, param_name)
                    )
                }
            }
            Self::Error => "<error>".into(),
        }
    }
}

/// Round `offset` up to the next multiple of `align` (matches `Sigillum.alignUp`).
#[inline]
pub const fn align_up(offset: u64, align: u64) -> u64 {
    if align == 0 {
        offset
    } else {
        offset.div_ceil(align) * align
    }
}

/// Computed deterministic `repr(C)` layout for a struct or tuple.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    pub field_offsets: Vec<u64>,
}

/// Compute `repr(C)` layout for a sequence of field `(size, align)` pairs.
pub fn repr_c_layout(fields: &[(u64, u64)]) -> Layout {
    let mut offset = 0u64;
    let mut max_align = 1u64;
    let mut field_offsets = Vec::with_capacity(fields.len());

    for &(f_size, f_align) in fields {
        let a = f_align.max(1);
        offset = align_up(offset, a);
        field_offsets.push(offset);
        offset += f_size;
        if a > max_align {
            max_align = a;
        }
    }

    let size = align_up(offset, max_align);
    Layout {
        size,
        align: max_align,
        field_offsets,
    }
}
