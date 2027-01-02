//! Bare-metal Mid-level IR (CFG) after Proof Erasure.
//!
//! Completely free of `Spec`, `Proof`, `ghost`, contracts, and redundant bounds
//! checks. Every verified arithmetic op carries `no_wrap = true` (`nuw`/`nsw`).

use sema::{PtrWidth, Signedness, Ty};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BlockId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MirStructId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MirEnumId(pub u32);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirStructDef {
    pub id: MirStructId,
    pub name: String,
    pub fields: Vec<(String, MirTy)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirVariantDef {
    pub name: String,
    pub fields: Vec<MirTy>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirEnumDef {
    pub id: MirEnumId,
    pub name: String,
    pub size: u64,
    pub align: u64,
    pub payload_size: u64,
    pub variants: Vec<MirVariantDef>,
}

/// Physical bare-metal type in MIR (zero erased specification sorts).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MirTy {
    Void,
    Bool,
    Int {
        signed: bool,
        bits: u16,
    },
    Ptr,
    /// Fat pointer `{ ptr, usize }` for `&[T]`, `&mut [T]`, and `&str`.
    Slice,
    Array(Box<MirTy>, u64),
    Tuple(Vec<MirTy>),
    Struct(MirStructId),
    Enum(MirEnumId),
}

impl MirTy {
    pub fn from_sema(ty: &Ty, ptr_width: PtrWidth) -> Self {
        match ty {
            Ty::Unit | Ty::Never => Self::Void,
            Ty::Bool => Self::Bool,
            Ty::Char => Self::Int {
                signed: false,
                bits: 32,
            },
            Ty::Int(sign, width) => Self::Int {
                signed: *sign == Signedness::Signed,
                bits: (width.bytes(ptr_width) * 8) as u16,
            },
            Ty::IntVar => Self::Int {
                signed: true,
                bits: 64,
            },
            Ty::Ref { inner, .. } => {
                if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                    Self::Slice
                } else {
                    Self::Ptr
                }
            }
            Ty::RawPtr { .. } => Self::Ptr,
            Ty::Array(elem, len) => Self::Array(Box::new(Self::from_sema(elem, ptr_width)), *len),
            Ty::Tuple(elems) => Self::Tuple(
                elems
                    .iter()
                    .map(|e| Self::from_sema(e, ptr_width))
                    .collect(),
            ),
            Ty::Struct(id) => Self::Struct(MirStructId(id.0)),
            Ty::Enum(id) => Self::Enum(MirEnumId(id.0)),
            _ => Self::Int {
                signed: false,
                bits: ptr_width.bits() as u16,
            },
        }
    }

    pub const fn usize(ptr_width: PtrWidth) -> Self {
        Self::Int {
            signed: false,
            bits: ptr_width.bits() as u16,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirLocalDecl {
    pub id: LocalId,
    pub name: String,
    pub ty: MirTy,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operand {
    Local(LocalId),
    ConstInt { value: i128, ty: MirTy },
    ConstBool(bool),
    Unit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MirUnaryOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MirBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rvalue {
    Use(Operand),
    Unary {
        op: MirUnaryOp,
        operand: Operand,
        ty: MirTy,
    },
    Binary {
        op: MirBinOp,
        lhs: Operand,
        rhs: Operand,
        ty: MirTy,
        /// `true` when VCGen proved no overflow (`nuw`/`nsw` in LLVM IR); `false` for `wrapping_*`.
        no_wrap: bool,
    },
    Cast {
        operand: Operand,
        from: MirTy,
        to: MirTy,
    },
    AddrOf(LocalId),
    LoadPtr {
        ptr: Operand,
        ty: MirTy,
    },
    Call {
        callee: String,
        args: Vec<Operand>,
        ret_ty: MirTy,
    },
    AggregateTuple {
        elems: Vec<Operand>,
        ty: MirTy,
    },
    AggregateArray {
        elems: Vec<Operand>,
        ty: MirTy,
    },
    ArrayRepeat {
        val: Operand,
        len: u64,
        ty: MirTy,
    },
    AggregateStruct {
        struct_id: MirStructId,
        fields: Vec<Operand>,
    },
    AggregateEnum {
        enum_id: MirEnumId,
        variant_idx: u32,
        fields: Vec<Operand>,
    },
    EnumTag {
        base: Operand,
        enum_id: MirEnumId,
    },
    EnumField {
        base: Operand,
        enum_id: MirEnumId,
        variant_idx: u32,
        field_idx: u32,
    },
    MakeSlice {
        data_ptr: Operand,
        len: Operand,
    },
    SlicePtr(Operand),
    SliceLen(Operand),
    Field {
        base: Operand,
        idx: u32,
    },
    IndexAddr {
        base: Operand,
        index: Operand,
        elem_ty: MirTy,
    },
    FieldAddr {
        base: Operand,
        container_ty: MirTy,
        idx: u32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MirStmt {
    Assign(LocalId, Rvalue),
    StorePtr {
        ptr: Operand,
        val: Operand,
        ty: MirTy,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Terminator {
    Goto(BlockId),
    Branch {
        cond: Operand,
        then_bb: BlockId,
        else_bb: BlockId,
    },
    Return(Option<Operand>),
    Unreachable,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BasicBlock {
    pub id: BlockId,
    pub stmts: Vec<MirStmt>,
    pub term: Terminator,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirFn {
    pub name: String,
    pub params: Vec<(LocalId, MirTy)>,
    pub ret_ty: MirTy,
    pub locals: Vec<MirLocalDecl>,
    pub blocks: Vec<BasicBlock>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirProgram {
    pub ptr_width: PtrWidth,
    pub structs: Vec<MirStructDef>,
    pub enums: Vec<MirEnumDef>,
    pub functions: Vec<MirFn>,
}
