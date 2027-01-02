//! Bare-metal Mid-level IR (CFG) after Proof Erasure.
//!
//! Completely free of `Spec`, `Proof`, `ghost`, contracts, and redundant bounds
//! checks. Every verified arithmetic op carries `no_wrap = true` (`nuw`/`nsw`).

use sema::{PtrWidth, Signedness, Ty};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BlockId(pub u32);

/// Physical bare-metal type in MIR (zero erased specification sorts).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MirTy {
    Void,
    Bool,
    Int { signed: bool, bits: u16 },
    Ptr,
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
            Ty::Ref { .. } | Ty::RawPtr { .. } => Self::Ptr,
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    pub functions: Vec<MirFn>,
}
