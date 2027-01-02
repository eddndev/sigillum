//! Bare-metal erased Mid-level IR (CFG) and reference interpreter oracle for Sigillum v0.

pub mod interp;
pub mod lower;
pub mod mir;

pub use interp::{
    DEFAULT_STEP_BUDGET, MAX_CALL_DEPTH, MirAddr, MirValue, PlaceElem, eval_fn, eval_fn_with_io,
};
pub use lower::{MAX_MONO_INSTANCES, erase_and_lower, mangle_mono_name};
pub use mir::{
    BasicBlock, BlockId, LocalId, MirBinOp, MirEnumDef, MirEnumId, MirExternFn, MirFn,
    MirLocalDecl, MirParamAttr, MirProgram, MirStmt, MirStructDef, MirStructId, MirTy, MirUnaryOp,
    MirVariantDef, Operand, Rvalue, Terminator,
};
