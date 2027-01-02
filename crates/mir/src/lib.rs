//! Bare-metal erased Mid-level IR (CFG) and reference interpreter oracle for Sigillum v0.

pub mod interp;
pub mod lower;
pub mod mir;

pub use interp::{DEFAULT_STEP_BUDGET, MirValue, eval_fn};
pub use lower::erase_and_lower;
pub use mir::{
    BasicBlock, BlockId, LocalId, MirBinOp, MirFn, MirLocalDecl, MirProgram, MirStmt, MirTy,
    MirUnaryOp, Operand, Rvalue, Terminator,
};
