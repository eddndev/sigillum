//! Unified static semantic analysis for Sigillum v0:
//! 1. Top-level name resolution & `repr(C)` layout/copy validation (`symbols`).
//! 2. Modal world checking (`Exec`/`Spec`/`Proof`, all 5 non-interference rules),
//!    strict static typing (zero implicit coercions), and affine ownership /
//!    borrowing (`checker`) — mirroring `lean/Sigillum/Typing.lean`.

pub mod checker;
pub mod symbols;
pub mod ty;

use diagnostics::DiagnosticBag;
use lexer::Interner;
use parser::Program;

pub use symbols::{
    AxiomSig, ConstSig, DefId, EnumDef, EnumLayout, FnSig, LocalInfo, ParamSig, SemaResult,
    StructDef, StructFieldDef, SymbolTable, TheoremSig, TypeAliasDef, TypeParamDef, VariantDef,
};
pub use ty::{
    AxiomId, ConstId, EnumId, FnId, IntWidth, Layout, LocalId, Mode, PtrWidth, Signedness,
    StructId, TheoremId, Ty, TypeAliasId, align_up, repr_c_layout,
};

/// Run full semantic analysis (Pass 1 + Pass 2) on a parsed [`Program`].
///
/// Produces a [`SemaResult`] with dense side-tables keyed by `ExprId` while
/// leaving the AST completely immutable.
pub fn analyze_program(
    program: &Program,
    src: &str,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> SemaResult {
    let symbols = symbols::collect_items(program, src, interner, diags);
    checker::check_program(program, symbols, src, interner, diags)
}
