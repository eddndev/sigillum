//! Unified static semantic analysis for Sigillum v0:
//! 1. Top-level name resolution & `repr(C)` layout/copy validation (`symbols`).
//! 2. Modal world checking (`Exec`/`Spec`/`Proof`, all 5 non-interference rules),
//!    strict static typing (zero implicit coercions), and affine ownership /
//!    borrowing (`checker`) — mirroring `lean/Sigillum/Typing.lean`.

pub mod checker;
pub mod symbols;
pub mod ty;

use diagnostics::{DiagnosticBag, SourceProvider};
use lexer::Interner;
use parser::Program;

pub use symbols::{
    AdtOwner, AxiomSig, ConstParamDef, ConstSig, DefId, EnumDef, EnumLayout, ExternFnSig, FnSig,
    GenericParamKind, InherentMethod, LocalInfo, ModuleDef, ParamSig, ResolvedPath,
    ResolvedTraitImpl, ScopeEntry, SemaResult, StructDef, StructFieldDef, SymbolTable, TheoremSig,
    TraitDef, TraitImplDef, TraitLawSig, TraitMethodSig, TypeAliasDef, TypeParamDef, VariantDef,
};
pub use ty::{
    AxiomId, ConstId, ConstVal, EnumId, ExternFnId, FnId, IntWidth, Layout, LocalId, Mode,
    ModuleId, PtrWidth, Signedness, StructId, TheoremId, TraitId, TraitImplId, Ty, TypeAliasId,
    align_up, repr_c_layout,
};

/// Run full semantic analysis (Pass 1 + Pass 2) on a parsed [`Program`].
///
/// Produces a [`SemaResult`] with dense side-tables keyed by `ExprId` while
/// leaving the AST completely immutable.
pub fn analyze_program<S: SourceProvider + ?Sized>(
    program: &Program,
    sources: &S,
    interner: &Interner,
    diags: &mut DiagnosticBag,
) -> SemaResult {
    let provider: &dyn SourceProvider = &sources;
    let symbols = symbols::collect_items(program, provider, interner, diags);
    checker::check_program(program, symbols, provider, interner, diags)
}
