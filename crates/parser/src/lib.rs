//! Hand-written Pratt and recursive-descent parser for Sigillum v0.
//!
//! Carries over Achronyme's clean Pratt engine (`parse_expr_bp`, dense `ExprId`
//! allocation, fuzz-hardened recursion guards, multi-error recovery) while
//! adding Sigillum's zero-copy tokens, unambiguous `<...>`/`>>` and `&&` peeling,
//! `StructLitMode`, and first-class contracts/proofs/specs.

pub mod ast;
mod parser;

pub use ast::{
    AssignOp, Attribute, AxiomDecl, BinOp, Block, ConstDecl, ContractClause, ElseBranch, EnumDecl,
    EnumVariant, Expr, ExprId, ExternBlockDecl, ExternFnDecl, FnDecl, FnKind, GenericArg,
    GenericParam, ImplDecl, Item, MatchArm, ModDecl, Param, Pattern, PrimType, Program,
    QuantBinder, QuantifierKind, SelfReceiver, Stmt, StructDecl, StructField, StructLitField,
    TheoremDecl, TraitBound, TraitDecl, TraitLawDecl, TraitMethodDecl, TypeAliasDecl, TypeExpr,
    UnaryOp, UseDecl, UseTree, Visibility,
};
pub use parser::{parse_source, parse_source_with_base, parse_tokens, parse_tokens_with_base};
