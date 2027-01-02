pub(crate) mod core;
mod exprs;
mod items;
pub(crate) mod tables;
mod types;

use diagnostics::{DiagnosticBag, FileId};
use lexer::{Interner, Token, tokenize};

use crate::ast::Program;
use crate::parser::core::Parser;

/// Lex and parse a source buffer into an AST [`Program`] and collected diagnostics.
pub fn parse_source(file: FileId, src: &str, interner: &mut Interner) -> (Program, DiagnosticBag) {
    let (program, diags, _) = parse_source_with_base(file, src, interner, 0);
    (program, diags)
}

/// Lex and parse a source buffer starting `ExprId` allocation above `expr_id_base`,
/// returning the parsed [`Program`], diagnostics, and the highest allocated `ExprId` raw value.
pub fn parse_source_with_base(
    file: FileId,
    src: &str,
    interner: &mut Interner,
    expr_id_base: u32,
) -> (Program, DiagnosticBag, u32) {
    let mut diags = DiagnosticBag::new();
    let tokens = tokenize(file, src, interner, &mut diags);
    parse_tokens_with_base(src, tokens, diags, expr_id_base)
}

/// Parse a pre-tokenized stream into an AST [`Program`] and collected diagnostics.
pub fn parse_tokens(
    src: &str,
    tokens: Vec<Token>,
    diags: DiagnosticBag,
) -> (Program, DiagnosticBag) {
    let (program, diags, _) = parse_tokens_with_base(src, tokens, diags, 0);
    (program, diags)
}

/// Parse a pre-tokenized stream starting `ExprId` allocation above `expr_id_base`,
/// returning the parsed [`Program`], diagnostics, and the highest allocated `ExprId` raw value.
pub fn parse_tokens_with_base(
    src: &str,
    tokens: Vec<Token>,
    diags: DiagnosticBag,
    expr_id_base: u32,
) -> (Program, DiagnosticBag, u32) {
    let mut parser = Parser::new_with_base(src, tokens, diags, expr_id_base);
    let program = parser.parse_program();
    let next_expr_id = parser.next_expr_id();
    (program, parser.into_diagnostics(), next_expr_id)
}
