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
    let mut diags = DiagnosticBag::new();
    let tokens = tokenize(file, src, interner, &mut diags);
    parse_tokens(src, tokens, diags)
}

/// Parse a pre-tokenized stream into an AST [`Program`] and collected diagnostics.
pub fn parse_tokens(
    src: &str,
    tokens: Vec<Token>,
    diags: DiagnosticBag,
) -> (Program, DiagnosticBag) {
    let mut parser = Parser::new(src, tokens, diags);
    let program = parser.parse_program();
    (program, parser.into_diagnostics())
}
