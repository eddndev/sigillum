use diagnostics::{Diagnostic, DiagnosticBag, ParseError, Span};
use lexer::{Symbol, Token, TokenKind};

use crate::ast::{ExprId, PrimType};
use crate::parser::tables::{kind_name, tok_display};

/// Maximum number of parser errors collected before aborting recovery.
pub(super) const MAX_ERRORS: usize = 20;

/// Controls whether `Ident { ... }` is parsed as a struct literal.
///
/// Set to `Disallowed` inside `if`/`while` conditions and `requires`/`ensures`/
/// `invariant`/`decreases` clauses so `{` unambiguously starts the body block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StructLitMode {
    Allowed,
    Disallowed,
}

pub(super) struct Parser<'a> {
    pub(super) src: &'a str,
    pub(super) tokens: Vec<Token>,
    pub(super) pos: usize,
    pub(super) block_depth: usize,
    pub(super) expr_depth: usize,
    pub(super) diags: DiagnosticBag,
    pub(super) error_count: usize,
    pub(super) next_expr_id: u32,
}

impl<'a> Parser<'a> {
    /// Fuzz-hardened recursion limits matching Achronyme's 64-level cap so
    /// adversarial nesting (`[[[...]]]`, `{{{...}}}`) can never overflow a
    /// 2 MiB test thread stack.
    pub(super) const MAX_EXPR_DEPTH: usize = 64;
    pub(super) const MAX_BLOCK_DEPTH: usize = 64;

    pub(super) fn new_with_base(
        src: &'a str,
        tokens: Vec<Token>,
        diags: DiagnosticBag,
        expr_id_base: u32,
    ) -> Self {
        let error_count = diags.error_count();
        Self {
            src,
            tokens,
            pos: 0,
            block_depth: 0,
            expr_depth: 0,
            diags,
            error_count,
            next_expr_id: expr_id_base,
        }
    }

    #[inline]
    pub(super) fn next_expr_id(&self) -> u32 {
        self.next_expr_id
    }

    pub(super) fn into_diagnostics(self) -> DiagnosticBag {
        self.diags
    }

    /// Allocate a fresh, unique non-zero [`ExprId`].
    #[inline]
    pub(super) fn alloc_expr_id(&mut self) -> ExprId {
        self.next_expr_id = self
            .next_expr_id
            .checked_add(1)
            .expect("parser allocated more than u32::MAX expression ids");
        ExprId::from_raw(self.next_expr_id)
    }

    // ========================================================================
    // Token cursor helpers
    // ========================================================================

    #[inline]
    pub(super) fn peek(&self) -> Token {
        self.tokens[self.pos]
    }

    #[inline]
    pub(super) fn peek_kind(&self) -> TokenKind {
        self.tokens[self.pos].kind
    }

    #[inline]
    pub(super) fn at(&self, kind: TokenKind) -> bool {
        self.peek_kind() == kind
    }

    #[inline]
    pub(super) fn lookahead(&self, n: usize) -> TokenKind {
        self.tokens
            .get(self.pos + n)
            .map(|t| t.kind)
            .unwrap_or(TokenKind::Eof)
    }

    #[inline]
    pub(super) fn advance(&mut self) -> Token {
        let tok = self.tokens[self.pos];
        if tok.kind != TokenKind::Eof {
            self.pos += 1;
        }
        tok
    }

    #[inline]
    pub(super) fn eat(&mut self, kind: TokenKind) -> bool {
        if self.at(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    #[inline]
    pub(super) fn span(&self) -> Span {
        self.peek().span
    }

    #[inline]
    pub(super) fn prev_span(&self) -> Span {
        if self.pos > 0 {
            self.tokens[self.pos - 1].span
        } else {
            self.peek().span
        }
    }

    #[inline]
    pub(super) fn span_to_prev(&self, start: Span) -> Span {
        Span::from_to(start, self.prev_span())
    }

    #[inline]
    pub(super) fn slice(&self, span: Span) -> &'a str {
        &self.src[span.range()]
    }

    pub(super) fn expect(&mut self, kind: TokenKind) -> Result<Token, ParseError> {
        if self.at(kind) {
            Ok(self.advance())
        } else {
            let tok = self.peek();
            Err(ParseError::new(
                format!(
                    "expected `{}`, found `{}`",
                    kind_name(kind),
                    tok_display(self.src, tok)
                ),
                tok.span,
            ))
        }
    }

    pub(super) fn expect_ident(&mut self) -> Result<(Symbol, Span), ParseError> {
        let tok = self.peek();
        match tok.kind {
            TokenKind::Ident(sym) => {
                self.advance();
                Ok((sym, tok.span))
            }
            TokenKind::Reserved(_) => Err(ParseError::with_code(
                format!(
                    "`{}` is a reserved keyword for future versions",
                    self.slice(tok.span)
                ),
                "E0003",
                tok.span,
            )),
            _ => Err(ParseError::new(
                format!(
                    "expected identifier, found `{}`",
                    tok_display(self.src, tok)
                ),
                tok.span,
            )),
        }
    }

    // ========================================================================
    // Unambiguous 1-byte token peeling (`>>`, `>=`, `>>=`, `&&`)
    // ========================================================================

    /// Close a `<...>` generic list by consuming a leading `>` byte.
    ///
    /// Handles `Gt` (`>`), `Shr` (`>>` -> `Gt`), `Ge` (`>=` -> `Eq`), and
    /// `ShrEq` (`>>=` -> `Ge`) in-place without making the lexer context-sensitive.
    pub(super) fn expect_gt_in_generics(&mut self) -> Result<Span, ParseError> {
        let tok = self.peek();
        let s = tok.span;
        let first_gt = Span::new(s.file, s.start, s.start + 1);
        match tok.kind {
            TokenKind::Gt => {
                self.advance();
                Ok(s)
            }
            TokenKind::Shr => {
                self.tokens[self.pos] = Token {
                    kind: TokenKind::Gt,
                    span: Span::new(s.file, s.start + 1, s.end),
                };
                Ok(first_gt)
            }
            TokenKind::Ge => {
                self.tokens[self.pos] = Token {
                    kind: TokenKind::Eq,
                    span: Span::new(s.file, s.start + 1, s.end),
                };
                Ok(first_gt)
            }
            TokenKind::ShrEq => {
                self.tokens[self.pos] = Token {
                    kind: TokenKind::Ge,
                    span: Span::new(s.file, s.start + 1, s.end),
                };
                Ok(first_gt)
            }
            _ => Err(ParseError::new(
                format!("expected `>`, found `{}`", tok_display(self.src, tok)),
                s,
            )),
        }
    }

    /// Consume a single leading `&` byte in prefix position, peeling `&&` (`AmpAmp`)
    /// into `&` + remaining `&` so nested references (`&&T`, `&&mut x`) parse cleanly.
    pub(super) fn eat_leading_amp(&mut self) -> Option<Span> {
        let tok = self.peek();
        let s = tok.span;
        match tok.kind {
            TokenKind::Amp => {
                self.advance();
                Some(s)
            }
            TokenKind::AmpAmp => {
                let first = Span::new(s.file, s.start, s.start + 1);
                self.tokens[self.pos] = Token {
                    kind: TokenKind::Amp,
                    span: Span::new(s.file, s.start + 1, s.end),
                };
                Some(first)
            }
            _ => None,
        }
    }

    // ========================================================================
    // Error recording & recovery
    // ========================================================================

    /// Record a parse error into `DiagnosticBag`. Returns `true` if `MAX_ERRORS` reached.
    pub(super) fn record_error(&mut self, err: ParseError) -> bool {
        self.diags.push(Diagnostic::from(err));
        self.error_count += 1;
        self.error_count >= MAX_ERRORS
    }

    /// Synchronize at top-level item boundaries.
    pub(super) fn synchronize_item(&mut self) {
        let start_pos = self.pos;
        loop {
            match self.peek_kind() {
                TokenKind::Eof => break,
                TokenKind::Semi => {
                    self.advance();
                    break;
                }
                TokenKind::RBrace => {
                    if self.block_depth > 0 {
                        break;
                    }
                    self.advance();
                    break;
                }
                TokenKind::OuterDoc
                | TokenKind::Pound
                | TokenKind::KwPub
                | TokenKind::KwFn
                | TokenKind::KwExtern
                | TokenKind::KwSealed
                | TokenKind::KwSpec
                | TokenKind::KwUnsafe
                | TokenKind::KwStruct
                | TokenKind::KwEnum
                | TokenKind::KwTrait
                | TokenKind::KwImpl
                | TokenKind::KwTheorem
                | TokenKind::KwAxiom
                | TokenKind::KwConst
                | TokenKind::KwType
                | TokenKind::KwMod
                | TokenKind::KwUse => {
                    if self.pos == start_pos {
                        self.advance();
                    } else {
                        break;
                    }
                }
                _ => {
                    self.advance();
                }
            }
        }
    }

    /// Synchronize inside a block at statement boundaries.
    pub(super) fn synchronize_stmt(&mut self) {
        let start_pos = self.pos;
        loop {
            match self.peek_kind() {
                TokenKind::Eof | TokenKind::RBrace => break,
                TokenKind::Semi => {
                    self.advance();
                    break;
                }
                TokenKind::KwLet
                | TokenKind::KwGhost
                | TokenKind::KwAssert
                | TokenKind::KwAssume
                | TokenKind::KwReturn
                | TokenKind::KwBreak
                | TokenKind::KwContinue
                | TokenKind::KwWhile
                | TokenKind::KwLoop
                | TokenKind::KwIf
                | TokenKind::KwMatch
                | TokenKind::KwProof => {
                    if self.pos == start_pos {
                        self.advance();
                    } else {
                        break;
                    }
                }
                _ => {
                    self.advance();
                }
            }
        }
    }

    /// Convert a primitive/spec type keyword token into [`PrimType`].
    pub(super) fn token_to_prim(kind: TokenKind) -> Option<PrimType> {
        Some(match kind {
            TokenKind::KwU8 => PrimType::U8,
            TokenKind::KwU16 => PrimType::U16,
            TokenKind::KwU32 => PrimType::U32,
            TokenKind::KwU64 => PrimType::U64,
            TokenKind::KwUsize => PrimType::Usize,
            TokenKind::KwI8 => PrimType::I8,
            TokenKind::KwI16 => PrimType::I16,
            TokenKind::KwI32 => PrimType::I32,
            TokenKind::KwI64 => PrimType::I64,
            TokenKind::KwIsize => PrimType::Isize,
            TokenKind::KwBool => PrimType::Bool,
            TokenKind::KwChar => PrimType::Char,
            TokenKind::KwStr => PrimType::Str,
            TokenKind::KwInt => PrimType::Int,
            TokenKind::KwNat => PrimType::Nat,
            TokenKind::KwProp => PrimType::Prop,
            _ => return None,
        })
    }
}
