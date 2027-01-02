use diagnostics::{Diagnostic, DiagnosticBag, FileId, Span};

use crate::symbol::Interner;
use crate::token::{
    IntBase, IntSuffix, Token, TokenKind, is_reserved_future_keyword, lookup_keyword,
};

/// Tokenize a source file in a single deterministic `O(n)` pass.
///
/// Errors are recorded into `diags` and surfaced inline as [`TokenKind::Error`]
/// tokens so lexing never aborts on the first invalid character. Always ends
/// with a sentinel [`TokenKind::Eof`].
pub fn tokenize(
    file: FileId,
    src: &str,
    interner: &mut Interner,
    diags: &mut DiagnosticBag,
) -> Vec<Token> {
    let mut lexer = Lexer {
        file,
        src,
        bytes: src.as_bytes(),
        pos: 0,
        interner,
        diags,
    };
    lexer.run()
}

struct Lexer<'a> {
    file: FileId,
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    interner: &'a mut Interner,
    diags: &'a mut DiagnosticBag,
}

impl<'a> Lexer<'a> {
    fn run(&mut self) -> Vec<Token> {
        let mut tokens = Vec::with_capacity(self.bytes.len() / 4 + 1);
        loop {
            self.skip_whitespace();
            if self.is_eof() {
                let end = self.pos as u32;
                tokens.push(Token {
                    kind: TokenKind::Eof,
                    span: Span::point(self.file, end),
                });
                break;
            }
            if let Some(tok) = self.next_token() {
                tokens.push(tok);
            }
        }
        tokens
    }

    #[inline]
    fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    #[inline]
    fn peek(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    #[inline]
    fn span(&self, start: usize, end: usize) -> Span {
        Span::new(self.file, start as u32, end as u32)
    }

    fn emit_error(&mut self, code: &str, message: impl Into<String>, start: usize, end: usize) {
        self.diags
            .push(Diagnostic::error(message, self.span(start, end)).with_code(code));
    }

    fn skip_whitespace(&mut self) {
        while let Some(b) = self.peek(0) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn scan_bidi_in_slice(&mut self, start: usize, end: usize) {
        let slice = &self.src[start..end];
        for (rel_idx, ch) in slice.char_indices() {
            if is_bidi_control(ch) {
                let abs = start + rel_idx;
                self.emit_error(
                    "L0009",
                    format!(
                        "forbidden Unicode bidirectional control character `U+{:04X}`",
                        ch as u32
                    ),
                    abs,
                    abs + ch.len_utf8(),
                );
            }
        }
    }

    fn next_token(&mut self) -> Option<Token> {
        let start = self.pos;
        let b = self.peek(0)?;

        // Comments & doc comments
        if b == b'/' {
            match self.peek(1) {
                Some(b'/') => return self.lex_line_comment(),
                Some(b'*') => return self.lex_block_comment(),
                _ => {}
            }
        }

        // Byte literals & byte strings: b'...' / b"..."
        if b == b'b' {
            match self.peek(1) {
                Some(b'\'') => return Some(self.lex_byte_lit()),
                Some(b'"') => return Some(self.lex_byte_string_lit()),
                _ => {}
            }
        }

        // Identifiers & keywords
        if is_ident_start(b) {
            return Some(self.lex_ident_or_keyword());
        }

        // Integer literals
        if b.is_ascii_digit() {
            return Some(self.lex_int_lit());
        }

        // Lifetimes vs char literals
        if b == b'\'' {
            return Some(self.lex_lifetime_or_char());
        }

        // String literals
        if b == b'"' {
            return Some(self.lex_string_lit());
        }

        // Non-ASCII outside strings/comments
        if b >= 0x80 {
            let ch = self.src[self.pos..].chars().next().unwrap();
            let end = self.pos + ch.len_utf8();
            self.pos = end;
            if is_bidi_control(ch) {
                self.emit_error(
                    "L0009",
                    format!(
                        "forbidden Unicode bidirectional control character `U+{:04X}`",
                        ch as u32
                    ),
                    start,
                    end,
                );
            } else {
                self.emit_error(
                    "L0008",
                    format!(
                        "non-ASCII character `{ch}` is not allowed outside strings and comments"
                    ),
                    start,
                    end,
                );
            }
            return Some(Token {
                kind: TokenKind::Error,
                span: self.span(start, end),
            });
        }

        // Operators and punctuation (maximal munch)
        Some(self.lex_punct_or_op())
    }

    fn lex_line_comment(&mut self) -> Option<Token> {
        let start = self.pos;
        let doc_kind = match (self.peek(2), self.peek(3)) {
            (Some(b'/'), Some(b'/')) => None, // `////...` banner is plain comment
            (Some(b'/'), _) => Some(TokenKind::OuterDoc),
            (Some(b'!'), _) => Some(TokenKind::InnerDoc),
            _ => None,
        };

        self.pos += 2;
        while let Some(b) = self.peek(0) {
            if b == b'\n' || b == b'\r' {
                break;
            }
            self.pos += 1;
        }
        let end = self.pos;
        self.scan_bidi_in_slice(start, end);

        doc_kind.map(|kind| Token {
            kind,
            span: self.span(start, end),
        })
    }

    fn lex_block_comment(&mut self) -> Option<Token> {
        let start = self.pos;
        self.pos += 2; // consume `/*`
        let mut depth: u32 = 1;

        while depth > 0 && !self.is_eof() {
            if self.peek(0) == Some(b'/') && self.peek(1) == Some(b'*') {
                depth += 1;
                self.pos += 2;
            } else if self.peek(0) == Some(b'*') && self.peek(1) == Some(b'/') {
                depth -= 1;
                self.pos += 2;
            } else {
                self.pos += 1;
            }
        }

        let end = self.pos;
        self.scan_bidi_in_slice(start, end);

        if depth > 0 {
            self.emit_error("L0006", "unterminated block comment", start, end);
            Some(Token {
                kind: TokenKind::Error,
                span: self.span(start, end),
            })
        } else {
            None
        }
    }

    fn lex_ident_or_keyword(&mut self) -> Token {
        let start = self.pos;
        self.pos += 1;
        while let Some(b) = self.peek(0) {
            if is_ident_continue(b) {
                self.pos += 1;
            } else {
                break;
            }
        }
        let end = self.pos;
        let text = &self.src[start..end];

        let kind = if text == "_" {
            TokenKind::Underscore
        } else if text == "self" {
            TokenKind::KwSelf(self.interner.intern(text))
        } else if text == "Self" {
            TokenKind::KwSelfType(self.interner.intern(text))
        } else if let Some(kw) = lookup_keyword(text) {
            kw
        } else if is_reserved_future_keyword(text) {
            TokenKind::Reserved(self.interner.intern(text))
        } else {
            TokenKind::Ident(self.interner.intern(text))
        };

        Token {
            kind,
            span: self.span(start, end),
        }
    }

    fn lex_int_lit(&mut self) -> Token {
        let start = self.pos;
        let (base, mut has_digit) = if self.peek(0) == Some(b'0') {
            match self.peek(1) {
                Some(b'x') => {
                    self.pos += 2;
                    (IntBase::Hex, false)
                }
                Some(b'o') => {
                    self.pos += 2;
                    (IntBase::Oct, false)
                }
                Some(b'b') => {
                    self.pos += 2;
                    (IntBase::Bin, false)
                }
                _ => {
                    self.pos += 1;
                    (IntBase::Dec, true)
                }
            }
        } else {
            self.pos += 1;
            (IntBase::Dec, true)
        };

        while let Some(b) = self.peek(0) {
            if b == b'_' {
                self.pos += 1;
            } else if is_digit_in_base(b, base) {
                has_digit = true;
                self.pos += 1;
            } else {
                break;
            }
        }

        // Capture any immediately adjacent alphanumeric/underscore tail atomically.
        let tail_start = self.pos;
        while let Some(b) = self.peek(0) {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        let end = self.pos;

        if !has_digit {
            self.emit_error(
                "L0003",
                "integer literal has no valid digits after base prefix",
                start,
                end,
            );
            return Token {
                kind: TokenKind::Error,
                span: self.span(start, end),
            };
        }

        let suffix = if tail_start < end {
            let tail = &self.src[tail_start..end];
            match IntSuffix::parse(tail) {
                Some(suf) => Some(suf),
                None => {
                    self.emit_error(
                        "L0004",
                        format!("invalid integer literal suffix or digit `{tail}`"),
                        start,
                        end,
                    );
                    return Token {
                        kind: TokenKind::Error,
                        span: self.span(start, end),
                    };
                }
            }
        } else {
            None
        };

        Token {
            kind: TokenKind::IntLit { base, suffix },
            span: self.span(start, end),
        }
    }

    fn lex_lifetime_or_char(&mut self) -> Token {
        let start = self.pos;
        // `'\...` is always a character literal.
        if self.peek(1) == Some(b'\\') {
            return self.lex_char_lit();
        }

        // `'a` vs `'a'` vs `'ab'`
        if let Some(b1) = self.peek(1)
            && is_ident_start(b1)
        {
            if self.peek(2) == Some(b'\'') {
                return self.lex_char_lit();
            }
            let mut end = self.pos + 2;
            while let Some(&b) = self.bytes.get(end) {
                if is_ident_continue(b) {
                    end += 1;
                } else {
                    break;
                }
            }
            if self.bytes.get(end) == Some(&b'\'') {
                // Multi-char literal such as `'ab'` or `'static'`.
                self.pos = end + 1;
                self.emit_error(
                    "L0002",
                    "character literal may only contain one codepoint",
                    start,
                    self.pos,
                );
                return Token {
                    kind: TokenKind::Error,
                    span: self.span(start, self.pos),
                };
            }
            let name = &self.src[self.pos + 1..end];
            let sym = self.interner.intern(name);
            self.pos = end;
            return Token {
                kind: TokenKind::Lifetime(sym),
                span: self.span(start, end),
            };
        }

        self.lex_char_lit()
    }

    fn lex_char_lit(&mut self) -> Token {
        let start = self.pos;
        self.pos += 1; // consume opening `'`

        if self.peek(0) == Some(b'\'') {
            self.pos += 1;
            self.emit_error("L0001", "empty character literal", start, self.pos);
            return Token {
                kind: TokenKind::Error,
                span: self.span(start, self.pos),
            };
        }

        let ch = match self.peek(0) {
            None | Some(b'\n') | Some(b'\r') => {
                self.emit_error("L0001", "unterminated character literal", start, self.pos);
                return Token {
                    kind: TokenKind::Error,
                    span: self.span(start, self.pos),
                };
            }
            Some(b'\\') => match self.lex_char_escape(start) {
                Some(c) => c,
                None => {
                    self.recover_until_quote_or_nl(b'\'');
                    return Token {
                        kind: TokenKind::Error,
                        span: self.span(start, self.pos),
                    };
                }
            },
            Some(_) => {
                let c = self.src[self.pos..].chars().next().unwrap();
                let ch_start = self.pos;
                self.pos += c.len_utf8();
                if is_bidi_control(c) {
                    self.emit_error(
                        "L0009",
                        format!(
                            "forbidden Unicode bidirectional control character `U+{:04X}`",
                            c as u32
                        ),
                        ch_start,
                        self.pos,
                    );
                }
                c
            }
        };

        if self.peek(0) == Some(b'\'') {
            self.pos += 1;
            Token {
                kind: TokenKind::CharLit(ch),
                span: self.span(start, self.pos),
            }
        } else {
            self.recover_until_quote_or_nl(b'\'');
            self.emit_error(
                "L0002",
                "unterminated or multi-character literal",
                start,
                self.pos,
            );
            Token {
                kind: TokenKind::Error,
                span: self.span(start, self.pos),
            }
        }
    }

    fn lex_byte_lit(&mut self) -> Token {
        let start = self.pos;
        self.pos += 2; // consume `b'`

        if self.peek(0) == Some(b'\'') {
            self.pos += 1;
            self.emit_error("L0001", "empty byte literal", start, self.pos);
            return Token {
                kind: TokenKind::Error,
                span: self.span(start, self.pos),
            };
        }

        let val = match self.peek(0) {
            None | Some(b'\n') | Some(b'\r') => {
                self.emit_error("L0001", "unterminated byte literal", start, self.pos);
                return Token {
                    kind: TokenKind::Error,
                    span: self.span(start, self.pos),
                };
            }
            Some(b'\\') => match self.lex_byte_escape(start) {
                Some(v) => v,
                None => {
                    self.recover_until_quote_or_nl(b'\'');
                    return Token {
                        kind: TokenKind::Error,
                        span: self.span(start, self.pos),
                    };
                }
            },
            Some(b) if b.is_ascii() => {
                self.pos += 1;
                b
            }
            Some(_) => {
                self.recover_until_quote_or_nl(b'\'');
                self.emit_error(
                    "L0002",
                    "byte literal must contain a single ASCII character",
                    start,
                    self.pos,
                );
                return Token {
                    kind: TokenKind::Error,
                    span: self.span(start, self.pos),
                };
            }
        };

        if self.peek(0) == Some(b'\'') {
            self.pos += 1;
            Token {
                kind: TokenKind::ByteLit(val),
                span: self.span(start, self.pos),
            }
        } else {
            self.recover_until_quote_or_nl(b'\'');
            self.emit_error(
                "L0002",
                "unterminated or multi-byte literal",
                start,
                self.pos,
            );
            Token {
                kind: TokenKind::Error,
                span: self.span(start, self.pos),
            }
        }
    }

    fn lex_string_lit(&mut self) -> Token {
        let start = self.pos;
        self.pos += 1; // consume `"`
        let mut had_error = false;

        while let Some(b) = self.peek(0) {
            match b {
                b'"' => {
                    self.pos += 1;
                    self.scan_bidi_in_slice(start, self.pos);
                    return Token {
                        kind: if had_error {
                            TokenKind::Error
                        } else {
                            TokenKind::StringLit
                        },
                        span: self.span(start, self.pos),
                    };
                }
                b'\n' | b'\r' => break,
                b'\\' => {
                    if self.lex_char_escape(start).is_none() {
                        had_error = true;
                    }
                }
                _ => {
                    self.pos += 1;
                }
            }
        }

        self.scan_bidi_in_slice(start, self.pos);
        self.emit_error("L0007", "unterminated string literal", start, self.pos);
        Token {
            kind: TokenKind::Error,
            span: self.span(start, self.pos),
        }
    }

    fn lex_byte_string_lit(&mut self) -> Token {
        let start = self.pos;
        self.pos += 2; // consume `b"`
        let mut had_error = false;

        while let Some(b) = self.peek(0) {
            match b {
                b'"' => {
                    self.pos += 1;
                    return Token {
                        kind: if had_error {
                            TokenKind::Error
                        } else {
                            TokenKind::ByteStringLit
                        },
                        span: self.span(start, self.pos),
                    };
                }
                b'\n' | b'\r' => break,
                b'\\' => {
                    if self.lex_byte_escape(start).is_none() {
                        had_error = true;
                    }
                }
                b if b.is_ascii() => {
                    self.pos += 1;
                }
                _ => {
                    let ch = self.src[self.pos..].chars().next().unwrap();
                    let ch_start = self.pos;
                    self.pos += ch.len_utf8();
                    self.emit_error(
                        "L0008",
                        "non-ASCII character in byte string literal",
                        ch_start,
                        self.pos,
                    );
                    had_error = true;
                }
            }
        }

        self.emit_error("L0007", "unterminated byte string literal", start, self.pos);
        Token {
            kind: TokenKind::Error,
            span: self.span(start, self.pos),
        }
    }

    fn lex_char_escape(&mut self, _lit_start: usize) -> Option<char> {
        let esc_start = self.pos;
        self.pos += 1; // consume `\`
        let Some(esc) = self.peek(0) else {
            self.emit_error("L0001", "incomplete escape sequence", esc_start, self.pos);
            return None;
        };
        self.pos += 1;
        match esc {
            b'n' => Some('\n'),
            b'r' => Some('\r'),
            b't' => Some('\t'),
            b'\\' => Some('\\'),
            b'0' => Some('\0'),
            b'\'' => Some('\''),
            b'"' => Some('"'),
            b'x' => {
                let hi = self.peek(0).and_then(hex_val);
                let lo = self.peek(1).and_then(hex_val);
                match (hi, lo) {
                    (Some(h), Some(l)) if h <= 7 => {
                        self.pos += 2;
                        Some(((h << 4) | l) as char)
                    }
                    (Some(_), Some(_)) => {
                        self.pos += 2;
                        self.emit_error(
                            "L0001",
                            "ASCII hex escape `\\xNN` must be in range `\\x00..=\\x7F`",
                            esc_start,
                            self.pos,
                        );
                        None
                    }
                    _ => {
                        self.emit_error(
                            "L0001",
                            "invalid hex escape sequence",
                            esc_start,
                            self.pos,
                        );
                        None
                    }
                }
            }
            b'u' if self.peek(0) == Some(b'{') => {
                self.pos += 1; // consume `{`
                let digits_start = self.pos;
                while let Some(b) = self.peek(0) {
                    if b.is_ascii_hexdigit() {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let digits = &self.src[digits_start..self.pos];
                if self.peek(0) != Some(b'}') || digits.is_empty() || digits.len() > 6 {
                    if self.peek(0) == Some(b'}') {
                        self.pos += 1;
                    }
                    self.emit_error(
                        "L0001",
                        "invalid Unicode escape sequence `\\u{...}`",
                        esc_start,
                        self.pos,
                    );
                    return None;
                }
                self.pos += 1; // consume `}`
                let code = u32::from_str_radix(digits, 16).ok()?;
                match char::from_u32(code) {
                    Some(c) => Some(c),
                    None => {
                        self.emit_error(
                            "L0001",
                            format!("invalid Unicode scalar value `\\u{{{digits}}}`"),
                            esc_start,
                            self.pos,
                        );
                        None
                    }
                }
            }
            _ => {
                self.emit_error(
                    "L0001",
                    format!("unknown escape sequence `\\{}`", esc as char),
                    esc_start,
                    self.pos,
                );
                None
            }
        }
    }

    fn lex_byte_escape(&mut self, _lit_start: usize) -> Option<u8> {
        let esc_start = self.pos;
        self.pos += 1; // consume `\`
        let Some(esc) = self.peek(0) else {
            self.emit_error("L0001", "incomplete byte escape", esc_start, self.pos);
            return None;
        };
        self.pos += 1;
        match esc {
            b'n' => Some(b'\n'),
            b'r' => Some(b'\r'),
            b't' => Some(b'\t'),
            b'\\' => Some(b'\\'),
            b'0' => Some(b'\0'),
            b'\'' => Some(b'\''),
            b'"' => Some(b'"'),
            b'x' => {
                let hi = self.peek(0).and_then(hex_val);
                let lo = self.peek(1).and_then(hex_val);
                match (hi, lo) {
                    (Some(h), Some(l)) => {
                        self.pos += 2;
                        Some((h << 4) | l)
                    }
                    _ => {
                        self.emit_error(
                            "L0001",
                            "invalid byte hex escape sequence",
                            esc_start,
                            self.pos,
                        );
                        None
                    }
                }
            }
            _ => {
                self.emit_error(
                    "L0001",
                    format!("unknown byte escape `\\{}`", esc as char),
                    esc_start,
                    self.pos,
                );
                None
            }
        }
    }

    fn recover_until_quote_or_nl(&mut self, quote: u8) {
        while let Some(b) = self.peek(0) {
            if b == b'\n' || b == b'\r' {
                break;
            }
            self.pos += 1;
            if b == quote {
                break;
            }
        }
    }

    fn lex_punct_or_op(&mut self) -> Token {
        let start = self.pos;
        let b0 = self.bytes[self.pos];
        let b1 = self.peek(1);
        let b2 = self.peek(2);
        let b3 = self.peek(3);

        let (kind, len) = match (b0, b1, b2, b3) {
            // 4-byte operator
            (b'<', Some(b'='), Some(b'='), Some(b'>')) => (TokenKind::Iff, 4),

            // 3-byte operators
            (b'=', Some(b'='), Some(b'>'), _) => (TokenKind::Implies, 3),
            (b'<', Some(b'='), Some(b'='), _) => {
                self.pos += 3;
                self.emit_error(
                    "L0005",
                    "unknown operator `<==`; use `<==>` for equivalence or `==>` for implication",
                    start,
                    self.pos,
                );
                return Token {
                    kind: TokenKind::Error,
                    span: self.span(start, self.pos),
                };
            }
            (b'.', Some(b'.'), Some(b'='), _) => (TokenKind::DotDotEq, 3),
            (b'<', Some(b'<'), Some(b'='), _) => (TokenKind::ShlEq, 3),
            (b'>', Some(b'>'), Some(b'='), _) => (TokenKind::ShrEq, 3),

            // 2-byte operators & punctuation
            (b':', Some(b':'), _, _) => (TokenKind::ColonColon, 2),
            (b'-', Some(b'>'), _, _) => (TokenKind::Arrow, 2),
            (b'=', Some(b'>'), _, _) => (TokenKind::FatArrow, 2),
            (b'.', Some(b'.'), _, _) => (TokenKind::DotDot, 2),
            (b'=', Some(b'='), _, _) => (TokenKind::EqEq, 2),
            (b'!', Some(b'='), _, _) => (TokenKind::Ne, 2),
            (b'<', Some(b'='), _, _) => (TokenKind::Le, 2),
            (b'>', Some(b'='), _, _) => (TokenKind::Ge, 2),
            (b'&', Some(b'&'), _, _) => (TokenKind::AmpAmp, 2),
            (b'|', Some(b'|'), _, _) => (TokenKind::PipePipe, 2),
            (b'<', Some(b'<'), _, _) => (TokenKind::Shl, 2),
            (b'>', Some(b'>'), _, _) => (TokenKind::Shr, 2),
            (b'+', Some(b'='), _, _) => (TokenKind::PlusEq, 2),
            (b'-', Some(b'='), _, _) => (TokenKind::MinusEq, 2),
            (b'*', Some(b'='), _, _) => (TokenKind::StarEq, 2),
            (b'/', Some(b'='), _, _) => (TokenKind::SlashEq, 2),
            (b'%', Some(b'='), _, _) => (TokenKind::PercentEq, 2),
            (b'&', Some(b'='), _, _) => (TokenKind::AmpEq, 2),
            (b'|', Some(b'='), _, _) => (TokenKind::PipeEq, 2),
            (b'^', Some(b'='), _, _) => (TokenKind::CaretEq, 2),

            // 1-byte delimiters, punctuation & operators
            (b'(', _, _, _) => (TokenKind::LParen, 1),
            (b')', _, _, _) => (TokenKind::RParen, 1),
            (b'[', _, _, _) => (TokenKind::LBracket, 1),
            (b']', _, _, _) => (TokenKind::RBracket, 1),
            (b'{', _, _, _) => (TokenKind::LBrace, 1),
            (b'}', _, _, _) => (TokenKind::RBrace, 1),
            (b',', _, _, _) => (TokenKind::Comma, 1),
            (b';', _, _, _) => (TokenKind::Semi, 1),
            (b':', _, _, _) => (TokenKind::Colon, 1),
            (b'.', _, _, _) => (TokenKind::Dot, 1),
            (b'#', _, _, _) => (TokenKind::Pound, 1),
            (b'@', _, _, _) => (TokenKind::At, 1),
            (b'+', _, _, _) => (TokenKind::Plus, 1),
            (b'-', _, _, _) => (TokenKind::Minus, 1),
            (b'*', _, _, _) => (TokenKind::Star, 1),
            (b'/', _, _, _) => (TokenKind::Slash, 1),
            (b'%', _, _, _) => (TokenKind::Percent, 1),
            (b'&', _, _, _) => (TokenKind::Amp, 1),
            (b'|', _, _, _) => (TokenKind::Pipe, 1),
            (b'^', _, _, _) => (TokenKind::Caret, 1),
            (b'!', _, _, _) => (TokenKind::Bang, 1),
            (b'<', _, _, _) => (TokenKind::Lt, 1),
            (b'>', _, _, _) => (TokenKind::Gt, 1),
            (b'=', _, _, _) => (TokenKind::Eq, 1),

            // Unknown ASCII punctuation (e.g. `$`, `~`, `` ` ``, `?`, `\`)
            _ => {
                self.pos += 1;
                self.emit_error(
                    "L0008",
                    format!("unexpected character `{}`", b0 as char),
                    start,
                    self.pos,
                );
                return Token {
                    kind: TokenKind::Error,
                    span: self.span(start, self.pos),
                };
            }
        };

        self.pos += len;
        Token {
            kind,
            span: self.span(start, self.pos),
        }
    }
}

#[inline]
fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

#[inline]
fn is_digit_in_base(b: u8, base: IntBase) -> bool {
    match base {
        IntBase::Dec => b.is_ascii_digit(),
        IntBase::Hex => b.is_ascii_hexdigit(),
        IntBase::Oct => matches!(b, b'0'..=b'7'),
        IntBase::Bin => matches!(b, b'0' | b'1'),
    }
}

#[inline]
fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Returns `true` for Unicode bidirectional formatting controls (Trojan Source).
#[inline]
fn is_bidi_control(c: char) -> bool {
    matches!(
        c,
        '\u{202A}'..='\u{202E}'
            | '\u{2066}'..='\u{2069}'
            | '\u{061C}'
            | '\u{200E}'
            | '\u{200F}'
    )
}

/// Decode a raw lexed byte string literal slice (e.g. `b"hello\n\x00"`) into its
/// exact sequence of byte values.
///
/// Handles `\n`, `\r`, `\t`, `\\`, `\0`, `\'`, `\"`, `\xHH`, and raw ASCII bytes.
/// Never panics on malformed or truncated input.
pub fn decode_byte_string_lit(raw: &str) -> Vec<u8> {
    let inner = raw.strip_prefix("b\"").unwrap_or(raw);
    let inner = inner.strip_suffix('"').unwrap_or(inner);
    let bytes = inner.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 1;
            if i >= bytes.len() {
                break;
            }
            match bytes[i] {
                b'n' => {
                    out.push(b'\n');
                    i += 1;
                }
                b'r' => {
                    out.push(b'\r');
                    i += 1;
                }
                b't' => {
                    out.push(b'\t');
                    i += 1;
                }
                b'\\' => {
                    out.push(b'\\');
                    i += 1;
                }
                b'0' => {
                    out.push(b'\0');
                    i += 1;
                }
                b'\'' => {
                    out.push(b'\'');
                    i += 1;
                }
                b'"' => {
                    out.push(b'"');
                    i += 1;
                }
                b'x' => {
                    i += 1;
                    if i + 1 < bytes.len()
                        && let (Some(hi), Some(lo)) = (hex_val(bytes[i]), hex_val(bytes[i + 1]))
                    {
                        out.push((hi << 4) | lo);
                        i += 2;
                    }
                }
                other => {
                    out.push(other);
                    i += 1;
                }
            }
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    out
}

/// Decode a raw lexed string literal slice (e.g. `"hello\n\u{03BB}"`) into its
/// decoded UTF-8 [`String`].
///
/// Handles `\n`, `\r`, `\t`, `\\`, `\0`, `\'`, `\"`, `\xHH`, and `\u{...}`.
/// Never panics on malformed or truncated input.
pub fn decode_string_lit(raw: &str) -> String {
    let inner = raw.strip_prefix('"').unwrap_or(raw);
    let inner = inner.strip_suffix('"').unwrap_or(inner);
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        let Some(esc) = chars.next() else {
            break;
        };
        match esc {
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '\\' => out.push('\\'),
            '0' => out.push('\0'),
            '\'' => out.push('\''),
            '"' => out.push('"'),
            'x' => {
                if let (Some(c1), Some(c2)) = (chars.next(), chars.next())
                    && c1.is_ascii()
                    && c2.is_ascii()
                    && let (Some(hi), Some(lo)) = (hex_val(c1 as u8), hex_val(c2 as u8))
                {
                    out.push(((hi << 4) | lo) as char);
                }
            }
            'u' => {
                if chars.next() == Some('{') {
                    let mut digits = String::new();
                    for c in chars.by_ref() {
                        if c == '}' {
                            break;
                        }
                        digits.push(c);
                    }
                    if let Ok(code) = u32::from_str_radix(&digits, 16)
                        && let Some(decoded) = char::from_u32(code)
                    {
                        out.push(decoded);
                    }
                }
            }
            other => out.push(other),
        }
    }
    out
}
