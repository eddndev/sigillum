use diagnostics::ParseError;
use lexer::TokenKind;

use crate::ast::{GenericArg, GenericParam, TraitBound, TypeExpr};
use crate::parser::core::Parser;
use crate::parser::tables::tok_display;

impl Parser<'_> {
    /// Parse a type expression (`u64`, `&'a mut [u8]`, `seq<int>`, `(usize, bool)`, `*const T`, ...).
    pub(super) fn parse_type(&mut self) -> Result<TypeExpr, ParseError> {
        if self.expr_depth >= Self::MAX_EXPR_DEPTH {
            return Err(ParseError::new(
                format!("type nesting exceeds {} levels", Self::MAX_EXPR_DEPTH),
                self.span(),
            ));
        }
        self.expr_depth += 1;
        let res = self.parse_type_inner();
        self.expr_depth -= 1;
        res
    }

    fn parse_type_inner(&mut self) -> Result<TypeExpr, ParseError> {
        let start = self.span();

        // Reference `&'a? mut? T` (supports peeling `&&T` -> `&(&T)`).
        if let Some(amp_span) = self.eat_leading_amp() {
            let lifetime = match self.peek_kind() {
                TokenKind::Lifetime(sym) => {
                    self.advance();
                    Some(sym)
                }
                _ => None,
            };
            let is_mut = self.eat(TokenKind::KwMut);
            let inner = self.parse_type()?;
            let span = self.span_to_prev(amp_span);
            return Ok(TypeExpr::Ref {
                lifetime,
                is_mut,
                inner: Box::new(inner),
                span,
            });
        }

        // Raw pointer `*const T` or `*mut T`.
        if self.eat(TokenKind::Star) {
            let is_mut = if self.eat(TokenKind::KwMut) {
                true
            } else if self.eat(TokenKind::KwConst) {
                false
            } else {
                let tok = self.peek();
                return Err(ParseError::new(
                    format!(
                        "expected `const` or `mut` after `*` in raw pointer type, found `{}`",
                        tok_display(self.src, tok)
                    ),
                    tok.span,
                ));
            };
            let inner = self.parse_type()?;
            return Ok(TypeExpr::RawPtr {
                is_mut,
                inner: Box::new(inner),
                span: self.span_to_prev(start),
            });
        }

        // Never type `!`.
        if self.eat(TokenKind::Bang) {
            return Ok(TypeExpr::Never {
                span: self.span_to_prev(start),
            });
        }

        // Unit `()`, parenthesized `(T)`, or tuple `(T1, T2, ...)`.
        if self.eat(TokenKind::LParen) {
            if self.eat(TokenKind::RParen) {
                return Ok(TypeExpr::Unit {
                    span: self.span_to_prev(start),
                });
            }
            let first = self.parse_type()?;
            if self.eat(TokenKind::Comma) {
                let mut elems = vec![first];
                while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
                    elems.push(self.parse_type()?);
                    if !self.eat(TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(TokenKind::RParen)?;
                return Ok(TypeExpr::Tuple {
                    elems,
                    span: self.span_to_prev(start),
                });
            }
            self.expect(TokenKind::RParen)?;
            return Ok(first);
        }

        // Slice `[T]` or fixed-size array `[T; N]`.
        if self.eat(TokenKind::LBracket) {
            let elem = self.parse_type()?;
            if self.eat(TokenKind::Semi) {
                let len = self.parse_expr()?;
                self.expect(TokenKind::RBracket)?;
                return Ok(TypeExpr::Array {
                    elem: Box::new(elem),
                    len: Box::new(len),
                    span: self.span_to_prev(start),
                });
            }
            self.expect(TokenKind::RBracket)?;
            return Ok(TypeExpr::Slice {
                elem: Box::new(elem),
                span: self.span_to_prev(start),
            });
        }

        // Built-in mathematical sequence `seq<T>`.
        if self.eat(TokenKind::KwSeq) {
            self.expect(TokenKind::Lt)?;
            let elem = self.parse_type()?;
            let gt_span = self.expect_gt_in_generics()?;
            return Ok(TypeExpr::Seq {
                elem: Box::new(elem),
                span: start.merge(gt_span),
            });
        }

        // Reserved machine or spec primitive type.
        if let Some(prim) = Self::token_to_prim(self.peek_kind()) {
            let tok = self.advance();
            return Ok(TypeExpr::Primitive {
                prim,
                span: tok.span,
            });
        }

        // `Self` type inside an `impl` block or `struct` invariant.
        if let TokenKind::KwSelfType(_) = self.peek_kind() {
            let tok = self.advance();
            if self.at(TokenKind::Lt) {
                return Err(ParseError::new(
                    "`Self` does not accept generic arguments",
                    self.span(),
                ));
            }
            if self.at(TokenKind::ColonColon) {
                return Err(ParseError::new(
                    "associated types on `Self::...` are not supported in Sigillum v0",
                    self.span(),
                ));
            }
            return Ok(TypeExpr::SelfType { span: tok.span });
        }

        // Named path type `Foo`, `a::b::Foo<'a, u64, 16>`.
        if matches!(self.peek_kind(), TokenKind::Ident(_)) {
            let mut segments = Vec::new();
            let (first, _) = self.expect_ident()?;
            segments.push(first);
            while self.eat(TokenKind::ColonColon) {
                let (seg, _) = self.expect_ident()?;
                segments.push(seg);
            }
            let (generics, end_span) = if self.at(TokenKind::Lt) {
                let (args, gt) = self.parse_generic_args()?;
                (args, gt)
            } else {
                (Vec::new(), self.prev_span())
            };
            return Ok(TypeExpr::Path {
                segments,
                generics,
                span: start.merge(end_span),
            });
        }

        let tok = self.peek();
        Err(ParseError::new(
            format!("expected type, found `{}`", tok_display(self.src, tok)),
            tok.span,
        ))
    }

    /// Parse optional generic parameter list `<'a, T, const N: usize>`.
    pub(super) fn parse_optional_generic_params(
        &mut self,
    ) -> Result<Vec<GenericParam>, ParseError> {
        if !self.eat(TokenKind::Lt) {
            return Ok(Vec::new());
        }
        let mut params = Vec::new();
        while !self.at_generic_close() && !self.at(TokenKind::Eof) {
            let p_start = self.span();
            if let TokenKind::Lifetime(name) = self.peek_kind() {
                let tok = self.advance();
                params.push(GenericParam::Lifetime {
                    name,
                    span: tok.span,
                });
            } else if self.eat(TokenKind::KwConst) {
                let (name, _) = self.expect_ident()?;
                self.expect(TokenKind::Colon)?;
                let ty = self.parse_type()?;
                params.push(GenericParam::Const {
                    name,
                    ty,
                    span: self.span_to_prev(p_start),
                });
            } else {
                let (name, _sp) = self.expect_ident()?;
                let mut is_copy = false;
                let mut bounds = Vec::new();
                if self.eat(TokenKind::Colon) {
                    loop {
                        let b_start = self.span();
                        let mut path = Vec::new();
                        let (first, first_sp) = self.expect_ident()?;
                        path.push(first);
                        while self.eat(TokenKind::ColonColon) {
                            let (seg, _) = self.expect_ident()?;
                            path.push(seg);
                        }
                        let b_span = self.span_to_prev(b_start);
                        if path.len() == 1 && self.slice(first_sp) == "Copy" {
                            is_copy = true;
                        } else {
                            bounds.push(TraitBound { path, span: b_span });
                        }
                        if !self.eat(TokenKind::Plus) {
                            break;
                        }
                    }
                }
                params.push(GenericParam::Type {
                    name,
                    is_copy,
                    bounds,
                    span: self.span_to_prev(p_start),
                });
            }
            if !self.eat(TokenKind::Comma) {
                break;
            }
        }
        self.expect_gt_in_generics()?;
        Ok(params)
    }

    /// Parse a `<...>` generic argument list (used both in type paths and turbofish `::<...>`).
    ///
    /// Const generic arguments are strictly unambiguous: literals, `{ expr }` blocks,
    /// or simple identifiers (parsed as types when type-like, const exprs when literal/block).
    pub(super) fn parse_generic_args(
        &mut self,
    ) -> Result<(Vec<GenericArg>, diagnostics::Span), ParseError> {
        self.expect(TokenKind::Lt)?;
        let mut args = Vec::new();
        while !self.at_generic_close() && !self.at(TokenKind::Eof) {
            match self.peek_kind() {
                TokenKind::Lifetime(name) => {
                    let tok = self.advance();
                    args.push(GenericArg::Lifetime {
                        name,
                        span: tok.span,
                    });
                }
                TokenKind::LBrace
                | TokenKind::IntLit { .. }
                | TokenKind::BoolLit(_)
                | TokenKind::CharLit(_)
                | TokenKind::ByteLit(_)
                | TokenKind::Minus => {
                    let expr = self.parse_const_generic_arg()?;
                    args.push(GenericArg::Const(expr));
                }
                _ => {
                    let ty = self.parse_type()?;
                    args.push(GenericArg::Type(ty));
                }
            }
            if !self.eat(TokenKind::Comma) {
                break;
            }
        }
        let gt_span = self.expect_gt_in_generics()?;
        Ok((args, gt_span))
    }

    fn parse_const_generic_arg(&mut self) -> Result<crate::ast::Expr, ParseError> {
        match self.peek_kind() {
            TokenKind::LBrace => self.parse_block_expr(),
            _ => self.parse_atom_only(),
        }
    }

    #[inline]
    fn at_generic_close(&self) -> bool {
        matches!(
            self.peek_kind(),
            TokenKind::Gt | TokenKind::Shr | TokenKind::Ge | TokenKind::ShrEq
        )
    }
}
