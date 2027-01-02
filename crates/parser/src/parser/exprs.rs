use diagnostics::ParseError;
use lexer::{IntBase, TokenKind};

use crate::ast::{
    ElseBranch, Expr, GenericArg, MatchArm, Pattern, QuantBinder, QuantifierKind, StructLitField,
    UnaryOp,
};
use crate::parser::core::{Parser, StructLitMode};
use crate::parser::tables::{
    CAST_L_BP, NonAssocGroup, POSTFIX_L_BP, PREFIX_R_BP, QUANTIFIER_R_BP, infix_bp,
    non_assoc_group, tok_display, token_to_assign_op, token_to_binop,
};

impl Parser<'_> {
    // ========================================================================
    // Pratt Expression Parser (modeled directly on Achronyme's Pratt engine)
    // ========================================================================

    pub(super) fn parse_expr(&mut self) -> Result<Expr, ParseError> {
        self.parse_expr_bp(0, StructLitMode::Allowed)
    }

    /// Parse an expression where `Ident { ... }` is disallowed as a struct literal
    /// (conditions of `if`/`while` and `requires`/`ensures`/`invariant`/`decreases`).
    pub(super) fn parse_expr_no_struct(&mut self) -> Result<Expr, ParseError> {
        self.parse_expr_bp(0, StructLitMode::Disallowed)
    }

    /// Parse a single literal or unary-negated literal for const-generic arguments.
    pub(super) fn parse_atom_only(&mut self) -> Result<Expr, ParseError> {
        if self.at(TokenKind::Minus) {
            let start = self.span();
            self.advance();
            let operand = self.parse_atom(StructLitMode::Disallowed)?;
            let id = self.alloc_expr_id();
            return Ok(Expr::Unary {
                id,
                op: UnaryOp::Neg,
                operand: Box::new(operand),
                span: self.span_to_prev(start),
            });
        }
        self.parse_atom(StructLitMode::Disallowed)
    }

    fn parse_expr_bp(&mut self, min_bp: u8, mode: StructLitMode) -> Result<Expr, ParseError> {
        if self.expr_depth >= Self::MAX_EXPR_DEPTH {
            return Err(ParseError::new(
                format!("expression nesting exceeds {} levels", Self::MAX_EXPR_DEPTH),
                self.span(),
            ));
        }
        self.expr_depth += 1;
        let result = self.parse_expr_bp_inner(min_bp, mode);
        self.expr_depth -= 1;
        result
    }

    fn parse_expr_bp_inner(&mut self, min_bp: u8, mode: StructLitMode) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_prefix(mode)?;

        loop {
            // Postfix operators (Level 17: call, index, field/method/tuple, logical view `@`)
            match self.peek_kind() {
                TokenKind::LParen if POSTFIX_L_BP >= min_bp => {
                    lhs = self.parse_call(lhs)?;
                    continue;
                }
                TokenKind::LBracket if POSTFIX_L_BP >= min_bp => {
                    lhs = self.parse_index(lhs)?;
                    continue;
                }
                TokenKind::Dot if POSTFIX_L_BP >= min_bp => {
                    lhs = self.parse_dot(lhs)?;
                    continue;
                }
                TokenKind::At if POSTFIX_L_BP >= min_bp => {
                    let start = lhs.span();
                    let at_tok = self.advance();
                    let id = self.alloc_expr_id();
                    lhs = Expr::View {
                        id,
                        expr: Box::new(lhs),
                        span: start.merge(at_tok.span),
                    };
                    continue;
                }
                // Level 15: Checked machine cast `expr as Type`
                TokenKind::KwAs if CAST_L_BP >= min_bp => {
                    let start = lhs.span();
                    self.advance();
                    let ty = self.parse_type()?;
                    let id = self.alloc_expr_id();
                    lhs = Expr::Cast {
                        id,
                        expr: Box::new(lhs),
                        ty,
                        span: self.span_to_prev(start),
                    };
                    continue;
                }
                _ => {}
            }

            // Infix operators (Levels 1..14)
            let op_kind = self.peek_kind();
            if let Some((l_bp, r_bp)) = infix_bp(op_kind) {
                if l_bp < min_bp {
                    break;
                }
                let start = lhs.span();
                let op_tok = self.advance();
                let group = non_assoc_group(op_tok.kind);

                // Range operators `..` and `..=` may omit their RHS (e.g. `buf[i..]`).
                if matches!(op_tok.kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                    let inclusive = op_tok.kind == TokenKind::DotDotEq;
                    let end = if self.can_start_expr() {
                        Some(Box::new(self.parse_expr_bp(r_bp, mode)?))
                    } else if inclusive {
                        let tok = self.peek();
                        return Err(ParseError::new(
                            format!(
                                "inclusive range `..=` requires an upper bound, found `{}`",
                                tok_display(self.src, tok)
                            ),
                            tok.span,
                        ));
                    } else {
                        None
                    };
                    let id = self.alloc_expr_id();
                    lhs = Expr::Range {
                        id,
                        start: Some(Box::new(lhs)),
                        end,
                        inclusive,
                        span: self.span_to_prev(start),
                    };
                } else if let Some(assign_op) = token_to_assign_op(op_tok.kind) {
                    let rhs = self.parse_expr_bp(r_bp, mode)?;
                    let id = self.alloc_expr_id();
                    lhs = Expr::Assign {
                        id,
                        op: assign_op,
                        target: Box::new(lhs),
                        value: Box::new(rhs),
                        span: self.span_to_prev(start),
                    };
                } else {
                    let rhs = self.parse_expr_bp(r_bp, mode)?;
                    let id = self.alloc_expr_id();
                    lhs = Expr::Binary {
                        id,
                        op: token_to_binop(op_tok.kind),
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        span: self.span_to_prev(start),
                    };
                }

                // Enforce non-associative groups immediately (`E0010`).
                if let Some(g) = group
                    && non_assoc_group(self.peek_kind()) == Some(g)
                {
                    let next = self.peek();
                    let msg = match g {
                        NonAssocGroup::Comparison => {
                            "comparison operators cannot be chained; use `&&` to combine: `a < b && b < c`"
                        }
                        NonAssocGroup::Iff => {
                            "equivalence operator `<==>` cannot be chained; parenthesize explicitly"
                        }
                        NonAssocGroup::Assign => "assignment operators cannot be chained",
                        NonAssocGroup::Range => "range operators cannot be chained",
                    };
                    return Err(ParseError::with_code(msg, "E0010", next.span));
                }

                continue;
            }

            break;
        }

        Ok(lhs)
    }

    fn parse_prefix(&mut self, mode: StructLitMode) -> Result<Expr, ParseError> {
        let start = self.span();

        // Prefix reference `&e`, `&mut e`, and peeled `&&e` / `&&mut e`.
        if let Some(amp_span) = self.eat_leading_amp() {
            let op = if self.eat(TokenKind::KwMut) {
                UnaryOp::RefMut
            } else {
                UnaryOp::Ref
            };
            let operand = self.parse_expr_bp(PREFIX_R_BP, mode)?;
            let id = self.alloc_expr_id();
            return Ok(Expr::Unary {
                id,
                op,
                operand: Box::new(operand),
                span: self.span_to_prev(amp_span),
            });
        }

        match self.peek_kind() {
            TokenKind::Minus | TokenKind::Bang | TokenKind::Star => {
                let op_tok = self.advance();
                let op = match op_tok.kind {
                    TokenKind::Minus => UnaryOp::Neg,
                    TokenKind::Bang => UnaryOp::Not,
                    TokenKind::Star => UnaryOp::Deref,
                    _ => unreachable!(),
                };
                let operand = self.parse_expr_bp(PREFIX_R_BP, mode)?;
                let id = self.alloc_expr_id();
                Ok(Expr::Unary {
                    id,
                    op,
                    operand: Box::new(operand),
                    span: self.span_to_prev(start),
                })
            }

            // Prefix range `..end`, `..=end`, or full range `..`.
            TokenKind::DotDot | TokenKind::DotDotEq => {
                let tok = self.advance();
                let inclusive = tok.kind == TokenKind::DotDotEq;
                let end = if self.can_start_expr() {
                    Some(Box::new(self.parse_expr_bp(5, mode)?))
                } else if inclusive {
                    let next = self.peek();
                    return Err(ParseError::new(
                        format!(
                            "inclusive range `..=` requires an upper bound, found `{}`",
                            tok_display(self.src, next)
                        ),
                        next.span,
                    ));
                } else {
                    None
                };
                let id = self.alloc_expr_id();
                Ok(Expr::Range {
                    id,
                    start: None,
                    end,
                    inclusive,
                    span: self.span_to_prev(start),
                })
            }

            // Prefix quantifiers: `forall(x: T, ...) body` and `exists(x: T, ...) body`.
            TokenKind::KwForall | TokenKind::KwExists => self.parse_quantifier(mode),

            _ => self.parse_atom(mode),
        }
    }

    fn parse_quantifier(&mut self, mode: StructLitMode) -> Result<Expr, ParseError> {
        let start = self.span();
        let kind = match self.advance().kind {
            TokenKind::KwForall => QuantifierKind::Forall,
            TokenKind::KwExists => QuantifierKind::Exists,
            _ => unreachable!(),
        };
        self.expect(TokenKind::LParen)?;
        let mut binders = Vec::new();
        while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
            let b_start = self.span();
            let (name, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let ty = self.parse_type()?;
            binders.push(QuantBinder {
                name,
                ty,
                span: self.span_to_prev(b_start),
            });
            if !self.eat(TokenKind::Comma) {
                break;
            }
        }
        if binders.is_empty() {
            return Err(ParseError::new(
                "quantifier requires at least one bound variable `(x: Type)`",
                self.span(),
            ));
        }
        self.expect(TokenKind::RParen)?;
        let body = self.parse_expr_bp(QUANTIFIER_R_BP, mode)?;
        let id = self.alloc_expr_id();
        Ok(Expr::Quantifier {
            id,
            kind,
            binders,
            body: Box::new(body),
            span: self.span_to_prev(start),
        })
    }

    fn parse_atom(&mut self, mode: StructLitMode) -> Result<Expr, ParseError> {
        let start = self.span();
        match self.peek_kind() {
            TokenKind::IntLit { base, suffix } => {
                let tok = self.advance();
                let id = self.alloc_expr_id();
                Ok(Expr::IntLit {
                    id,
                    base,
                    suffix,
                    span: tok.span,
                })
            }
            TokenKind::BoolLit(value) => {
                let tok = self.advance();
                let id = self.alloc_expr_id();
                Ok(Expr::BoolLit {
                    id,
                    value,
                    span: tok.span,
                })
            }
            TokenKind::CharLit(value) => {
                let tok = self.advance();
                let id = self.alloc_expr_id();
                Ok(Expr::CharLit {
                    id,
                    value,
                    span: tok.span,
                })
            }
            TokenKind::ByteLit(value) => {
                let tok = self.advance();
                let id = self.alloc_expr_id();
                Ok(Expr::ByteLit {
                    id,
                    value,
                    span: tok.span,
                })
            }
            TokenKind::StringLit => {
                let tok = self.advance();
                let id = self.alloc_expr_id();
                Ok(Expr::StringLit { id, span: tok.span })
            }
            TokenKind::ByteStringLit => {
                let tok = self.advance();
                let id = self.alloc_expr_id();
                Ok(Expr::ByteStringLit { id, span: tok.span })
            }
            TokenKind::KwResult => {
                let tok = self.advance();
                let id = self.alloc_expr_id();
                Ok(Expr::Result { id, span: tok.span })
            }
            TokenKind::KwOld => {
                self.advance();
                self.expect(TokenKind::LParen)?;
                let inner = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                let id = self.alloc_expr_id();
                Ok(Expr::Old {
                    id,
                    expr: Box::new(inner),
                    span: self.span_to_prev(start),
                })
            }
            TokenKind::KwSelf(sym) => {
                let tok = self.advance();
                let id = self.alloc_expr_id();
                Ok(Expr::Path {
                    id,
                    segments: vec![sym],
                    generics: Vec::new(),
                    span: tok.span,
                })
            }
            TokenKind::Ident(_) | TokenKind::KwSelfType(_) => self.parse_path_or_struct_lit(mode),
            TokenKind::LParen => self.parse_paren_or_tuple(),
            TokenKind::LBracket => self.parse_array_lit(),
            TokenKind::LBrace => self.parse_block_expr(),
            TokenKind::KwProof => self.parse_proof_block_expr(),
            TokenKind::KwUnsafe => self.parse_unsafe_block_expr(),
            TokenKind::KwIf => self.parse_if_expr(),
            TokenKind::KwWhile => self.parse_while_expr(),
            TokenKind::KwLoop => self.parse_loop_expr(),
            TokenKind::KwMatch => self.parse_match_expr(),
            TokenKind::Error => {
                let tok = self.advance();
                let id = self.alloc_expr_id();
                Ok(Expr::Error { id, span: tok.span })
            }
            _ => {
                let tok = self.peek();
                Err(ParseError::new(
                    format!(
                        "expected expression, found `{}`",
                        tok_display(self.src, tok)
                    ),
                    tok.span,
                ))
            }
        }
    }

    fn parse_path_or_struct_lit(&mut self, mode: StructLitMode) -> Result<Expr, ParseError> {
        let start = self.span();
        let first = match self.peek_kind() {
            TokenKind::KwSelfType(sym) => {
                self.advance();
                sym
            }
            _ => self.expect_ident()?.0,
        };
        let mut segments = vec![first];
        let mut generics: Vec<GenericArg> = Vec::new();
        let mut seen_generics = false;
        let mut end_span = self.prev_span();

        while self.at(TokenKind::ColonColon) {
            if self.lookahead(1) == TokenKind::Lt {
                if seen_generics {
                    return Err(ParseError::new(
                        "duplicate turbofish `::<...>` in path",
                        self.span(),
                    ));
                }
                // Turbofish `::<...>`
                self.advance(); // consume `::`
                let (args, gt) = self.parse_generic_args()?;
                generics = args;
                seen_generics = true;
                end_span = gt;
                continue;
            }
            self.advance(); // consume `::`
            let (seg, sp) = self.expect_ident()?;
            segments.push(seg);
            end_span = sp;
        }

        if mode == StructLitMode::Allowed && self.at(TokenKind::LBrace) {
            self.advance(); // consume `{`
            let mut fields = Vec::new();
            while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
                let f_start = self.span();
                let (name, name_sp) = self.expect_ident()?;
                let value = if self.eat(TokenKind::Colon) {
                    self.parse_expr()?
                } else {
                    // Field shorthand: `Point { x, y }`
                    let id = self.alloc_expr_id();
                    Expr::Path {
                        id,
                        segments: vec![name],
                        generics: Vec::new(),
                        span: name_sp,
                    }
                };
                fields.push(StructLitField {
                    name,
                    value,
                    span: self.span_to_prev(f_start),
                });
                if !self.eat(TokenKind::Comma) {
                    break;
                }
            }
            let rbrace = self.expect(TokenKind::RBrace)?;
            let id = self.alloc_expr_id();
            return Ok(Expr::StructLit {
                id,
                segments,
                generics,
                fields,
                span: start.merge(rbrace.span),
            });
        }

        let id = self.alloc_expr_id();
        Ok(Expr::Path {
            id,
            segments,
            generics,
            span: start.merge(end_span),
        })
    }

    fn parse_paren_or_tuple(&mut self) -> Result<Expr, ParseError> {
        let start = self.span();
        self.expect(TokenKind::LParen)?;
        if self.eat(TokenKind::RParen) {
            let id = self.alloc_expr_id();
            return Ok(Expr::Unit {
                id,
                span: self.span_to_prev(start),
            });
        }
        // Parentheses always re-enable struct literals.
        let first = self.parse_expr()?;
        if self.eat(TokenKind::Comma) {
            let mut elems = vec![first];
            while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
                elems.push(self.parse_expr()?);
                if !self.eat(TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::RParen)?;
            let id = self.alloc_expr_id();
            return Ok(Expr::Tuple {
                id,
                elems,
                span: self.span_to_prev(start),
            });
        }
        self.expect(TokenKind::RParen)?;
        Ok(first)
    }

    fn parse_array_lit(&mut self) -> Result<Expr, ParseError> {
        let start = self.span();
        self.expect(TokenKind::LBracket)?;
        if self.eat(TokenKind::RBracket) {
            let id = self.alloc_expr_id();
            return Ok(Expr::Array {
                id,
                elems: Vec::new(),
                span: self.span_to_prev(start),
            });
        }
        let first = self.parse_expr()?;
        if self.eat(TokenKind::Semi) {
            let count = self.parse_expr()?;
            self.expect(TokenKind::RBracket)?;
            let id = self.alloc_expr_id();
            return Ok(Expr::ArrayRepeat {
                id,
                value: Box::new(first),
                count: Box::new(count),
                span: self.span_to_prev(start),
            });
        }
        let mut elems = vec![first];
        while self.eat(TokenKind::Comma) {
            if self.at(TokenKind::RBracket) {
                break;
            }
            elems.push(self.parse_expr()?);
        }
        self.expect(TokenKind::RBracket)?;
        let id = self.alloc_expr_id();
        Ok(Expr::Array {
            id,
            elems,
            span: self.span_to_prev(start),
        })
    }

    // ========================================================================
    // Postfix parsers (strict comma rules, fixing Achronyme's L4 quirk)
    // ========================================================================

    fn parse_call(&mut self, callee: Expr) -> Result<Expr, ParseError> {
        let start = callee.span();
        self.expect(TokenKind::LParen)?;
        let args = self.parse_arg_list()?;
        let id = self.alloc_expr_id();
        Ok(Expr::Call {
            id,
            callee: Box::new(callee),
            args,
            span: self.span_to_prev(start),
        })
    }

    fn parse_arg_list(&mut self) -> Result<Vec<Expr>, ParseError> {
        let mut args = Vec::new();
        if self.eat(TokenKind::RParen) {
            return Ok(args);
        }
        loop {
            args.push(self.parse_expr()?);
            if self.eat(TokenKind::Comma) {
                if self.at(TokenKind::RParen) {
                    break;
                }
            } else {
                break;
            }
        }
        self.expect(TokenKind::RParen)?;
        Ok(args)
    }

    fn parse_index(&mut self, target: Expr) -> Result<Expr, ParseError> {
        let start = target.span();
        self.expect(TokenKind::LBracket)?;
        let index = self.parse_expr()?;
        self.expect(TokenKind::RBracket)?;
        let id = self.alloc_expr_id();
        Ok(Expr::Index {
            id,
            target: Box::new(target),
            index: Box::new(index),
            span: self.span_to_prev(start),
        })
    }

    fn parse_dot(&mut self, target: Expr) -> Result<Expr, ParseError> {
        let start = target.span();
        self.expect(TokenKind::Dot)?;

        // Tuple index `t.0`, `result.1`
        if let TokenKind::IntLit { base, suffix } = self.peek_kind() {
            let tok = self.advance();
            if base != IntBase::Dec || suffix.is_some() {
                return Err(ParseError::new(
                    "tuple index must be an unsuffixed decimal integer",
                    tok.span,
                ));
            }
            let text = self.slice(tok.span);
            let index: u32 = text
                .parse()
                .map_err(|_| ParseError::new("invalid tuple index", tok.span))?;
            let id = self.alloc_expr_id();
            return Ok(Expr::TupleIndex {
                id,
                target: Box::new(target),
                index,
                span: start.merge(tok.span),
            });
        }

        let (field, _) = self.expect_ident()?;

        // Method call with optional turbofish: `x.m::<T>(a, b)` or `x.m(a, b)`
        let generics = if self.at(TokenKind::ColonColon) && self.lookahead(1) == TokenKind::Lt {
            self.advance(); // consume `::`
            let (args, _) = self.parse_generic_args()?;
            args
        } else {
            Vec::new()
        };

        if !generics.is_empty() || self.at(TokenKind::LParen) {
            self.expect(TokenKind::LParen)?;
            let args = self.parse_arg_list()?;
            let id = self.alloc_expr_id();
            return Ok(Expr::MethodCall {
                id,
                receiver: Box::new(target),
                method: field,
                generics,
                args,
                span: self.span_to_prev(start),
            });
        }

        let id = self.alloc_expr_id();
        Ok(Expr::FieldAccess {
            id,
            target: Box::new(target),
            field,
            span: self.span_to_prev(start),
        })
    }

    // ========================================================================
    // Block & control-flow expressions
    // ========================================================================

    /// Parse a block-terminated expression (`{ ... }`, `proof { ... }`,
    /// `unsafe { ... }`, `if`, `while`, `loop`, `match`) without continuing into
    /// statement-crossing infix operators like `*m = ...` on the next line.
    pub(super) fn parse_block_like_expr(&mut self) -> Result<Expr, ParseError> {
        match self.peek_kind() {
            TokenKind::LBrace => self.parse_block_expr(),
            TokenKind::KwProof => self.parse_proof_block_expr(),
            TokenKind::KwUnsafe => self.parse_unsafe_block_expr(),
            TokenKind::KwIf => self.parse_if_expr(),
            TokenKind::KwWhile => self.parse_while_expr(),
            TokenKind::KwLoop => self.parse_loop_expr(),
            TokenKind::KwMatch => self.parse_match_expr(),
            _ => unreachable!("parse_block_like_expr called on non-block token"),
        }
    }

    pub(super) fn parse_block_expr(&mut self) -> Result<Expr, ParseError> {
        let block = self.parse_block()?;
        let span = block.span;
        let id = self.alloc_expr_id();
        Ok(Expr::Block { id, block, span })
    }

    fn parse_proof_block_expr(&mut self) -> Result<Expr, ParseError> {
        let start = self.span();
        self.expect(TokenKind::KwProof)?;
        let block = self.parse_block()?;
        let span = start.merge(block.span);
        let id = self.alloc_expr_id();
        Ok(Expr::ProofBlock { id, block, span })
    }

    fn parse_unsafe_block_expr(&mut self) -> Result<Expr, ParseError> {
        let start = self.span();
        self.expect(TokenKind::KwUnsafe)?;
        let block = self.parse_block()?;
        let span = start.merge(block.span);
        let id = self.alloc_expr_id();
        Ok(Expr::UnsafeBlock { id, block, span })
    }

    fn parse_if_expr(&mut self) -> Result<Expr, ParseError> {
        let start = self.span();
        self.expect(TokenKind::KwIf)?;
        let cond = self.parse_expr_no_struct()?;
        let then_block = self.parse_block()?;
        let else_branch = if self.eat(TokenKind::KwElse) {
            if self.at(TokenKind::KwIf) {
                Some(ElseBranch::If(Box::new(self.parse_if_expr()?)))
            } else {
                Some(ElseBranch::Block(self.parse_block()?))
            }
        } else {
            None
        };
        let id = self.alloc_expr_id();
        Ok(Expr::If {
            id,
            cond: Box::new(cond),
            then_block,
            else_branch,
            span: self.span_to_prev(start),
        })
    }

    fn parse_while_expr(&mut self) -> Result<Expr, ParseError> {
        let start = self.span();
        self.expect(TokenKind::KwWhile)?;
        let cond = self.parse_expr_no_struct()?;
        let contracts = self.parse_loop_contracts()?;
        let body = self.parse_block()?;
        let id = self.alloc_expr_id();
        Ok(Expr::While {
            id,
            cond: Box::new(cond),
            contracts,
            body,
            span: self.span_to_prev(start),
        })
    }

    fn parse_loop_expr(&mut self) -> Result<Expr, ParseError> {
        let start = self.span();
        self.expect(TokenKind::KwLoop)?;
        let contracts = self.parse_loop_contracts()?;
        let body = self.parse_block()?;
        let id = self.alloc_expr_id();
        Ok(Expr::Loop {
            id,
            contracts,
            body,
            span: self.span_to_prev(start),
        })
    }

    fn parse_match_expr(&mut self) -> Result<Expr, ParseError> {
        let start = self.span();
        self.expect(TokenKind::KwMatch)?;
        let scrutinee = self.parse_expr_no_struct()?;
        self.expect(TokenKind::LBrace)?;
        let mut arms = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let arm_start = self.span();
            let pat = self.parse_pattern()?;
            self.expect(TokenKind::FatArrow)?;
            let is_block_start = matches!(
                self.peek_kind(),
                TokenKind::LBrace
                    | TokenKind::KwProof
                    | TokenKind::KwUnsafe
                    | TokenKind::KwIf
                    | TokenKind::KwWhile
                    | TokenKind::KwLoop
                    | TokenKind::KwMatch
            );
            let body = if is_block_start {
                self.parse_block_like_expr()?
            } else {
                self.parse_expr()?
            };
            let arm_span = self.span_to_prev(arm_start);
            arms.push(MatchArm {
                pat,
                body,
                span: arm_span,
            });
            if is_block_start {
                self.eat(TokenKind::Comma);
            } else if !self.eat(TokenKind::Comma) {
                if !self.at(TokenKind::RBrace) {
                    let tok = self.peek();
                    return Err(ParseError::new(
                        format!(
                            "expected `,` or `}}` after match arm, found `{}`",
                            tok_display(self.src, tok)
                        ),
                        tok.span,
                    ));
                }
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        let id = self.alloc_expr_id();
        Ok(Expr::Match {
            id,
            scrutinee: Box::new(scrutinee),
            arms,
            span: self.span_to_prev(start),
        })
    }

    fn parse_pattern(&mut self) -> Result<Pattern, ParseError> {
        if self.expr_depth >= Self::MAX_EXPR_DEPTH {
            return Err(ParseError::new(
                format!("pattern nesting exceeds {} levels", Self::MAX_EXPR_DEPTH),
                self.span(),
            ));
        }
        self.expr_depth += 1;
        let result = self.parse_pattern_inner();
        self.expr_depth -= 1;
        result
    }

    fn parse_pattern_inner(&mut self) -> Result<Pattern, ParseError> {
        let start = self.span();
        match self.peek_kind() {
            TokenKind::Underscore => {
                let tok = self.advance();
                Ok(Pattern::Wildcard { span: tok.span })
            }
            TokenKind::BoolLit(value) => {
                let tok = self.advance();
                Ok(Pattern::BoolLit {
                    value,
                    span: tok.span,
                })
            }
            TokenKind::IntLit { base, suffix } => {
                let tok = self.advance();
                Ok(Pattern::IntLit {
                    base,
                    suffix,
                    neg: false,
                    span: tok.span,
                })
            }
            TokenKind::Minus => {
                self.advance();
                match self.peek_kind() {
                    TokenKind::IntLit { base, suffix } => {
                        self.advance();
                        Ok(Pattern::IntLit {
                            base,
                            suffix,
                            neg: true,
                            span: self.span_to_prev(start),
                        })
                    }
                    _ => {
                        let tok = self.peek();
                        Err(ParseError::new(
                            format!(
                                "expected integer literal after `-` in pattern, found `{}`",
                                tok_display(self.src, tok)
                            ),
                            tok.span,
                        ))
                    }
                }
            }
            TokenKind::LParen => {
                self.advance();
                if self.eat(TokenKind::RParen) {
                    return Ok(Pattern::Tuple {
                        elems: Vec::new(),
                        span: self.span_to_prev(start),
                    });
                }
                let first = self.parse_pattern()?;
                if self.eat(TokenKind::Comma) {
                    let mut elems = vec![first];
                    while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
                        elems.push(self.parse_pattern()?);
                        if !self.eat(TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen)?;
                    return Ok(Pattern::Tuple {
                        elems,
                        span: self.span_to_prev(start),
                    });
                }
                self.expect(TokenKind::RParen)?;
                Ok(first)
            }
            TokenKind::KwSelfType(first) => {
                let tok = self.advance();
                if !self.at(TokenKind::ColonColon) {
                    return Err(ParseError::new(
                        "expected `::` after `Self` in variant pattern",
                        tok.span,
                    ));
                }
                self.parse_variant_pattern(start, first)
            }
            TokenKind::Ident(_) => {
                let (first, first_span) = self.expect_ident()?;
                if self.at(TokenKind::ColonColon) {
                    self.parse_variant_pattern(start, first)
                } else {
                    Ok(Pattern::Ident {
                        name: first,
                        span: first_span,
                    })
                }
            }
            _ => {
                let tok = self.peek();
                Err(ParseError::new(
                    format!("expected pattern, found `{}`", tok_display(self.src, tok)),
                    tok.span,
                ))
            }
        }
    }

    fn parse_variant_pattern(
        &mut self,
        start: diagnostics::Span,
        first: lexer::Symbol,
    ) -> Result<Pattern, ParseError> {
        let mut segments = vec![first];
        let mut generics: Vec<GenericArg> = Vec::new();
        let mut seen_generics = false;
        while self.at(TokenKind::ColonColon) {
            if self.lookahead(1) == TokenKind::Lt {
                if seen_generics {
                    return Err(ParseError::new(
                        "duplicate turbofish `::<...>` in variant pattern",
                        self.span(),
                    ));
                }
                self.advance(); // consume `::`
                let (args, _) = self.parse_generic_args()?;
                generics = args;
                seen_generics = true;
                continue;
            }
            self.advance(); // consume `::`
            let (seg, _) = self.expect_ident()?;
            segments.push(seg);
        }
        let mut fields = Vec::new();
        if self.eat(TokenKind::LParen) {
            if self.at(TokenKind::RParen) {
                return Err(ParseError::new(
                    "empty variant pattern `()` is not allowed; omit parentheses for unit variants",
                    self.span(),
                ));
            }
            while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
                fields.push(self.parse_pattern()?);
                if !self.eat(TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::RParen)?;
        }
        Ok(Pattern::Variant {
            segments,
            generics,
            fields,
            span: self.span_to_prev(start),
        })
    }

    fn can_start_expr(&self) -> bool {
        matches!(
            self.peek_kind(),
            TokenKind::IntLit { .. }
                | TokenKind::BoolLit(_)
                | TokenKind::CharLit(_)
                | TokenKind::ByteLit(_)
                | TokenKind::StringLit
                | TokenKind::ByteStringLit
                | TokenKind::Ident(_)
                | TokenKind::KwSelf(_)
                | TokenKind::KwSelfType(_)
                | TokenKind::KwResult
                | TokenKind::KwOld
                | TokenKind::KwForall
                | TokenKind::KwExists
                | TokenKind::KwIf
                | TokenKind::KwWhile
                | TokenKind::KwLoop
                | TokenKind::KwMatch
                | TokenKind::KwProof
                | TokenKind::KwUnsafe
                | TokenKind::LParen
                | TokenKind::LBracket
                | TokenKind::LBrace
                | TokenKind::Minus
                | TokenKind::Bang
                | TokenKind::Star
                | TokenKind::Amp
                | TokenKind::AmpAmp
        )
    }
}
