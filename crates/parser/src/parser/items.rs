use diagnostics::{ParseError, Span};
use lexer::TokenKind;

use crate::ast::{
    Attribute, AxiomDecl, Block, ConstDecl, ContractClause, EnumDecl, EnumVariant, ExternBlockDecl,
    ExternFnDecl, FnDecl, FnKind, ImplDecl, Item, ModDecl, Param, Program, SelfReceiver, Stmt,
    StructDecl, StructField, TheoremDecl, TraitDecl, TraitLawDecl, TraitMethodDecl, TypeAliasDecl,
    TypeExpr, UseDecl, UseTree, Visibility,
};
use crate::parser::core::Parser;
use crate::parser::tables::tok_display;

enum TraitMember {
    Method(TraitMethodDecl),
    Law(TraitLawDecl),
}

enum ImplMember {
    Method(FnDecl),
    Proof(TheoremDecl),
}

impl Parser<'_> {
    // ========================================================================
    // Program & Top-Level Items
    // ========================================================================

    pub(super) fn parse_program(&mut self) -> Program {
        let mut inner_docs = Vec::new();
        let mut inner_attrs = Vec::new();
        let mut items = Vec::new();

        // Leading inner docs (`//! ...`) and inner attributes (`#![...]`).
        loop {
            if self.at(TokenKind::InnerDoc) {
                inner_docs.push(self.advance().span);
            } else if self.at(TokenKind::Pound) && self.lookahead(1) == TokenKind::Bang {
                match self.parse_attribute() {
                    Ok(attr) => inner_attrs.push(attr),
                    Err(err) => {
                        let abort = self.record_error(err);
                        self.synchronize_item();
                        if abort {
                            break;
                        }
                    }
                }
            } else {
                break;
            }
        }

        while !self.at(TokenKind::Eof) {
            let item_start = self.span();
            match self.parse_item() {
                Ok(item) => items.push(item),
                Err(err) => {
                    let abort = self.record_error(err);
                    self.synchronize_item();
                    items.push(Item::Error {
                        span: self.span_to_prev(item_start),
                    });
                    if abort {
                        break;
                    }
                }
            }
        }

        Program {
            inner_docs,
            inner_attrs,
            items,
        }
    }

    fn parse_item(&mut self) -> Result<Item, ParseError> {
        let start = self.span();
        let mut docs = Vec::new();
        let mut attrs = Vec::new();

        loop {
            if self.at(TokenKind::OuterDoc) {
                docs.push(self.advance().span);
            } else if self.at(TokenKind::Pound) && self.lookahead(1) == TokenKind::LBracket {
                attrs.push(self.parse_attribute()?);
            } else {
                break;
            }
        }

        let vis = if self.eat(TokenKind::KwPub) {
            Visibility::Public
        } else {
            Visibility::Private
        };

        match self.peek_kind() {
            TokenKind::KwFn | TokenKind::KwSealed | TokenKind::KwSpec | TokenKind::KwUnsafe => {
                self.parse_fn_decl(start, docs, attrs, vis).map(Item::Fn)
            }
            TokenKind::KwExtern => {
                if vis == Visibility::Public {
                    let _ = self.parse_extern_block_decl(start, docs, attrs);
                    self.record_error(ParseError::new(
                        "`extern` blocks cannot have a `pub` visibility modifier; put `pub` on individual `fn` declarations inside the block",
                        start,
                    ));
                    Ok(Item::Error {
                        span: self.span_to_prev(start),
                    })
                } else {
                    self.parse_extern_block_decl(start, docs, attrs)
                        .map(Item::ExternBlock)
                }
            }
            TokenKind::KwStruct => self
                .parse_struct_decl(start, docs, attrs, vis)
                .map(Item::Struct),
            TokenKind::KwEnum => self
                .parse_enum_decl(start, docs, attrs, vis)
                .map(Item::Enum),
            TokenKind::KwTrait => self
                .parse_trait_decl(start, docs, attrs, vis)
                .map(Item::Trait),
            TokenKind::KwImpl => {
                if vis == Visibility::Public {
                    return Err(ParseError::new(
                        "`impl` blocks cannot have a `pub` visibility modifier",
                        start,
                    ));
                }
                self.parse_impl_decl(start, docs, attrs).map(Item::Impl)
            }
            TokenKind::KwTheorem => self
                .parse_theorem_decl(start, docs, attrs, vis)
                .map(Item::Theorem),
            TokenKind::KwAxiom => self
                .parse_axiom_decl(start, docs, attrs, vis)
                .map(Item::Axiom),
            TokenKind::KwConst => self
                .parse_const_decl(start, docs, attrs, vis)
                .map(Item::Const),
            TokenKind::KwType => self
                .parse_type_alias_decl(start, docs, attrs, vis)
                .map(Item::TypeAlias),
            TokenKind::KwMod => self.parse_mod_decl(start, docs, attrs, vis).map(Item::Mod),
            TokenKind::KwUse => self.parse_use_decl(start, docs, attrs, vis).map(Item::Use),
            _ => {
                let tok = self.peek();
                Err(ParseError::new(
                    format!(
                        "expected top-level item (`fn`, `sealed fn`, `spec fn`, `extern`, `struct`, `enum`, `trait`, `impl`, `theorem`, `axiom`, `const`, `type`, `mod`, `use`), found `{}`",
                        tok_display(self.src, tok)
                    ),
                    tok.span,
                ))
            }
        }
    }

    fn parse_attribute(&mut self) -> Result<Attribute, ParseError> {
        let start = self.span();
        self.expect(TokenKind::Pound)?;
        let is_inner = self.eat(TokenKind::Bang);
        self.expect(TokenKind::LBracket)?;
        let (name, _) = self.expect_ident()?;
        let mut args = Vec::new();
        if self.eat(TokenKind::LParen) {
            while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
                args.push(self.parse_expr()?);
                if !self.eat(TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::RParen)?;
        }
        self.expect(TokenKind::RBracket)?;
        Ok(Attribute {
            is_inner,
            name,
            args,
            span: self.span_to_prev(start),
        })
    }

    fn parse_fn_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<FnDecl, ParseError> {
        let is_unsafe = self.eat(TokenKind::KwUnsafe);
        let kind = if self.eat(TokenKind::KwSealed) {
            FnKind::Sealed
        } else if self.eat(TokenKind::KwSpec) {
            FnKind::Spec
        } else {
            FnKind::Exec
        };
        self.expect(TokenKind::KwFn)?;
        let (name, _) = self.expect_ident()?;
        let generics = self.parse_optional_generic_params()?;
        let (receiver, params) = self.parse_param_list(true)?;
        let return_type = if self.eat(TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let contracts = self.parse_fn_contracts()?;
        let body = self.parse_block()?;
        Ok(FnDecl {
            docs,
            attrs,
            vis,
            is_unsafe,
            kind,
            name,
            generics,
            receiver,
            params,
            return_type,
            contracts,
            body,
            span: self.span_to_prev(start),
        })
    }

    fn parse_extern_block_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
    ) -> Result<ExternBlockDecl, ParseError> {
        let extern_tok = self.expect(TokenKind::KwExtern)?;
        let (abi, abi_span) = if self.at(TokenKind::StringLit) {
            let abi_tok = self.advance();
            (
                lexer::decode_string_lit(self.slice(abi_tok.span)),
                abi_tok.span,
            )
        } else {
            ("C".to_string(), extern_tok.span)
        };
        self.expect(TokenKind::LBrace)?;
        if self.block_depth >= Self::MAX_BLOCK_DEPTH {
            return Err(ParseError::new(
                format!(
                    "`extern` block nesting exceeds {} levels",
                    Self::MAX_BLOCK_DEPTH
                ),
                self.span(),
            ));
        }
        self.block_depth += 1;

        let mut fns = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let before = self.pos;
            match self.parse_extern_fn_decl() {
                Ok(f) => fns.push(f),
                Err(err) => {
                    let abort = self.record_error(err);
                    if self.pos == before
                        || !matches!(
                            self.peek_kind(),
                            TokenKind::RBrace
                                | TokenKind::Eof
                                | TokenKind::OuterDoc
                                | TokenKind::Pound
                                | TokenKind::KwPub
                                | TokenKind::KwUnsafe
                                | TokenKind::KwFn
                        )
                    {
                        self.synchronize_item();
                    }
                    if abort {
                        break;
                    }
                }
            }
        }

        self.block_depth -= 1;
        self.expect(TokenKind::RBrace)?;
        Ok(ExternBlockDecl {
            docs,
            attrs,
            abi,
            abi_span,
            fns,
            span: self.span_to_prev(start),
        })
    }

    fn parse_extern_fn_decl(&mut self) -> Result<ExternFnDecl, ParseError> {
        let start = self.span();
        let mut docs = Vec::new();
        let mut attrs = Vec::new();
        loop {
            if self.at(TokenKind::OuterDoc) {
                docs.push(self.advance().span);
            } else if self.at(TokenKind::Pound) && self.lookahead(1) == TokenKind::LBracket {
                attrs.push(self.parse_attribute()?);
            } else {
                break;
            }
        }
        let vis = if self.eat(TokenKind::KwPub) {
            Visibility::Public
        } else {
            Visibility::Private
        };
        let _is_unsafe = self.eat(TokenKind::KwUnsafe);
        let bad_qualifier = if matches!(self.peek_kind(), TokenKind::KwSealed | TokenKind::KwSpec) {
            Some(self.advance())
        } else {
            None
        };
        self.expect(TokenKind::KwFn)?;
        let (name, _) = self.expect_ident()?;
        let generics = self.parse_optional_generic_params()?;
        let (_, params) = self.parse_param_list(false)?;
        let return_type = if self.eat(TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let contracts = self.parse_fn_contracts()?;
        if self.at(TokenKind::LBrace) {
            let brace_span = self.span();
            let _ = self.parse_block();
            return Err(ParseError::new(
                "`extern` functions cannot have bodies; end declaration with `;`",
                brace_span,
            ));
        }
        self.expect(TokenKind::Semi)?;
        if let Some(tok) = bad_qualifier {
            return Err(ParseError::new(
                format!(
                    "`{}` qualifier is not allowed on `extern` functions",
                    tok_display(self.src, tok)
                ),
                tok.span,
            ));
        }
        Ok(ExternFnDecl {
            docs,
            attrs,
            vis,
            name,
            generics,
            params,
            return_type,
            contracts,
            span: self.span_to_prev(start),
        })
    }

    fn parse_trait_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<TraitDecl, ParseError> {
        self.expect(TokenKind::KwTrait)?;
        let (name, _) = self.expect_ident()?;
        let generics = self.parse_optional_generic_params()?;
        self.expect(TokenKind::LBrace)?;
        if self.block_depth >= Self::MAX_BLOCK_DEPTH {
            return Err(ParseError::new(
                format!(
                    "`trait` block nesting exceeds {} levels",
                    Self::MAX_BLOCK_DEPTH
                ),
                self.span(),
            ));
        }
        self.block_depth += 1;

        let mut methods = Vec::new();
        let mut laws = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            match self.parse_trait_item() {
                Ok(TraitMember::Method(m)) => methods.push(m),
                Ok(TraitMember::Law(l)) => laws.push(l),
                Err(err) => {
                    let abort = self.record_error(err);
                    self.synchronize_item();
                    if abort {
                        break;
                    }
                }
            }
        }

        self.block_depth -= 1;
        self.expect(TokenKind::RBrace)?;
        Ok(TraitDecl {
            docs,
            attrs,
            vis,
            name,
            generics,
            methods,
            laws,
            span: self.span_to_prev(start),
        })
    }

    fn parse_trait_item(&mut self) -> Result<TraitMember, ParseError> {
        let m_start = self.span();
        let mut m_docs = Vec::new();
        let mut m_attrs = Vec::new();
        loop {
            if self.at(TokenKind::OuterDoc) {
                m_docs.push(self.advance().span);
            } else if self.at(TokenKind::Pound) && self.lookahead(1) == TokenKind::LBracket {
                m_attrs.push(self.parse_attribute()?);
            } else {
                break;
            }
        }
        if self.at(TokenKind::KwPub) {
            let pub_span = self.advance().span;
            return Err(ParseError::new(
                "trait members cannot have a `pub` visibility modifier",
                pub_span,
            ));
        }
        match self.peek_kind() {
            TokenKind::KwFn | TokenKind::KwSealed | TokenKind::KwSpec | TokenKind::KwUnsafe => {
                let is_unsafe = self.eat(TokenKind::KwUnsafe);
                let kind = if self.eat(TokenKind::KwSealed) {
                    FnKind::Sealed
                } else if self.eat(TokenKind::KwSpec) {
                    FnKind::Spec
                } else {
                    FnKind::Exec
                };
                self.expect(TokenKind::KwFn)?;
                let (name, _) = self.expect_ident()?;
                let generics = self.parse_optional_generic_params()?;
                let (receiver, params) = self.parse_param_list(true)?;
                let return_type = if self.eat(TokenKind::Arrow) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                let contracts = self.parse_fn_contracts()?;
                if self.at(TokenKind::LBrace) {
                    let brace_span = self.span();
                    let _ = self.parse_block();
                    return Err(ParseError::new(
                        "default method bodies inside `trait` are not supported; end signature with `;`",
                        brace_span,
                    ));
                }
                self.expect(TokenKind::Semi)?;
                Ok(TraitMember::Method(TraitMethodDecl {
                    docs: m_docs,
                    attrs: m_attrs,
                    is_unsafe,
                    kind,
                    name,
                    generics,
                    receiver,
                    params,
                    return_type,
                    contracts,
                    span: self.span_to_prev(m_start),
                }))
            }
            TokenKind::KwTheorem => {
                self.expect(TokenKind::KwTheorem)?;
                let (name, _) = self.expect_ident()?;
                let generics = self.parse_optional_generic_params()?;
                let (_, params) = self.parse_param_list(false)?;
                let contracts = self.parse_fn_contracts()?;
                if self.at(TokenKind::LBrace) {
                    let brace_span = self.span();
                    let _ = self.parse_block();
                    return Err(ParseError::new(
                        "trait laws cannot have proof bodies inside `trait`; end law declaration with `;`",
                        brace_span,
                    ));
                }
                self.expect(TokenKind::Semi)?;
                Ok(TraitMember::Law(TraitLawDecl {
                    docs: m_docs,
                    attrs: m_attrs,
                    name,
                    generics,
                    params,
                    contracts,
                    span: self.span_to_prev(m_start),
                }))
            }
            _ => {
                let tok = self.peek();
                Err(ParseError::new(
                    format!(
                        "expected trait method (`fn`, `sealed fn`, `spec fn`, `unsafe fn`) or law (`theorem`) inside `trait`, found `{}`",
                        tok_display(self.src, tok)
                    ),
                    tok.span,
                ))
            }
        }
    }

    fn parse_impl_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
    ) -> Result<ImplDecl, ParseError> {
        self.expect(TokenKind::KwImpl)?;
        let generics = self.parse_optional_generic_params()?;
        let first_ty = self.parse_type()?;
        let (trait_ref, target_ty) = if self.eat(TokenKind::KwFor) {
            (Some(first_ty), self.parse_type()?)
        } else {
            (None, first_ty)
        };
        let is_trait_impl = trait_ref.is_some();
        self.expect(TokenKind::LBrace)?;
        if self.block_depth >= Self::MAX_BLOCK_DEPTH {
            return Err(ParseError::new(
                format!(
                    "`impl` block nesting exceeds {} levels",
                    Self::MAX_BLOCK_DEPTH
                ),
                self.span(),
            ));
        }
        self.block_depth += 1;

        let mut methods = Vec::new();
        let mut proofs = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            match self.parse_impl_item(is_trait_impl) {
                Ok(ImplMember::Method(m)) => methods.push(m),
                Ok(ImplMember::Proof(p)) => proofs.push(p),
                Err(err) => {
                    let abort = self.record_error(err);
                    self.synchronize_item();
                    if abort {
                        break;
                    }
                }
            }
        }

        self.block_depth -= 1;
        self.expect(TokenKind::RBrace)?;
        Ok(ImplDecl {
            docs,
            attrs,
            generics,
            trait_ref,
            target_ty,
            methods,
            proofs,
            span: self.span_to_prev(start),
        })
    }

    fn parse_impl_item(&mut self, is_trait_impl: bool) -> Result<ImplMember, ParseError> {
        let m_start = self.span();
        let mut m_docs = Vec::new();
        let mut m_attrs = Vec::new();
        loop {
            if self.at(TokenKind::OuterDoc) {
                m_docs.push(self.advance().span);
            } else if self.at(TokenKind::Pound) && self.lookahead(1) == TokenKind::LBracket {
                m_attrs.push(self.parse_attribute()?);
            } else {
                break;
            }
        }
        let m_vis = if self.eat(TokenKind::KwPub) {
            Visibility::Public
        } else {
            Visibility::Private
        };
        match self.peek_kind() {
            TokenKind::KwFn | TokenKind::KwSealed | TokenKind::KwSpec | TokenKind::KwUnsafe => self
                .parse_fn_decl(m_start, m_docs, m_attrs, m_vis)
                .map(ImplMember::Method),
            TokenKind::KwTheorem => {
                if !is_trait_impl {
                    return Err(ParseError::new(
                        "`theorem` law proofs are only allowed inside trait `impl Trait for Type` blocks",
                        self.span(),
                    ));
                }
                self.parse_theorem_decl(m_start, m_docs, m_attrs, m_vis)
                    .map(ImplMember::Proof)
            }
            _ => {
                let tok = self.peek();
                let expected = if is_trait_impl {
                    "expected method (`fn`, `sealed fn`, `spec fn`, `unsafe fn`) or law proof (`theorem`) inside trait `impl` block"
                } else {
                    "expected method (`fn`, `sealed fn`, `spec fn`, `unsafe fn`) inside `impl` block"
                };
                Err(ParseError::new(
                    format!("{expected}, found `{}`", tok_display(self.src, tok)),
                    tok.span,
                ))
            }
        }
    }

    fn parse_struct_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<StructDecl, ParseError> {
        self.expect(TokenKind::KwStruct)?;
        let (name, _) = self.expect_ident()?;
        let generics = self.parse_optional_generic_params()?;
        let mut invariants = Vec::new();
        while self.at(TokenKind::KwInvariant) {
            let inv_start = self.span();
            self.advance();
            let expr = self.parse_expr_no_struct()?;
            invariants.push(ContractClause::Invariant {
                expr,
                span: self.span_to_prev(inv_start),
            });
        }
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let f_start = self.span();
            let mut f_docs = Vec::new();
            while self.at(TokenKind::OuterDoc) {
                f_docs.push(self.advance().span);
            }
            let f_vis = if self.eat(TokenKind::KwPub) {
                Visibility::Public
            } else {
                Visibility::Private
            };
            let (f_name, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let ty = self.parse_type()?;
            fields.push(StructField {
                docs: f_docs,
                vis: f_vis,
                name: f_name,
                ty,
                span: self.span_to_prev(f_start),
            });
            if !self.eat(TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(StructDecl {
            docs,
            attrs,
            vis,
            name,
            generics,
            invariants,
            fields,
            span: self.span_to_prev(start),
        })
    }

    fn parse_enum_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<EnumDecl, ParseError> {
        self.expect(TokenKind::KwEnum)?;
        let (name, _) = self.expect_ident()?;
        let generics = self.parse_optional_generic_params()?;
        self.expect(TokenKind::LBrace)?;
        let mut variants = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let v_start = self.span();
            let mut v_docs = Vec::new();
            while self.at(TokenKind::OuterDoc) {
                v_docs.push(self.advance().span);
            }
            let (v_name, _) = self.expect_ident()?;
            let mut fields = Vec::new();
            if self.eat(TokenKind::LParen) {
                if self.at(TokenKind::RParen) {
                    return Err(ParseError::new(
                        "empty tuple variant `()` is not allowed; omit parentheses for unit variants",
                        self.span(),
                    ));
                }
                while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
                    fields.push(self.parse_type()?);
                    if !self.eat(TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(TokenKind::RParen)?;
            }
            variants.push(EnumVariant {
                docs: v_docs,
                name: v_name,
                fields,
                span: self.span_to_prev(v_start),
            });
            if !self.eat(TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(EnumDecl {
            docs,
            attrs,
            vis,
            name,
            generics,
            variants,
            span: self.span_to_prev(start),
        })
    }

    fn parse_theorem_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<TheoremDecl, ParseError> {
        self.expect(TokenKind::KwTheorem)?;
        let (name, _) = self.expect_ident()?;
        let generics = self.parse_optional_generic_params()?;
        let (_, params) = self.parse_param_list(false)?;
        let contracts = self.parse_fn_contracts()?;
        let body = self.parse_block()?;
        Ok(TheoremDecl {
            docs,
            attrs,
            vis,
            name,
            generics,
            params,
            contracts,
            body,
            span: self.span_to_prev(start),
        })
    }

    fn parse_axiom_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<AxiomDecl, ParseError> {
        self.expect(TokenKind::KwAxiom)?;
        let (name, _) = self.expect_ident()?;
        let generics = self.parse_optional_generic_params()?;
        let (_, params) = self.parse_param_list(false)?;
        let contracts = self.parse_fn_contracts()?;
        self.expect(TokenKind::Semi)?;
        Ok(AxiomDecl {
            docs,
            attrs,
            vis,
            name,
            generics,
            params,
            contracts,
            span: self.span_to_prev(start),
        })
    }

    fn parse_const_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<ConstDecl, ParseError> {
        self.expect(TokenKind::KwConst)?;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::Colon)?;
        let ty = self.parse_type()?;
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        self.expect(TokenKind::Semi)?;
        Ok(ConstDecl {
            docs,
            attrs,
            vis,
            name,
            ty,
            value,
            span: self.span_to_prev(start),
        })
    }

    fn parse_type_alias_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<TypeAliasDecl, ParseError> {
        self.expect(TokenKind::KwType)?;
        let (name, _) = self.expect_ident()?;
        let generics = self.parse_optional_generic_params()?;
        self.expect(TokenKind::Eq)?;
        let ty = self.parse_type()?;
        self.expect(TokenKind::Semi)?;
        Ok(TypeAliasDecl {
            docs,
            attrs,
            vis,
            name,
            generics,
            ty,
            span: self.span_to_prev(start),
        })
    }

    fn parse_mod_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<ModDecl, ParseError> {
        self.expect(TokenKind::KwMod)?;
        let (name, _) = self.expect_ident()?;
        if self.eat(TokenKind::Semi) {
            return Ok(ModDecl {
                docs,
                attrs,
                vis,
                name,
                items: None,
                span: self.span_to_prev(start),
            });
        }
        if self.eat(TokenKind::LBrace) {
            if self.block_depth >= Self::MAX_BLOCK_DEPTH {
                return Err(ParseError::new(
                    format!("module nesting exceeds {} levels", Self::MAX_BLOCK_DEPTH),
                    self.span(),
                ));
            }
            self.block_depth += 1;

            // Skip optional inner docs (`//! ...`) and inner attributes (`#![...]`).
            loop {
                if self.at(TokenKind::InnerDoc) {
                    self.advance();
                } else if self.at(TokenKind::Pound) && self.lookahead(1) == TokenKind::Bang {
                    if let Err(err) = self.parse_attribute() {
                        let abort = self.record_error(err);
                        self.synchronize_item();
                        if abort {
                            break;
                        }
                    }
                } else {
                    break;
                }
            }

            let mut items = Vec::new();
            while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
                let item_start = self.span();
                match self.parse_item() {
                    Ok(item) => items.push(item),
                    Err(err) => {
                        let abort = self.record_error(err);
                        self.synchronize_item();
                        items.push(Item::Error {
                            span: self.span_to_prev(item_start),
                        });
                        if abort {
                            break;
                        }
                    }
                }
            }

            self.block_depth -= 1;
            self.expect(TokenKind::RBrace)?;
            return Ok(ModDecl {
                docs,
                attrs,
                vis,
                name,
                items: Some(items),
                span: self.span_to_prev(start),
            });
        }

        let tok = self.peek();
        Err(ParseError::new(
            format!(
                "expected `;` or `{{` after module name, found `{}`",
                tok_display(self.src, tok)
            ),
            tok.span,
        ))
    }

    fn parse_use_decl(
        &mut self,
        start: Span,
        docs: Vec<Span>,
        attrs: Vec<Attribute>,
        vis: Visibility,
    ) -> Result<UseDecl, ParseError> {
        self.expect(TokenKind::KwUse)?;
        let tree = self.parse_use_tree()?;
        self.expect(TokenKind::Semi)?;
        Ok(UseDecl {
            docs,
            attrs,
            vis,
            tree,
            span: self.span_to_prev(start),
        })
    }

    fn parse_use_tree(&mut self) -> Result<UseTree, ParseError> {
        if self.expr_depth >= Self::MAX_EXPR_DEPTH {
            return Err(ParseError::new(
                format!("`use` tree nesting exceeds {} levels", Self::MAX_EXPR_DEPTH),
                self.span(),
            ));
        }
        self.expr_depth += 1;
        let res = self.parse_use_tree_inner();
        self.expr_depth -= 1;
        res
    }

    fn parse_use_tree_inner(&mut self) -> Result<UseTree, ParseError> {
        let start = self.span();
        if self.eat(TokenKind::LBrace) {
            if self.at(TokenKind::RBrace) {
                let rbrace = self.advance();
                return Err(ParseError::new(
                    "empty `use` group `{}` is not allowed",
                    start.merge(rbrace.span),
                ));
            }
            let mut items = Vec::new();
            while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
                items.push(self.parse_use_tree()?);
                if !self.eat(TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::RBrace)?;
            return Ok(UseTree::Group {
                items,
                span: self.span_to_prev(start),
            });
        }

        let (ident, ident_span) = self.expect_ident()?;
        if self.eat(TokenKind::ColonColon) {
            let sub = self.parse_use_tree()?;
            let span = start.merge(sub.span());
            return Ok(UseTree::Path {
                prefix: ident,
                prefix_span: ident_span,
                tree: Box::new(sub),
                span,
            });
        }

        let alias = if self.eat(TokenKind::KwAs) {
            Some(self.expect_ident()?.0)
        } else {
            None
        };
        Ok(UseTree::Name {
            name: ident,
            alias,
            span: self.span_to_prev(start),
        })
    }

    fn parse_param_list(
        &mut self,
        allow_self: bool,
    ) -> Result<(Option<SelfReceiver>, Vec<Param>), ParseError> {
        self.expect(TokenKind::LParen)?;
        let mut receiver = None;
        let mut params = Vec::new();
        let mut param_idx = 0usize;
        while !self.at(TokenKind::RParen) && !self.at(TokenKind::Eof) {
            let p_start = self.span();

            // Check for `&['a] [mut] self` without mutating or peeling `&&`.
            if self.at(TokenKind::Amp) {
                let mut offset = 1;
                if matches!(self.lookahead(offset), TokenKind::Lifetime(_)) {
                    offset += 1;
                }
                if self.lookahead(offset) == TokenKind::KwMut {
                    offset += 1;
                }
                if let TokenKind::KwSelf(self_sym) = self.lookahead(offset) {
                    if !allow_self || param_idx > 0 {
                        return Err(ParseError::new(
                            "`self` receiver is only allowed as the first parameter of a method",
                            p_start,
                        ));
                    }
                    self.advance(); // `&`
                    let lifetime = if let TokenKind::Lifetime(lt) = self.peek_kind() {
                        self.advance();
                        Some(lt)
                    } else {
                        None
                    };
                    let is_mut = self.eat(TokenKind::KwMut);
                    let self_tok = self.advance(); // `self`
                    let recv_span = self.span_to_prev(p_start);
                    receiver = Some(SelfReceiver::Ref {
                        lifetime,
                        is_mut,
                        span: recv_span,
                    });
                    params.push(Param {
                        is_ghost: false,
                        is_mut: false,
                        name: self_sym,
                        ty: TypeExpr::Ref {
                            lifetime,
                            is_mut,
                            inner: Box::new(TypeExpr::SelfType {
                                span: self_tok.span,
                            }),
                            span: recv_span,
                        },
                        span: recv_span,
                    });
                    param_idx += 1;
                    if !self.eat(TokenKind::Comma) {
                        break;
                    }
                    continue;
                }
            }

            let is_ghost = self.eat(TokenKind::KwGhost);
            let is_mut = self.eat(TokenKind::KwMut);

            if let TokenKind::KwSelf(self_sym) = self.peek_kind() {
                if !allow_self || param_idx > 0 {
                    return Err(ParseError::new(
                        "`self` receiver is only allowed as the first parameter of a method",
                        p_start,
                    ));
                }
                let self_tok = self.advance();
                let ty = if self.eat(TokenKind::Colon) {
                    self.parse_type()?
                } else {
                    TypeExpr::SelfType {
                        span: self_tok.span,
                    }
                };
                let recv_span = self.span_to_prev(p_start);
                receiver = Some(match &ty {
                    TypeExpr::Ref {
                        lifetime,
                        is_mut: ref_mut,
                        ..
                    } => SelfReceiver::Ref {
                        lifetime: *lifetime,
                        is_mut: *ref_mut,
                        span: recv_span,
                    },
                    _ => SelfReceiver::Value {
                        is_mut,
                        span: recv_span,
                    },
                });
                params.push(Param {
                    is_ghost,
                    is_mut,
                    name: self_sym,
                    ty,
                    span: recv_span,
                });
                param_idx += 1;
                if !self.eat(TokenKind::Comma) {
                    break;
                }
                continue;
            }

            let (name, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let ty = self.parse_type()?;
            params.push(Param {
                is_ghost,
                is_mut,
                name,
                ty,
                span: self.span_to_prev(p_start),
            });
            param_idx += 1;
            if !self.eat(TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::RParen)?;
        Ok((receiver, params))
    }

    // ========================================================================
    // Contract clauses (repeatable, no trailing commas, StructLitMode::Disallowed)
    // ========================================================================

    fn parse_fn_contracts(&mut self) -> Result<Vec<ContractClause>, ParseError> {
        let mut clauses = Vec::new();
        loop {
            let start = self.span();
            match self.peek_kind() {
                TokenKind::KwRequires => {
                    self.advance();
                    let expr = self.parse_expr_no_struct()?;
                    clauses.push(ContractClause::Requires {
                        expr,
                        span: self.span_to_prev(start),
                    });
                }
                TokenKind::KwEnsures => {
                    self.advance();
                    let expr = self.parse_expr_no_struct()?;
                    clauses.push(ContractClause::Ensures {
                        expr,
                        span: self.span_to_prev(start),
                    });
                }
                TokenKind::KwDecreases => {
                    self.advance();
                    let expr = self.parse_expr_no_struct()?;
                    clauses.push(ContractClause::Decreases {
                        expr,
                        span: self.span_to_prev(start),
                    });
                }
                _ => break,
            }
        }
        Ok(clauses)
    }

    pub(super) fn parse_loop_contracts(&mut self) -> Result<Vec<ContractClause>, ParseError> {
        let mut clauses = Vec::new();
        loop {
            let start = self.span();
            match self.peek_kind() {
                TokenKind::KwInvariant => {
                    self.advance();
                    let expr = self.parse_expr_no_struct()?;
                    clauses.push(ContractClause::Invariant {
                        expr,
                        span: self.span_to_prev(start),
                    });
                }
                TokenKind::KwDecreases => {
                    self.advance();
                    let expr = self.parse_expr_no_struct()?;
                    clauses.push(ContractClause::Decreases {
                        expr,
                        span: self.span_to_prev(start),
                    });
                }
                _ => break,
            }
        }
        Ok(clauses)
    }

    // ========================================================================
    // Blocks & Statements
    // ========================================================================

    pub(super) fn parse_block(&mut self) -> Result<Block, ParseError> {
        let start = self.span();
        self.expect(TokenKind::LBrace)?;
        if self.block_depth >= Self::MAX_BLOCK_DEPTH {
            return Err(ParseError::new(
                format!("block nesting exceeds {} levels", Self::MAX_BLOCK_DEPTH),
                self.span(),
            ));
        }
        self.block_depth += 1;

        let mut stmts = Vec::new();
        let mut tail = None;

        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            // Skip stray empty semicolons cleanly.
            if self.eat(TokenKind::Semi) {
                continue;
            }
            let stmt_start = self.span();
            match self.parse_stmt_or_tail() {
                Ok(StmtOrTail::Stmt(stmt)) => stmts.push(stmt),
                Ok(StmtOrTail::Tail(expr)) => {
                    tail = Some(Box::new(expr));
                    break;
                }
                Err(err) => {
                    let abort = self.record_error(err);
                    self.synchronize_stmt();
                    stmts.push(Stmt::Error {
                        span: self.span_to_prev(stmt_start),
                    });
                    if abort {
                        break;
                    }
                }
            }
        }

        self.block_depth -= 1;
        self.expect(TokenKind::RBrace)?;
        Ok(Block {
            stmts,
            tail,
            span: self.span_to_prev(start),
        })
    }

    fn parse_stmt_or_tail(&mut self) -> Result<StmtOrTail, ParseError> {
        let start = self.span();
        match self.peek_kind() {
            TokenKind::KwLet | TokenKind::KwGhost => {
                let is_ghost = self.eat(TokenKind::KwGhost);
                self.expect(TokenKind::KwLet)?;
                let is_mut = self.eat(TokenKind::KwMut);
                let name = if self.eat(TokenKind::Underscore) {
                    None
                } else {
                    Some(self.expect_ident()?.0)
                };
                let ty = if self.eat(TokenKind::Colon) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                self.expect(TokenKind::Eq)?;
                let value = self.parse_expr()?;
                self.expect(TokenKind::Semi)?;
                Ok(StmtOrTail::Stmt(Stmt::Let {
                    is_ghost,
                    is_mut,
                    name,
                    ty,
                    value,
                    span: self.span_to_prev(start),
                }))
            }
            TokenKind::KwAssert => {
                self.advance();
                let expr = self.parse_expr()?;
                self.expect(TokenKind::Semi)?;
                Ok(StmtOrTail::Stmt(Stmt::Assert {
                    expr,
                    span: self.span_to_prev(start),
                }))
            }
            TokenKind::KwAssume => {
                self.advance();
                let expr = self.parse_expr()?;
                self.expect(TokenKind::Semi)?;
                Ok(StmtOrTail::Stmt(Stmt::Assume {
                    expr,
                    span: self.span_to_prev(start),
                }))
            }
            TokenKind::KwReturn => {
                self.advance();
                let value = if self.at(TokenKind::Semi) || self.at(TokenKind::RBrace) {
                    None
                } else {
                    Some(self.parse_expr()?)
                };
                self.expect(TokenKind::Semi)?;
                Ok(StmtOrTail::Stmt(Stmt::Return {
                    value,
                    span: self.span_to_prev(start),
                }))
            }
            TokenKind::KwBreak => {
                self.advance();
                self.expect(TokenKind::Semi)?;
                Ok(StmtOrTail::Stmt(Stmt::Break {
                    span: self.span_to_prev(start),
                }))
            }
            TokenKind::KwContinue => {
                self.advance();
                self.expect(TokenKind::Semi)?;
                Ok(StmtOrTail::Stmt(Stmt::Continue {
                    span: self.span_to_prev(start),
                }))
            }
            TokenKind::LBrace
            | TokenKind::KwProof
            | TokenKind::KwUnsafe
            | TokenKind::KwIf
            | TokenKind::KwWhile
            | TokenKind::KwLoop
            | TokenKind::KwMatch => {
                let expr = self.parse_block_like_expr()?;
                if self.eat(TokenKind::Semi) {
                    let span = self.span_to_prev(start);
                    Ok(StmtOrTail::Stmt(Stmt::Expr {
                        expr,
                        has_semi: true,
                        span,
                    }))
                } else if self.at(TokenKind::RBrace) {
                    Ok(StmtOrTail::Tail(expr))
                } else {
                    let span = expr.span();
                    Ok(StmtOrTail::Stmt(Stmt::Expr {
                        expr,
                        has_semi: false,
                        span,
                    }))
                }
            }
            _ => {
                let expr = self.parse_expr()?;
                if self.eat(TokenKind::Semi) {
                    let span = self.span_to_prev(start);
                    Ok(StmtOrTail::Stmt(Stmt::Expr {
                        expr,
                        has_semi: true,
                        span,
                    }))
                } else if self.at(TokenKind::RBrace) {
                    Ok(StmtOrTail::Tail(expr))
                } else if expr.is_block_like() {
                    let span = expr.span();
                    Ok(StmtOrTail::Stmt(Stmt::Expr {
                        expr,
                        has_semi: false,
                        span,
                    }))
                } else {
                    let tok = self.peek();
                    Err(ParseError::new(
                        format!(
                            "expected `;` or `}}` after expression, found `{}`",
                            tok_display(self.src, tok)
                        ),
                        tok.span,
                    ))
                }
            }
        }
    }
}

enum StmtOrTail {
    Stmt(Stmt),
    Tail(crate::ast::Expr),
}
