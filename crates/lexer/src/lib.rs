//! Single-pass, zero-copy ASCII lexer and identifier interner for Sigillum v0.

pub mod lexer;
pub mod symbol;
pub mod token;

pub use lexer::{decode_byte_string_lit, decode_string_lit, tokenize};
pub use symbol::{Interner, Symbol};
pub use token::{IntBase, IntSuffix, Token, TokenKind, is_reserved_future_keyword, lookup_keyword};

#[cfg(test)]
mod tests {
    use diagnostics::{DiagnosticBag, SourceMap};

    use super::*;

    fn lex(src: &str) -> (Vec<Token>, Interner, DiagnosticBag, SourceMap) {
        let mut sm = SourceMap::new();
        let file = sm.add_file("test.sgl", src);
        let mut interner = Interner::new();
        let mut diags = DiagnosticBag::new();
        let tokens = tokenize(file, src, &mut interner, &mut diags);
        (tokens, interner, diags, sm)
    }

    #[test]
    fn zero_prefix_example_tokenizes_cleanly() {
        let src = r#"/// Zeroes `buf[0..n]` with erased bounds checks.
#[inline]
pub sealed fn zero_prefix<'a>(buf: &'a mut [u8], n: usize)
    requires n@ <= buf@.len()
    ensures forall(k: int) 0 <= k && k < n@ ==> buf@[k] == 0
{
    let mut i: usize = 0usize; /* init /* nested */ */
    while i < n
        invariant i@ <= n@
        invariant forall(k: int) 0 <= k && k < i@ ==> buf@[k] == 0
        decreases n@ - i@
    {
        proof { assert i@ < buf@.len(); }
        buf[i] = 0x00_u8; // bounds check erased
        i += 1usize;
    }
}"#;
        let (tokens, interner, diags, sm) = lex(src);
        assert!(
            !diags.has_errors(),
            "unexpected diagnostics: {:?}",
            diags.as_slice()
        );
        assert_eq!(tokens.first().unwrap().kind, TokenKind::OuterDoc);
        assert_eq!(
            sm.slice(tokens[0].span),
            Some("/// Zeroes `buf[0..n]` with erased bounds checks.")
        );
        assert_eq!(tokens.last().unwrap().kind, TokenKind::Eof);

        // Keywords must never enter the interner; only user idents & lifetime names.
        assert_eq!(interner.lookup("fn"), None);
        assert_eq!(interner.lookup("sealed"), None);
        assert_eq!(interner.lookup("usize"), None);
        assert_eq!(interner.lookup("int"), None);
        assert!(interner.lookup("zero_prefix").is_some());
        assert!(interner.lookup("a").is_some());
        assert!(interner.lookup("buf").is_some());

        // Check `@` and `==>` and `0x00_u8` are present.
        assert!(tokens.iter().any(|t| t.kind == TokenKind::At));
        assert!(tokens.iter().any(|t| t.kind == TokenKind::Implies));
        assert!(tokens.iter().any(|t| {
            t.kind
                == TokenKind::IntLit {
                    base: IntBase::Hex,
                    suffix: Some(IntSuffix::U8),
                }
        }));
    }

    #[test]
    fn lifetimes_vs_chars_vs_bytes_disambiguation() {
        let src = "'a 'static '_ 'x' '_' '\\n' '\\u{03BB}' b'z' b'\\xFF' b\"hi\"";
        let (tokens, interner, diags, sm) = lex(src);
        assert!(!diags.has_errors(), "{:?}", diags.as_slice());

        let kinds: Vec<TokenKind> = tokens.iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                TokenKind::Lifetime(interner.lookup("a").unwrap()),
                TokenKind::Lifetime(interner.lookup("static").unwrap()),
                TokenKind::Lifetime(interner.lookup("_").unwrap()),
                TokenKind::CharLit('x'),
                TokenKind::CharLit('_'),
                TokenKind::CharLit('\n'),
                TokenKind::CharLit('λ'),
                TokenKind::ByteLit(b'z'),
                TokenKind::ByteLit(0xFF),
                TokenKind::ByteStringLit,
                TokenKind::Eof,
            ]
        );
        assert_eq!(sm.slice(tokens[9].span), Some("b\"hi\""));
    }

    #[test]
    fn multi_char_literal_emits_error_and_recovers() {
        let (tokens, _, diags, _) = lex("'ab' let x = 1;");
        assert_eq!(diags.error_count(), 1);
        assert_eq!(diags.as_slice()[0].code.as_deref(), Some("L0002"));
        assert_eq!(tokens[0].kind, TokenKind::Error);
        assert_eq!(tokens[1].kind, TokenKind::KwLet);
    }

    #[test]
    fn spec_and_comparison_maximal_munch() {
        let src = "<==> ==> == => <= << <<= >= >> >>= .. ..= :: -> @ #";
        let (tokens, _, diags, _) = lex(src);
        assert!(!diags.has_errors());
        let kinds: Vec<TokenKind> = tokens.iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                TokenKind::Iff,
                TokenKind::Implies,
                TokenKind::EqEq,
                TokenKind::FatArrow,
                TokenKind::Le,
                TokenKind::Shl,
                TokenKind::ShlEq,
                TokenKind::Ge,
                TokenKind::Shr,
                TokenKind::ShrEq,
                TokenKind::DotDot,
                TokenKind::DotDotEq,
                TokenKind::ColonColon,
                TokenKind::Arrow,
                TokenKind::At,
                TokenKind::Pound,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn invalid_arrow_left_emits_l0005_and_recovers() {
        let (tokens, _, diags, _) = lex("a <== b");
        assert_eq!(diags.error_count(), 1);
        assert_eq!(diags.as_slice()[0].code.as_deref(), Some("L0005"));
        assert_eq!(tokens[1].kind, TokenKind::Error);
        assert!(matches!(tokens[2].kind, TokenKind::Ident(_)));
    }

    #[test]
    fn hex_and_base_integer_literals_with_suffixes_and_ranges() {
        let src = "0xFF_u8 0x10usize 0x1A_int 0x0nat 0b1010_u16 0o77_i32 0..=16usize";
        let (tokens, _, diags, _) = lex(src);
        assert!(!diags.has_errors(), "{:?}", diags.as_slice());

        let kinds: Vec<TokenKind> = tokens.iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                TokenKind::IntLit {
                    base: IntBase::Hex,
                    suffix: Some(IntSuffix::U8),
                },
                TokenKind::IntLit {
                    base: IntBase::Hex,
                    suffix: Some(IntSuffix::Usize),
                },
                TokenKind::IntLit {
                    base: IntBase::Hex,
                    suffix: Some(IntSuffix::Int),
                },
                TokenKind::IntLit {
                    base: IntBase::Hex,
                    suffix: Some(IntSuffix::Nat),
                },
                TokenKind::IntLit {
                    base: IntBase::Bin,
                    suffix: Some(IntSuffix::U16),
                },
                TokenKind::IntLit {
                    base: IntBase::Oct,
                    suffix: Some(IntSuffix::I32),
                },
                TokenKind::IntLit {
                    base: IntBase::Dec,
                    suffix: None,
                },
                TokenKind::DotDotEq,
                TokenKind::IntLit {
                    base: IntBase::Dec,
                    suffix: Some(IntSuffix::Usize),
                },
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn malformed_integer_literals_captured_atomically() {
        let (tokens, _, diags, _) = lex("0x_ 0b102 42foo ok");
        assert_eq!(diags.error_count(), 3);
        assert_eq!(diags.as_slice()[0].code.as_deref(), Some("L0003"));
        assert_eq!(diags.as_slice()[1].code.as_deref(), Some("L0004"));
        assert_eq!(diags.as_slice()[2].code.as_deref(), Some("L0004"));
        assert_eq!(tokens[0].kind, TokenKind::Error);
        assert_eq!(tokens[1].kind, TokenKind::Error);
        assert_eq!(tokens[2].kind, TokenKind::Error);
        assert!(matches!(tokens[3].kind, TokenKind::Ident(_)));
    }

    #[test]
    fn doc_comments_vs_banners_and_nested_block_comments() {
        let src = "//// banner\n/// outer\n//! inner\n/* a /* b */ c */ 1";
        let (tokens, _, diags, _) = lex(src);
        assert!(!diags.has_errors());
        assert_eq!(
            tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![
                TokenKind::OuterDoc,
                TokenKind::InnerDoc,
                TokenKind::IntLit {
                    base: IntBase::Dec,
                    suffix: None,
                },
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn trojan_source_bidi_rejected_in_comments_and_strings() {
        let src = "// safe \u{202E} evil\nlet s = \"a\u{2066}b\";";
        let (_, _, diags, _) = lex(src);
        assert_eq!(diags.error_count(), 2);
        assert_eq!(diags.as_slice()[0].code.as_deref(), Some("L0009"));
        assert_eq!(diags.as_slice()[1].code.as_deref(), Some("L0009"));
    }

    #[test]
    fn reserved_future_keywords_and_underscore() {
        let (tokens, interner, diags, _) = lex("_ match enum mod use where prop seq");
        assert!(!diags.has_errors());
        assert_eq!(tokens[0].kind, TokenKind::Underscore);
        assert_eq!(tokens[1].kind, TokenKind::KwMatch);
        assert_eq!(tokens[2].kind, TokenKind::KwEnum);
        assert_eq!(tokens[3].kind, TokenKind::KwMod);
        assert_eq!(tokens[4].kind, TokenKind::KwUse);
        assert_eq!(
            tokens[5].kind,
            TokenKind::Reserved(interner.lookup("where").unwrap())
        );
        assert_eq!(tokens[6].kind, TokenKind::KwProp);
        assert_eq!(tokens[7].kind, TokenKind::KwSeq);
        assert!(interner.lookup("match").is_none());
        assert!(interner.lookup("enum").is_none());
        assert!(interner.lookup("mod").is_none());
        assert!(interner.lookup("use").is_none());
    }

    #[test]
    fn impl_self_and_self_type_keywords_and_token_size() {
        assert_eq!(std::mem::size_of::<TokenKind>(), 8);
        assert_eq!(std::mem::size_of::<Token>(), 20);
        assert!(!is_reserved_future_keyword("self"));
        assert!(!is_reserved_future_keyword("Self"));

        let (tokens, interner, diags, _) = lex("impl self Self &mut self");
        assert!(!diags.has_errors(), "{:?}", diags.as_slice());

        let self_sym = interner.lookup("self").expect("`self` should be interned");
        let self_ty_sym = interner.lookup("Self").expect("`Self` should be interned");
        assert_eq!(
            interner.lookup("impl"),
            None,
            "`impl` must never enter the interner"
        );

        let kinds: Vec<TokenKind> = tokens.iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                TokenKind::KwImpl,
                TokenKind::KwSelf(self_sym),
                TokenKind::KwSelfType(self_ty_sym),
                TokenKind::Amp,
                TokenKind::KwMut,
                TokenKind::KwSelf(self_sym),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn trait_and_for_keywords_and_token_size() {
        assert_eq!(std::mem::size_of::<TokenKind>(), 8);
        assert_eq!(std::mem::size_of::<Token>(), 20);
        assert!(!is_reserved_future_keyword("trait"));
        assert!(!is_reserved_future_keyword("for"));

        let (tokens, interner, diags, _) = lex("pub trait Ord {} impl Ord for u64 {}");
        assert!(!diags.has_errors(), "{:?}", diags.as_slice());
        assert_eq!(interner.lookup("trait"), None);
        assert_eq!(interner.lookup("for"), None);

        let ord_sym = interner.lookup("Ord").expect("`Ord` should be interned");
        let kinds: Vec<TokenKind> = tokens.iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                TokenKind::KwPub,
                TokenKind::KwTrait,
                TokenKind::Ident(ord_sym),
                TokenKind::LBrace,
                TokenKind::RBrace,
                TokenKind::KwImpl,
                TokenKind::Ident(ord_sym),
                TokenKind::KwFor,
                TokenKind::KwU64,
                TokenKind::LBrace,
                TokenKind::RBrace,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn extern_keyword_and_token_size() {
        assert_eq!(std::mem::size_of::<TokenKind>(), 8);
        assert_eq!(std::mem::size_of::<Token>(), 20);
        assert!(!is_reserved_future_keyword("extern"));
        assert_eq!(lookup_keyword("extern"), Some(TokenKind::KwExtern));

        let (tokens, interner, diags, _) =
            lex(r#"extern "C" { pub fn puts(s: *const u8) -> i32; }"#);
        assert!(!diags.has_errors(), "{:?}", diags.as_slice());
        assert_eq!(
            interner.lookup("extern"),
            None,
            "`extern` must never enter the interner"
        );
        assert_eq!(tokens[0].kind, TokenKind::KwExtern);
        assert_eq!(tokens[1].kind, TokenKind::StringLit);
    }

    #[test]
    fn decode_byte_string_and_string_literals() {
        assert_eq!(decode_byte_string_lit(r#"b"""#), Vec::<u8>::new());
        assert_eq!(decode_byte_string_lit(r#"b"hello\n""#), b"hello\n".to_vec());
        assert_eq!(
            decode_byte_string_lit(r#"b"\n\r\t\\\0\'\"\x00\x7f\xFF\xab\xCD""#),
            vec![
                b'\n', b'\r', b'\t', b'\\', b'\0', b'\'', b'"', 0x00, 0x7f, 0xFF, 0xab, 0xCD
            ]
        );
        assert_eq!(decode_byte_string_lit(r#"b"A\x42C""#), b"ABC".to_vec());

        assert_eq!(decode_string_lit(r#""""#), "");
        assert_eq!(decode_string_lit(r#""C""#), "C");
        assert_eq!(
            decode_string_lit(r#""\n\r\t\\\0\'\"\x41\u{03BB}\u{1F600}""#),
            "\n\r\t\\\0'\"Aλ😀"
        );
    }
}
