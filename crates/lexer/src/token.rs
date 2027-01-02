use diagnostics::Span;

use crate::symbol::Symbol;

/// Numeric base of an integer literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum IntBase {
    Dec = 10,
    Hex = 16,
    Oct = 8,
    Bin = 2,
}

/// Explicit type suffix on an integer literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum IntSuffix {
    // Machine unsigned
    U8,
    U16,
    U32,
    U64,
    Usize,
    // Machine signed
    I8,
    I16,
    I32,
    I64,
    Isize,
    // Mathematical erased (Spec / Proof)
    Int,
    Nat,
}

impl IntSuffix {
    /// Parse an integer literal suffix slice.
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" => Some(Self::U64),
            "usize" => Some(Self::Usize),
            "i8" => Some(Self::I8),
            "i16" => Some(Self::I16),
            "i32" => Some(Self::I32),
            "i64" => Some(Self::I64),
            "isize" => Some(Self::Isize),
            "int" => Some(Self::Int),
            "nat" => Some(Self::Nat),
            _ => None,
        }
    }
}

/// Lexical token classification (8 bytes, `Copy`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TokenKind {
    // ── Identifiers & Lifetimes ──────────────────────────────────────
    Ident(Symbol),
    Lifetime(Symbol),
    Underscore,

    // ── Literals ─────────────────────────────────────────────────────
    IntLit {
        base: IntBase,
        suffix: Option<IntSuffix>,
    },
    BoolLit(bool),
    CharLit(char),
    ByteLit(u8),
    StringLit,
    ByteStringLit,

    // ── Doc Comments ─────────────────────────────────────────────────
    OuterDoc,
    InnerDoc,

    // ── Keywords: Runtime Core (25) ──────────────────────────────────
    KwFn,
    KwStruct,
    KwEnum,
    KwTrait,
    KwImpl,
    KwFor,
    KwSelf(Symbol),
    KwSelfType(Symbol),
    KwConst,
    KwType,
    KwMod,
    KwUse,
    KwPub,
    KwLet,
    KwMut,
    KwAs,
    KwUnsafe,
    KwIf,
    KwElse,
    KwMatch,
    KwWhile,
    KwLoop,
    KwBreak,
    KwContinue,
    KwReturn,

    // ── Keywords: Verification & Ghost (16) ──────────────────────────
    KwSealed,
    KwSpec,
    KwTheorem,
    KwAxiom,
    KwRequires,
    KwEnsures,
    KwInvariant,
    KwDecreases,
    KwGhost,
    KwProof,
    KwAssert,
    KwAssume,
    KwForall,
    KwExists,
    KwOld,
    KwResult,

    // ── Keywords: Reserved Primitive & Spec Types (17) ───────────────
    KwU8,
    KwU16,
    KwU32,
    KwU64,
    KwUsize,
    KwI8,
    KwI16,
    KwI32,
    KwI64,
    KwIsize,
    KwBool,
    KwChar,
    KwStr,
    KwInt,
    KwNat,
    KwProp,
    KwSeq,

    // ── Reserved for Future Versions (v0.2+) ─────────────────────────
    Reserved(Symbol),

    // ── Delimiters (6) ───────────────────────────────────────────────
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,

    // ── Punctuation & Logical View (11) ──────────────────────────────
    Comma,
    Semi,
    Colon,
    ColonColon,
    Arrow,
    FatArrow,
    Dot,
    DotDot,
    DotDotEq,
    Pound,
    At,

    // ── Operators ────────────────────────────────────────────────────
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Shl,
    Shr,
    Bang,
    AmpAmp,
    PipePipe,
    Implies,
    Iff,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,

    // ── Assignment Operators (11) ────────────────────────────────────
    Eq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    ShlEq,
    ShrEq,

    // ── Control / Recovery ───────────────────────────────────────────
    Error,
    Eof,
}

/// Single zero-copy lexical token (20 bytes, `Copy`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

const _: () = {
    assert!(std::mem::size_of::<Span>() == 12);
    assert!(std::mem::size_of::<TokenKind>() == 8);
    assert!(std::mem::size_of::<Token>() == 20);
};

/// Classify a static keyword or boolean literal without touching the interner.
pub fn lookup_keyword(s: &str) -> Option<TokenKind> {
    match s {
        // Booleans
        "true" => Some(TokenKind::BoolLit(true)),
        "false" => Some(TokenKind::BoolLit(false)),

        // Runtime core
        "fn" => Some(TokenKind::KwFn),
        "struct" => Some(TokenKind::KwStruct),
        "enum" => Some(TokenKind::KwEnum),
        "trait" => Some(TokenKind::KwTrait),
        "impl" => Some(TokenKind::KwImpl),
        "for" => Some(TokenKind::KwFor),
        "const" => Some(TokenKind::KwConst),
        "type" => Some(TokenKind::KwType),
        "mod" => Some(TokenKind::KwMod),
        "use" => Some(TokenKind::KwUse),
        "pub" => Some(TokenKind::KwPub),
        "let" => Some(TokenKind::KwLet),
        "mut" => Some(TokenKind::KwMut),
        "as" => Some(TokenKind::KwAs),
        "unsafe" => Some(TokenKind::KwUnsafe),
        "if" => Some(TokenKind::KwIf),
        "else" => Some(TokenKind::KwElse),
        "match" => Some(TokenKind::KwMatch),
        "while" => Some(TokenKind::KwWhile),
        "loop" => Some(TokenKind::KwLoop),
        "break" => Some(TokenKind::KwBreak),
        "continue" => Some(TokenKind::KwContinue),
        "return" => Some(TokenKind::KwReturn),

        // Verification & ghost
        "sealed" => Some(TokenKind::KwSealed),
        "spec" => Some(TokenKind::KwSpec),
        "theorem" => Some(TokenKind::KwTheorem),
        "axiom" => Some(TokenKind::KwAxiom),
        "requires" => Some(TokenKind::KwRequires),
        "ensures" => Some(TokenKind::KwEnsures),
        "invariant" => Some(TokenKind::KwInvariant),
        "decreases" => Some(TokenKind::KwDecreases),
        "ghost" => Some(TokenKind::KwGhost),
        "proof" => Some(TokenKind::KwProof),
        "assert" => Some(TokenKind::KwAssert),
        "assume" => Some(TokenKind::KwAssume),
        "forall" => Some(TokenKind::KwForall),
        "exists" => Some(TokenKind::KwExists),
        "old" => Some(TokenKind::KwOld),
        "result" => Some(TokenKind::KwResult),

        // Reserved primitive & spec types
        "u8" => Some(TokenKind::KwU8),
        "u16" => Some(TokenKind::KwU16),
        "u32" => Some(TokenKind::KwU32),
        "u64" => Some(TokenKind::KwU64),
        "usize" => Some(TokenKind::KwUsize),
        "i8" => Some(TokenKind::KwI8),
        "i16" => Some(TokenKind::KwI16),
        "i32" => Some(TokenKind::KwI32),
        "i64" => Some(TokenKind::KwI64),
        "isize" => Some(TokenKind::KwIsize),
        "bool" => Some(TokenKind::KwBool),
        "char" => Some(TokenKind::KwChar),
        "str" => Some(TokenKind::KwStr),
        "int" => Some(TokenKind::KwInt),
        "nat" => Some(TokenKind::KwNat),
        "prop" => Some(TokenKind::KwProp),
        "seq" => Some(TokenKind::KwSeq),

        _ => None,
    }
}

/// Returns `true` for identifiers reserved for planned v0.2+ language features.
pub fn is_reserved_future_keyword(s: &str) -> bool {
    matches!(
        s,
        "super"
            | "crate"
            | "extern"
            | "where"
            | "static"
            | "ref"
            | "move"
            | "in"
            | "lemma"
            | "pure"
    )
}
