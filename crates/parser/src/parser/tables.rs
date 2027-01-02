use lexer::{Token, TokenKind};

use crate::ast::{AssignOp, BinOp};

/// Non-associative operator groups enforced immediately after parsing the RHS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NonAssocGroup {
    Assign,
    Range,
    Iff,
    Comparison,
}

/// Binding power for prefix quantifiers (`forall(...)`, `exists(...)`).
pub(super) const QUANTIFIER_R_BP: u8 = 6;
/// Binding power for checked casts (`expr as Type`).
pub(super) const CAST_L_BP: u8 = 29;
/// Binding power for prefix unary operators (`-`, `!`, `*`, `&`, `&mut`).
pub(super) const PREFIX_R_BP: u8 = 31;
/// Binding power for postfix operators (`(...)`, `[...]`, `.f`, `.0`, `@`).
pub(super) const POSTFIX_L_BP: u8 = 33;

/// Returns `(left_bp, right_bp)` for infix operators (matching `proposals/01-tokens.md`).
pub(super) fn infix_bp(kind: TokenKind) -> Option<(u8, u8)> {
    Some(match kind {
        // Level 1: Assignment (non-associative)
        TokenKind::Eq
        | TokenKind::PlusEq
        | TokenKind::MinusEq
        | TokenKind::StarEq
        | TokenKind::SlashEq
        | TokenKind::PercentEq
        | TokenKind::AmpEq
        | TokenKind::PipeEq
        | TokenKind::CaretEq
        | TokenKind::ShlEq
        | TokenKind::ShrEq => (2, 3),

        // Level 2: Range (non-associative)
        TokenKind::DotDot | TokenKind::DotDotEq => (4, 5),

        // Level 4: Equivalence `<==>` (non-associative)
        TokenKind::Iff => (7, 8),

        // Level 5: Implication `==>` (right-associative)
        TokenKind::Implies => (10, 9),

        // Level 6: Logical OR
        TokenKind::PipePipe => (11, 12),

        // Level 7: Logical AND
        TokenKind::AmpAmp => (13, 14),

        // Level 8: Comparison (non-associative)
        TokenKind::EqEq
        | TokenKind::Ne
        | TokenKind::Lt
        | TokenKind::Le
        | TokenKind::Gt
        | TokenKind::Ge => (15, 16),

        // Level 9: Bitwise OR
        TokenKind::Pipe => (17, 18),

        // Level 10: Bitwise XOR
        TokenKind::Caret => (19, 20),

        // Level 11: Bitwise AND
        TokenKind::Amp => (21, 22),

        // Level 12: Shifts
        TokenKind::Shl | TokenKind::Shr => (23, 24),

        // Level 13: Additive
        TokenKind::Plus | TokenKind::Minus => (25, 26),

        // Level 14: Multiplicative
        TokenKind::Star | TokenKind::Slash | TokenKind::Percent => (27, 28),

        _ => return None,
    })
}

pub(super) fn non_assoc_group(kind: TokenKind) -> Option<NonAssocGroup> {
    Some(match kind {
        TokenKind::Eq
        | TokenKind::PlusEq
        | TokenKind::MinusEq
        | TokenKind::StarEq
        | TokenKind::SlashEq
        | TokenKind::PercentEq
        | TokenKind::AmpEq
        | TokenKind::PipeEq
        | TokenKind::CaretEq
        | TokenKind::ShlEq
        | TokenKind::ShrEq => NonAssocGroup::Assign,
        TokenKind::DotDot | TokenKind::DotDotEq => NonAssocGroup::Range,
        TokenKind::Iff => NonAssocGroup::Iff,
        TokenKind::EqEq
        | TokenKind::Ne
        | TokenKind::Lt
        | TokenKind::Le
        | TokenKind::Gt
        | TokenKind::Ge => NonAssocGroup::Comparison,
        _ => return None,
    })
}

pub(super) fn token_to_assign_op(kind: TokenKind) -> Option<AssignOp> {
    Some(match kind {
        TokenKind::Eq => AssignOp::Assign,
        TokenKind::PlusEq => AssignOp::AddAssign,
        TokenKind::MinusEq => AssignOp::SubAssign,
        TokenKind::StarEq => AssignOp::MulAssign,
        TokenKind::SlashEq => AssignOp::DivAssign,
        TokenKind::PercentEq => AssignOp::RemAssign,
        TokenKind::AmpEq => AssignOp::BitAndAssign,
        TokenKind::PipeEq => AssignOp::BitOrAssign,
        TokenKind::CaretEq => AssignOp::BitXorAssign,
        TokenKind::ShlEq => AssignOp::ShlAssign,
        TokenKind::ShrEq => AssignOp::ShrAssign,
        _ => return None,
    })
}

pub(super) fn token_to_binop(kind: TokenKind) -> BinOp {
    match kind {
        TokenKind::Iff => BinOp::Iff,
        TokenKind::Implies => BinOp::Implies,
        TokenKind::PipePipe => BinOp::Or,
        TokenKind::AmpAmp => BinOp::And,
        TokenKind::EqEq => BinOp::Eq,
        TokenKind::Ne => BinOp::Ne,
        TokenKind::Lt => BinOp::Lt,
        TokenKind::Le => BinOp::Le,
        TokenKind::Gt => BinOp::Gt,
        TokenKind::Ge => BinOp::Ge,
        TokenKind::Pipe => BinOp::BitOr,
        TokenKind::Caret => BinOp::BitXor,
        TokenKind::Amp => BinOp::BitAnd,
        TokenKind::Shl => BinOp::Shl,
        TokenKind::Shr => BinOp::Shr,
        TokenKind::Plus => BinOp::Add,
        TokenKind::Minus => BinOp::Sub,
        TokenKind::Star => BinOp::Mul,
        TokenKind::Slash => BinOp::Div,
        TokenKind::Percent => BinOp::Rem,
        _ => unreachable!("not a binary operator: {kind:?}"),
    }
}

pub(super) fn kind_name(kind: TokenKind) -> &'static str {
    match kind {
        TokenKind::Ident(_) => "identifier",
        TokenKind::Lifetime(_) => "lifetime",
        TokenKind::Underscore => "_",
        TokenKind::IntLit { .. } => "integer literal",
        TokenKind::BoolLit(true) => "true",
        TokenKind::BoolLit(false) => "false",
        TokenKind::CharLit(_) => "char literal",
        TokenKind::ByteLit(_) => "byte literal",
        TokenKind::StringLit => "string literal",
        TokenKind::ByteStringLit => "byte string literal",
        TokenKind::OuterDoc => "doc comment",
        TokenKind::InnerDoc => "inner doc comment",
        TokenKind::KwFn => "fn",
        TokenKind::KwExtern => "extern",
        TokenKind::KwStruct => "struct",
        TokenKind::KwEnum => "enum",
        TokenKind::KwTrait => "trait",
        TokenKind::KwImpl => "impl",
        TokenKind::KwFor => "for",
        TokenKind::KwSelf(_) => "self",
        TokenKind::KwSelfType(_) => "Self",
        TokenKind::KwConst => "const",
        TokenKind::KwType => "type",
        TokenKind::KwMod => "mod",
        TokenKind::KwUse => "use",
        TokenKind::KwPub => "pub",
        TokenKind::KwLet => "let",
        TokenKind::KwMut => "mut",
        TokenKind::KwAs => "as",
        TokenKind::KwUnsafe => "unsafe",
        TokenKind::KwIf => "if",
        TokenKind::KwElse => "else",
        TokenKind::KwMatch => "match",
        TokenKind::KwWhile => "while",
        TokenKind::KwLoop => "loop",
        TokenKind::KwBreak => "break",
        TokenKind::KwContinue => "continue",
        TokenKind::KwReturn => "return",
        TokenKind::KwSealed => "sealed",
        TokenKind::KwSpec => "spec",
        TokenKind::KwTheorem => "theorem",
        TokenKind::KwAxiom => "axiom",
        TokenKind::KwRequires => "requires",
        TokenKind::KwEnsures => "ensures",
        TokenKind::KwInvariant => "invariant",
        TokenKind::KwDecreases => "decreases",
        TokenKind::KwGhost => "ghost",
        TokenKind::KwProof => "proof",
        TokenKind::KwAssert => "assert",
        TokenKind::KwAssume => "assume",
        TokenKind::KwForall => "forall",
        TokenKind::KwExists => "exists",
        TokenKind::KwOld => "old",
        TokenKind::KwResult => "result",
        TokenKind::KwU8 => "u8",
        TokenKind::KwU16 => "u16",
        TokenKind::KwU32 => "u32",
        TokenKind::KwU64 => "u64",
        TokenKind::KwUsize => "usize",
        TokenKind::KwI8 => "i8",
        TokenKind::KwI16 => "i16",
        TokenKind::KwI32 => "i32",
        TokenKind::KwI64 => "i64",
        TokenKind::KwIsize => "isize",
        TokenKind::KwBool => "bool",
        TokenKind::KwChar => "char",
        TokenKind::KwStr => "str",
        TokenKind::KwInt => "int",
        TokenKind::KwNat => "nat",
        TokenKind::KwProp => "prop",
        TokenKind::KwSeq => "seq",
        TokenKind::Reserved(_) => "reserved keyword",
        TokenKind::LParen => "(",
        TokenKind::RParen => ")",
        TokenKind::LBracket => "[",
        TokenKind::RBracket => "]",
        TokenKind::LBrace => "{",
        TokenKind::RBrace => "}",
        TokenKind::Comma => ",",
        TokenKind::Semi => ";",
        TokenKind::Colon => ":",
        TokenKind::ColonColon => "::",
        TokenKind::Arrow => "->",
        TokenKind::FatArrow => "=>",
        TokenKind::Dot => ".",
        TokenKind::DotDot => "..",
        TokenKind::DotDotEq => "..=",
        TokenKind::Pound => "#",
        TokenKind::At => "@",
        TokenKind::Plus => "+",
        TokenKind::Minus => "-",
        TokenKind::Star => "*",
        TokenKind::Slash => "/",
        TokenKind::Percent => "%",
        TokenKind::Amp => "&",
        TokenKind::Pipe => "|",
        TokenKind::Caret => "^",
        TokenKind::Shl => "<<",
        TokenKind::Shr => ">>",
        TokenKind::Bang => "!",
        TokenKind::AmpAmp => "&&",
        TokenKind::PipePipe => "||",
        TokenKind::Implies => "==>",
        TokenKind::Iff => "<==>",
        TokenKind::EqEq => "==",
        TokenKind::Ne => "!=",
        TokenKind::Lt => "<",
        TokenKind::Le => "<=",
        TokenKind::Gt => ">",
        TokenKind::Ge => ">=",
        TokenKind::Eq => "=",
        TokenKind::PlusEq => "+=",
        TokenKind::MinusEq => "-=",
        TokenKind::StarEq => "*=",
        TokenKind::SlashEq => "/=",
        TokenKind::PercentEq => "%=",
        TokenKind::AmpEq => "&=",
        TokenKind::PipeEq => "|=",
        TokenKind::CaretEq => "^=",
        TokenKind::ShlEq => "<<=",
        TokenKind::ShrEq => ">>=",
        TokenKind::Error => "invalid token",
        TokenKind::Eof => "end of file",
    }
}

pub(super) fn tok_display(src: &str, tok: Token) -> String {
    if tok.kind == TokenKind::Eof {
        return "end of file".to_string();
    }
    let range = tok.span.range();
    if range.start < range.end && range.end <= src.len() {
        src[range].to_string()
    } else {
        kind_name(tok.kind).to_string()
    }
}
