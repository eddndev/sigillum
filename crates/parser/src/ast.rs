//! Owned AST for Sigillum v0.
//!
//! Preserves Achronyme's pure-AST + dense [`ExprId`] side-table architecture:
//! every [`Expr`] receives a unique non-zero `ExprId(u32)` at parse time so
//! downstream passes (resolver, modal checker, borrow checker, VCGen) attach
//! metadata in external tables without mutating the AST.

pub use diagnostics::Span;
pub use lexer::{IntBase, IntSuffix, Symbol};

/// Dense, unique identifier assigned to every [`Expr`] at parse time.
///
/// `ExprId(0)` is reserved for [`ExprId::SYNTHETIC`] nodes constructed outside
/// the parser.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExprId(u32);

impl ExprId {
    pub const SYNTHETIC: Self = Self(0);

    #[inline]
    pub const fn from_raw(n: u32) -> Self {
        Self(n)
    }

    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0
    }

    #[inline]
    pub const fn is_synthetic(self) -> bool {
        self.0 == Self::SYNTHETIC.0
    }
}

/// Visibility modifier (`pub` or private).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Private,
    Public,
}

/// An attribute attached to an item or statement (`#[inline]`, `#[copy]`, `#![...]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attribute {
    pub is_inner: bool,
    pub name: Symbol,
    pub args: Vec<Expr>,
    pub span: Span,
}

/// Complete parsed source file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub inner_docs: Vec<Span>,
    pub inner_attrs: Vec<Attribute>,
    pub items: Vec<Item>,
}

impl Program {
    /// Visit every item in the program (recursing into inline `Item::Mod` bodies)
    /// in deterministic pre-order DFS.
    pub fn visit_items<'a>(&'a self, f: &mut impl FnMut(&'a Item)) {
        fn walk<'a>(items: &'a [Item], f: &mut impl FnMut(&'a Item)) {
            for item in items {
                f(item);
                if let Item::Mod(m) = item
                    && let Some(sub) = &m.items
                {
                    walk(sub, f);
                }
            }
        }
        walk(&self.items, f);
    }

    /// Collect all function declarations across all modules and `impl` blocks in deterministic pre-order DFS.
    pub fn collect_fn_decls(&self) -> Vec<&FnDecl> {
        let mut out = Vec::new();
        self.visit_items(&mut |item| match item {
            Item::Fn(f) => out.push(f),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    out.push(m);
                }
            }
            _ => {}
        });
        out
    }

    /// Collect all theorem declarations across all modules and trait `impl` law proofs in deterministic pre-order DFS.
    pub fn collect_theorem_decls(&self) -> Vec<&TheoremDecl> {
        let mut out = Vec::new();
        self.visit_items(&mut |item| match item {
            Item::Theorem(t) => out.push(t),
            Item::Impl(imp) => {
                for p in &imp.proofs {
                    out.push(p);
                }
            }
            _ => {}
        });
        out
    }

    /// Collect all axiom declarations across all modules in deterministic pre-order DFS.
    pub fn collect_axiom_decls(&self) -> Vec<&AxiomDecl> {
        let mut out = Vec::new();
        self.visit_items(&mut |item| {
            if let Item::Axiom(a) = item {
                out.push(a);
            }
        });
        out
    }

    /// Collect all constant declarations across all modules in deterministic pre-order DFS.
    pub fn collect_const_decls(&self) -> Vec<&ConstDecl> {
        let mut out = Vec::new();
        self.visit_items(&mut |item| {
            if let Item::Const(c) = item {
                out.push(c);
            }
        });
        out
    }

    /// Collect all `extern` function declarations across all modules in deterministic pre-order DFS.
    pub fn collect_extern_fn_decls(&self) -> Vec<(&ExternBlockDecl, &ExternFnDecl)> {
        let mut out = Vec::new();
        self.visit_items(&mut |item| {
            if let Item::ExternBlock(eb) = item {
                for f in &eb.fns {
                    out.push((eb, f));
                }
            }
        });
        out
    }
}

/// Top-level declarations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Fn(FnDecl),
    ExternBlock(ExternBlockDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Trait(TraitDecl),
    Impl(ImplDecl),
    Theorem(TheoremDecl),
    Axiom(AxiomDecl),
    Const(ConstDecl),
    TypeAlias(TypeAliasDecl),
    Mod(ModDecl),
    Use(UseDecl),
    Error { span: Span },
}

/// Foreign function interface block (`extern "C" { ... }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternBlockDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub abi: String,
    pub abi_span: Span,
    pub fns: Vec<ExternFnDecl>,
    pub span: Span,
}

/// Foreign function signature declared inside an `extern "C" { ... }` block (ends with `;`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternFnDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    pub contracts: Vec<ContractClause>,
    pub span: Span,
}

/// Trait declaration with abstract method signatures and mathematical laws (`trait Ord { ... }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub methods: Vec<TraitMethodDecl>,
    pub laws: Vec<TraitLawDecl>,
    pub span: Span,
}

/// Method or `spec fn` signature declared inside a `trait` (ends with `;`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitMethodDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub is_unsafe: bool,
    pub kind: FnKind,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub receiver: Option<SelfReceiver>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    pub contracts: Vec<ContractClause>,
    pub span: Span,
}

/// Mathematical law (`theorem law_name(...) requires ... ensures ...;`) inside a `trait`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitLawDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub contracts: Vec<ContractClause>,
    pub span: Span,
}

/// Single trait bound path on a generic type parameter (`Ord`, `core::ord::Ord`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitBound {
    pub path: Vec<Symbol>,
    pub span: Span,
}

/// Method receiver shorthand (`self`, `mut self`, `&self`, `&'a mut self`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelfReceiver {
    Value {
        is_mut: bool,
        span: Span,
    },
    Ref {
        lifetime: Option<Symbol>,
        is_mut: bool,
        span: Span,
    },
}

/// Inherent `impl<...> TargetTy { methods... }` or trait `impl<...> Trait for TargetTy { methods... proofs... }` block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub generics: Vec<GenericParam>,
    pub trait_ref: Option<TypeExpr>,
    pub target_ty: TypeExpr,
    pub methods: Vec<FnDecl>,
    pub proofs: Vec<TheoremDecl>,
    pub span: Span,
}

/// Execution/verification mode qualifier on a function declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnKind {
    /// Standard runtime function (`fn`): memory-safe, UB-free.
    Exec,
    /// Sealed total runtime function (`sealed fn`): requires `decreases`, total correctness.
    Sealed,
    /// Erased pure mathematical specification function (`spec fn`).
    Spec,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub is_unsafe: bool,
    pub kind: FnKind,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub receiver: Option<SelfReceiver>,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    pub contracts: Vec<ContractClause>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub invariants: Vec<ContractClause>,
    pub fields: Vec<StructField>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructField {
    pub docs: Vec<Span>,
    pub vis: Visibility,
    pub name: Symbol,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub variants: Vec<EnumVariant>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumVariant {
    pub docs: Vec<Span>,
    pub name: Symbol,
    /// Empty for unit variants (`None`), non-empty for tuple variants (`Found(usize)`).
    pub fields: Vec<TypeExpr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoremDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub contracts: Vec<ContractClause>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxiomDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub contracts: Vec<ContractClause>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub name: Symbol,
    pub ty: TypeExpr,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeAliasDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub name: Symbol,
    pub generics: Vec<GenericParam>,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub name: Symbol,
    /// `None` for out-of-line `mod foo;`, `Some(items)` for inline `mod foo { ... }`.
    pub items: Option<Vec<Item>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UseDecl {
    pub docs: Vec<Span>,
    pub attrs: Vec<Attribute>,
    pub vis: Visibility,
    pub tree: UseTree,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UseTree {
    Name {
        name: Symbol,
        alias: Option<Symbol>,
        span: Span,
    },
    Path {
        prefix: Symbol,
        prefix_span: Span,
        tree: Box<UseTree>,
        span: Span,
    },
    Group {
        items: Vec<UseTree>,
        span: Span,
    },
}

impl UseTree {
    pub fn span(&self) -> Span {
        match self {
            Self::Name { span, .. } | Self::Path { span, .. } | Self::Group { span, .. } => *span,
        }
    }
}

/// Function / theorem parameter (`ghost? mut? name: Type`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub is_ghost: bool,
    pub is_mut: bool,
    pub name: Symbol,
    pub ty: TypeExpr,
    pub span: Span,
}

/// Generic parameter in `<'a, T, const N: usize>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenericParam {
    Lifetime {
        name: Symbol,
        span: Span,
    },
    Type {
        name: Symbol,
        is_copy: bool,
        bounds: Vec<TraitBound>,
        span: Span,
    },
    Const {
        name: Symbol,
        ty: TypeExpr,
        span: Span,
    },
}

/// Generic argument in `<'a, u64, { N >> 1 }>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenericArg {
    Lifetime { name: Symbol, span: Span },
    Type(TypeExpr),
    Const(Expr),
}

/// Contract clause on a function, theorem, axiom, or loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContractClause {
    Requires { expr: Expr, span: Span },
    Ensures { expr: Expr, span: Span },
    Invariant { expr: Expr, span: Span },
    Decreases { expr: Expr, span: Span },
}

/// Built-in reserved primitive and specification type names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrimType {
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
    Bool,
    Char,
    Str,
    Int,
    Nat,
    Prop,
}

/// Type expression AST.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeExpr {
    Primitive {
        prim: PrimType,
        span: Span,
    },
    Unit {
        span: Span,
    },
    Never {
        span: Span,
    },
    /// Built-in erased sequence sort `seq<T>`.
    Seq {
        elem: Box<TypeExpr>,
        span: Span,
    },
    /// Named path type with optional generic arguments (`Point`, `mod::Buf<'a, u8, 16>`).
    Path {
        segments: Vec<Symbol>,
        generics: Vec<GenericArg>,
        span: Span,
    },
    /// Tuple type `(T1, T2, ...)`.
    Tuple {
        elems: Vec<TypeExpr>,
        span: Span,
    },
    /// Fixed-size array `[T; N]`.
    Array {
        elem: Box<TypeExpr>,
        len: Box<Expr>,
        span: Span,
    },
    /// Dynamically sized slice `[T]` (valid behind `&` / `&mut`).
    Slice {
        elem: Box<TypeExpr>,
        span: Span,
    },
    /// Reference `&'a? mut? T`.
    Ref {
        lifetime: Option<Symbol>,
        is_mut: bool,
        inner: Box<TypeExpr>,
        span: Span,
    },
    /// Raw pointer `*const T` or `*mut T`.
    RawPtr {
        is_mut: bool,
        inner: Box<TypeExpr>,
        span: Span,
    },
    /// `Self` type inside an `impl` block or `struct` invariant.
    SelfType {
        span: Span,
    },
    Error {
        span: Span,
    },
}

impl TypeExpr {
    pub fn span(&self) -> Span {
        match self {
            Self::Primitive { span, .. }
            | Self::Unit { span }
            | Self::Never { span }
            | Self::Seq { span, .. }
            | Self::Path { span, .. }
            | Self::Tuple { span, .. }
            | Self::Array { span, .. }
            | Self::Slice { span, .. }
            | Self::Ref { span, .. }
            | Self::RawPtr { span, .. }
            | Self::SelfType { span }
            | Self::Error { span } => *span,
        }
    }
}

/// Brace-delimited block `{ stmts... tail? }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

/// Statements inside a block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Let {
        is_ghost: bool,
        is_mut: bool,
        /// `None` represents a wildcard discard binding (`let _ = ...;`).
        name: Option<Symbol>,
        ty: Option<TypeExpr>,
        value: Expr,
        span: Span,
    },
    Assert {
        expr: Expr,
        span: Span,
    },
    Assume {
        expr: Expr,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Break {
        span: Span,
    },
    Continue {
        span: Span,
    },
    Expr {
        expr: Expr,
        has_semi: bool,
        span: Span,
    },
    Error {
        span: Span,
    },
}

/// Quantifier binder `(x: int)` inside `forall(...)` / `exists(...)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantBinder {
    pub name: Symbol,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuantifierKind {
    Forall,
    Exists,
}

/// Field initializer in a struct literal `Point { x: 1, y }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructLitField {
    pub name: Symbol,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ElseBranch {
    Block(Block),
    If(Box<Expr>),
}

/// Pattern in a `match` arm.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    Wildcard {
        span: Span,
    },
    Ident {
        name: Symbol,
        span: Span,
    },
    Variant {
        segments: Vec<Symbol>,
        generics: Vec<GenericArg>,
        fields: Vec<Pattern>,
        span: Span,
    },
    BoolLit {
        value: bool,
        span: Span,
    },
    IntLit {
        base: IntBase,
        suffix: Option<IntSuffix>,
        neg: bool,
        span: Span,
    },
    Tuple {
        elems: Vec<Pattern>,
        span: Span,
    },
}

impl Pattern {
    pub fn span(&self) -> Span {
        match self {
            Self::Wildcard { span }
            | Self::Ident { span, .. }
            | Self::Variant { span, .. }
            | Self::BoolLit { span, .. }
            | Self::IntLit { span, .. }
            | Self::Tuple { span, .. } => *span,
        }
    }
}

/// Single arm `pat => body` inside a `match` expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArm {
    pub pat: Pattern,
    pub body: Expr,
    pub span: Span,
}

/// Binary operators (non-assignment).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    // Spec logical
    Iff,
    Implies,
    // Boolean logical
    Or,
    And,
    // Comparison
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    // Bitwise
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    // Arithmetic
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

/// Assignment operators (non-associative, evaluate to `()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    RemAssign,
    BitAndAssign,
    BitOrAssign,
    BitXorAssign,
    ShlAssign,
    ShrAssign,
}

/// Prefix unary operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
    Deref,
    Ref,
    RefMut,
}

/// Expression AST — every node carries a dense [`ExprId`] and compact [`Span`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    IntLit {
        id: ExprId,
        base: IntBase,
        suffix: Option<IntSuffix>,
        span: Span,
    },
    BoolLit {
        id: ExprId,
        value: bool,
        span: Span,
    },
    CharLit {
        id: ExprId,
        value: char,
        span: Span,
    },
    ByteLit {
        id: ExprId,
        value: u8,
        span: Span,
    },
    StringLit {
        id: ExprId,
        span: Span,
    },
    ByteStringLit {
        id: ExprId,
        span: Span,
    },
    Unit {
        id: ExprId,
        span: Span,
    },
    /// Special `result` identifier bound in `ensures` clauses.
    Result {
        id: ExprId,
        span: Span,
    },
    /// `old(expr)` pre-state reference for `&mut` parameters in `ensures`.
    Old {
        id: ExprId,
        expr: Box<Expr>,
        span: Span,
    },
    /// Identifier or path with optional turbofish (`x`, `usize::MAX`, `zero::<u64, 16>`).
    Path {
        id: ExprId,
        segments: Vec<Symbol>,
        generics: Vec<GenericArg>,
        span: Span,
    },
    Unary {
        id: ExprId,
        op: UnaryOp,
        operand: Box<Expr>,
        span: Span,
    },
    Binary {
        id: ExprId,
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    Assign {
        id: ExprId,
        op: AssignOp,
        target: Box<Expr>,
        value: Box<Expr>,
        span: Span,
    },
    /// Checked machine numeric cast `expr as Type`.
    Cast {
        id: ExprId,
        expr: Box<Expr>,
        ty: TypeExpr,
        span: Span,
    },
    /// Postfix logical view projection `expr@` (valid in Spec / Proof).
    View {
        id: ExprId,
        expr: Box<Expr>,
        span: Span,
    },
    /// Range expression `lo..hi`, `lo..=hi`, `..hi`, `lo..`, `..`.
    Range {
        id: ExprId,
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
        inclusive: bool,
        span: Span,
    },
    /// Quantifier `forall(x: T, ...) body` or `exists(x: T, ...) body`.
    Quantifier {
        id: ExprId,
        kind: QuantifierKind,
        binders: Vec<QuantBinder>,
        body: Box<Expr>,
        span: Span,
    },
    Call {
        id: ExprId,
        callee: Box<Expr>,
        args: Vec<Expr>,
        span: Span,
    },
    MethodCall {
        id: ExprId,
        receiver: Box<Expr>,
        method: Symbol,
        generics: Vec<GenericArg>,
        args: Vec<Expr>,
        span: Span,
    },
    FieldAccess {
        id: ExprId,
        target: Box<Expr>,
        field: Symbol,
        span: Span,
    },
    TupleIndex {
        id: ExprId,
        target: Box<Expr>,
        index: u32,
        span: Span,
    },
    Index {
        id: ExprId,
        target: Box<Expr>,
        index: Box<Expr>,
        span: Span,
    },
    Tuple {
        id: ExprId,
        elems: Vec<Expr>,
        span: Span,
    },
    Array {
        id: ExprId,
        elems: Vec<Expr>,
        span: Span,
    },
    ArrayRepeat {
        id: ExprId,
        value: Box<Expr>,
        count: Box<Expr>,
        span: Span,
    },
    StructLit {
        id: ExprId,
        segments: Vec<Symbol>,
        generics: Vec<GenericArg>,
        fields: Vec<StructLitField>,
        span: Span,
    },
    Block {
        id: ExprId,
        block: Block,
        span: Span,
    },
    ProofBlock {
        id: ExprId,
        block: Block,
        span: Span,
    },
    UnsafeBlock {
        id: ExprId,
        block: Block,
        span: Span,
    },
    If {
        id: ExprId,
        cond: Box<Expr>,
        then_block: Block,
        else_branch: Option<ElseBranch>,
        span: Span,
    },
    While {
        id: ExprId,
        cond: Box<Expr>,
        contracts: Vec<ContractClause>,
        body: Block,
        span: Span,
    },
    Loop {
        id: ExprId,
        contracts: Vec<ContractClause>,
        body: Block,
        span: Span,
    },
    Match {
        id: ExprId,
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
        span: Span,
    },
    Error {
        id: ExprId,
        span: Span,
    },
}

impl Expr {
    pub fn id(&self) -> ExprId {
        match self {
            Self::IntLit { id, .. }
            | Self::BoolLit { id, .. }
            | Self::CharLit { id, .. }
            | Self::ByteLit { id, .. }
            | Self::StringLit { id, .. }
            | Self::ByteStringLit { id, .. }
            | Self::Unit { id, .. }
            | Self::Result { id, .. }
            | Self::Old { id, .. }
            | Self::Path { id, .. }
            | Self::Unary { id, .. }
            | Self::Binary { id, .. }
            | Self::Assign { id, .. }
            | Self::Cast { id, .. }
            | Self::View { id, .. }
            | Self::Range { id, .. }
            | Self::Quantifier { id, .. }
            | Self::Call { id, .. }
            | Self::MethodCall { id, .. }
            | Self::FieldAccess { id, .. }
            | Self::TupleIndex { id, .. }
            | Self::Index { id, .. }
            | Self::Tuple { id, .. }
            | Self::Array { id, .. }
            | Self::ArrayRepeat { id, .. }
            | Self::StructLit { id, .. }
            | Self::Block { id, .. }
            | Self::ProofBlock { id, .. }
            | Self::UnsafeBlock { id, .. }
            | Self::If { id, .. }
            | Self::While { id, .. }
            | Self::Loop { id, .. }
            | Self::Match { id, .. }
            | Self::Error { id, .. } => *id,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            Self::IntLit { span, .. }
            | Self::BoolLit { span, .. }
            | Self::CharLit { span, .. }
            | Self::ByteLit { span, .. }
            | Self::StringLit { span, .. }
            | Self::ByteStringLit { span, .. }
            | Self::Unit { span, .. }
            | Self::Result { span, .. }
            | Self::Old { span, .. }
            | Self::Path { span, .. }
            | Self::Unary { span, .. }
            | Self::Binary { span, .. }
            | Self::Assign { span, .. }
            | Self::Cast { span, .. }
            | Self::View { span, .. }
            | Self::Range { span, .. }
            | Self::Quantifier { span, .. }
            | Self::Call { span, .. }
            | Self::MethodCall { span, .. }
            | Self::FieldAccess { span, .. }
            | Self::TupleIndex { span, .. }
            | Self::Index { span, .. }
            | Self::Tuple { span, .. }
            | Self::Array { span, .. }
            | Self::ArrayRepeat { span, .. }
            | Self::StructLit { span, .. }
            | Self::Block { span, .. }
            | Self::ProofBlock { span, .. }
            | Self::UnsafeBlock { span, .. }
            | Self::If { span, .. }
            | Self::While { span, .. }
            | Self::Loop { span, .. }
            | Self::Match { span, .. }
            | Self::Error { span, .. } => *span,
        }
    }

    /// Returns `true` for block-terminated expressions that do not require a
    /// trailing `;` when used as a statement inside a block.
    pub fn is_block_like(&self) -> bool {
        matches!(
            self,
            Self::Block { .. }
                | Self::ProofBlock { .. }
                | Self::UnsafeBlock { .. }
                | Self::If { .. }
                | Self::While { .. }
                | Self::Loop { .. }
                | Self::Match { .. }
        )
    }
}
