use diagnostics::{ColorMode, DiagnosticBag, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use parser::{
    BinOp, ContractClause, Expr, ExprId, FnKind, Item, Pattern, PrimType, Program, QuantifierKind,
    Stmt, TypeExpr, UnaryOp, UseTree, Visibility, parse_source, parse_source_with_base,
};

fn parse(src: &str) -> (Program, Interner, DiagnosticBag, SourceMap) {
    let mut sm = SourceMap::new();
    let file = sm.add_file("test.sgl", src);
    let mut interner = Interner::new();
    let (program, diags) = parse_source(file, src, &mut interner);
    (program, interner, diags, sm)
}

fn assert_no_errors(diags: &DiagnosticBag, sm: &SourceMap) {
    if diags.has_errors() {
        let renderer = DiagnosticRenderer::new(sm, ColorMode::Never);
        panic!(
            "unexpected parse diagnostics:\n{}",
            renderer.render_all(diags.as_slice())
        );
    }
}

#[test]
fn parses_zero_prefix_example() {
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
        buf[i] = 0x00_u8;
        i += 1usize;
    }
}"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 1);

    let Item::Fn(f) = &prog.items[0] else {
        panic!("expected fn item");
    };
    assert_eq!(f.vis, Visibility::Public);
    assert_eq!(f.kind, FnKind::Sealed);
    assert_eq!(interner.resolve(f.name), "zero_prefix");
    assert_eq!(f.docs.len(), 1);
    assert_eq!(f.attrs.len(), 1);
    assert_eq!(interner.resolve(f.attrs[0].name), "inline");
    assert_eq!(f.generics.len(), 1);
    assert_eq!(f.params.len(), 2);
    assert_eq!(f.contracts.len(), 2);
    assert!(matches!(f.contracts[0], ContractClause::Requires { .. }));
    assert!(matches!(f.contracts[1], ContractClause::Ensures { .. }));
}

#[test]
fn parses_full_binary_search_example() {
    let src = r#"
spec fn is_sorted(s: seq<int>) -> prop {
    forall(i: int, j: int) 0 <= i && i <= j && j < s.len() ==> s[i] <= s[j]
}

theorem lemma_sorted_prefix_lt(s: seq<int>, mid: int, key: int)
    requires is_sorted(s)
    requires 0 <= mid && mid < s.len()
    requires s[mid] < key
    ensures forall(k: int) 0 <= k && k <= mid ==> s[k] < key
{
}

pub sealed fn binary_search<'a>(xs: &'a [u64], key: u64) -> (usize, bool)
    requires is_sorted(xs@)
    ensures result.1 ==> (result.0@ < xs@.len() && xs@[result.0@] == key@)
    ensures !result.1 ==> (
        result.0@ <= xs@.len()
        && (forall(k: int) 0 <= k && k < result.0@ ==> xs@[k] < key@)
        && (forall(k: int) result.0@ <= k && k < xs@.len() ==> key@ < xs@[k])
    )
{
    let mut lo: usize = 0usize;
    let mut hi: usize = xs.len();

    while lo < hi
        invariant lo@ <= hi@
        invariant hi@ <= xs@.len()
        invariant forall(k: int) 0 <= k && k < lo@ ==> xs@[k] < key@
        invariant forall(k: int) hi@ <= k && k < xs@.len() ==> key@ < xs@[k]
        decreases hi@ - lo@
    {
        let diff: usize = hi - lo;
        let mid: usize = lo + diff / 2usize;
        let v: u64 = xs[mid];

        if v < key {
            proof { lemma_sorted_prefix_lt(xs@, mid@, key@); }
            lo = mid + 1usize;
        } else if key < v {
            hi = mid;
        } else {
            return (mid, true);
        }
    }

    return (lo, false);
}
"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 3);

    assert!(matches!(&prog.items[0], Item::Fn(f) if f.kind == FnKind::Spec));
    assert!(matches!(&prog.items[1], Item::Theorem(t) if t.contracts.len() == 4));
    let Item::Fn(bs) = &prog.items[2] else {
        panic!("expected binary_search fn");
    };
    assert_eq!(interner.resolve(bs.name), "binary_search");
    assert_eq!(bs.kind, FnKind::Sealed);
    assert_eq!(bs.contracts.len(), 3);
    assert!(matches!(bs.return_type, Some(TypeExpr::Tuple { ref elems, .. }) if elems.len() == 2));
}

#[test]
fn parses_struct_axiom_const_type_unsafe_and_old() {
    let src = r#"
//! Module doc.
#![no_std]

#[copy]
pub struct Pair {
    pub x: u64,
    pub y: u64,
}

const MAX_LEN: usize = 64usize;
type RawBuf = *mut u8;

axiom external_bound(x: int)
    requires x >= 0
    ensures x + 1 > 0;

unsafe fn read_raw(p: *const u64) -> u64 {
    *p
}

sealed fn saturating_accum(acc: &mut u64, delta: u64, cap: u64)
    requires (*acc)@ <= cap@
    ensures old(*acc)@ + delta@ <= cap@ ==> (*acc)@ == old(*acc)@ + delta@
{
    if delta <= cap - *acc {
        *acc = *acc + delta;
    } else {
        *acc = cap;
    }
}
"#;
    let (prog, _, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.inner_docs.len(), 1);
    assert_eq!(prog.inner_attrs.len(), 1);
    assert_eq!(prog.items.len(), 6);
    assert!(matches!(prog.items[0], Item::Struct(_)));
    assert!(matches!(prog.items[1], Item::Const(_)));
    assert!(matches!(prog.items[2], Item::TypeAlias(_)));
    assert!(matches!(prog.items[3], Item::Axiom(_)));
    assert!(matches!(&prog.items[4], Item::Fn(f) if f.is_unsafe));
    assert!(matches!(&prog.items[5], Item::Fn(f) if f.kind == FnKind::Sealed));
}

#[test]
fn pratt_precedence_and_right_assoc_implies() {
    let src = r#"
spec fn prec(a: bool, b: bool, c: bool, flags: u32, mask: u32, p: &u32, xs: &[u64]) -> prop {
    let _1 = a ==> b ==> c;
    let _2 = a && b ==> c;
    let _3 = flags & mask == 0u32;
    let _4 = *p as u64;
    let _5 = xs@[0usize];
    let _6 = forall(k: int) 0 <= k && k < 10 ==> xs@[k] == 0;
    true
}
"#;
    let (prog, _, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);

    let Item::Fn(f) = &prog.items[0] else {
        panic!("expected fn");
    };
    let stmts = &f.body.stmts;
    assert_eq!(stmts.len(), 6);

    // 1. `a ==> b ==> c` is right-associative: `a ==> (b ==> c)`
    let Stmt::Let { value, .. } = &stmts[0] else {
        panic!()
    };
    assert!(matches!(
        value,
        Expr::Binary {
            op: BinOp::Implies,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Binary { op: BinOp::Implies, .. })
    ));

    // 2. `a && b ==> c` is `(a && b) ==> c`
    let Stmt::Let { value, .. } = &stmts[1] else {
        panic!()
    };
    assert!(matches!(
        value,
        Expr::Binary {
            op: BinOp::Implies,
            lhs,
            ..
        } if matches!(lhs.as_ref(), Expr::Binary { op: BinOp::And, .. })
    ));

    // 3. `flags & mask == 0u32` is `(flags & mask) == 0u32`
    let Stmt::Let { value, .. } = &stmts[2] else {
        panic!()
    };
    assert!(matches!(
        value,
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            ..
        } if matches!(lhs.as_ref(), Expr::Binary { op: BinOp::BitAnd, .. })
    ));

    // 4. `*p as u64` is `(*p) as u64`
    let Stmt::Let { value, .. } = &stmts[3] else {
        panic!()
    };
    assert!(matches!(
        value,
        Expr::Cast {
            expr,
            ty: TypeExpr::Primitive { prim: PrimType::U64, .. },
            ..
        } if matches!(expr.as_ref(), Expr::Unary { op: UnaryOp::Deref, .. })
    ));

    // 5. `xs@[0usize]` is `(xs@)[0usize]`
    let Stmt::Let { value, .. } = &stmts[4] else {
        panic!()
    };
    assert!(matches!(
        value,
        Expr::Index { target, .. } if matches!(target.as_ref(), Expr::View { .. })
    ));

    // 6. `forall(k: int) ... ==> ...` wraps the whole implication
    let Stmt::Let { value, .. } = &stmts[5] else {
        panic!()
    };
    assert!(matches!(
        value,
        Expr::Quantifier {
            kind: QuantifierKind::Forall,
            body,
            ..
        } if matches!(body.as_ref(), Expr::Binary { op: BinOp::Implies, .. })
    ));
}

#[test]
fn non_associative_operators_rejected_with_e0010() {
    for bad in [
        "fn f(a: u64, b: u64, c: u64) { let _ = a < b < c; }",
        "spec fn f(a: prop, b: prop, c: prop) -> prop { a <==> b <==> c }",
        "fn f(mut a: u64, mut b: u64) { a = b = 1u64; }",
        "fn f(a: usize, b: usize, c: usize) { let _ = a..b..c; }",
    ] {
        let (_, _, diags, _) = parse(bad);
        assert!(diags.has_errors(), "expected error for: {bad}");
        assert!(
            diags.iter().any(|d| d.code.as_deref() == Some("E0010")),
            "expected E0010 for `{bad}`, got {:?}",
            diags.as_slice()
        );
    }
}

#[test]
fn strict_call_commas_reject_missing_comma() {
    let (_, _, diags, _) = parse("fn f() { foo(a b); }");
    assert!(diags.has_errors(), "missing comma in call must fail");
}

#[test]
fn peels_nested_generics_and_double_references_cleanly() {
    let src = r#"
type Nested = Outer<Inner<'a, u8>>;
const EQ_PEEL: Box<u8>= zero::<u64, { 16usize >> 1u32 }>();

fn refs<'a>(a: &&u64, b: &&'a mut [u8], x: u64) {
    let r = &&x;
    let _ = a;
    let _ = b;
    let _ = r;
}
"#;
    let (prog, _, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 3);

    // Verify `&&u64` parsed as `Ref(Ref(u64))`
    let Item::Fn(f) = &prog.items[2] else {
        panic!()
    };
    assert!(matches!(
        &f.params[0].ty,
        TypeExpr::Ref {
            inner,
            ..
        } if matches!(inner.as_ref(), TypeExpr::Ref { .. })
    ));
}

#[test]
fn struct_lit_mode_disambiguates_conditions_and_contracts() {
    let src = r#"
struct Point { x: u64, y: u64 }

fn make(flag: bool, x: u64, y: u64) -> Point
    requires flag
{
    if flag {
        let p = Point { x: x, y };
        return p;
    }
    Point { x: 0u64, y: 0u64 }
}
"#;
    let (prog, _, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    let Item::Fn(f) = &prog.items[1] else {
        panic!()
    };
    assert!(matches!(
        f.body.tail.as_deref(),
        Some(Expr::StructLit { .. })
    ));
}

#[test]
fn depth_guards_prevent_stack_overflow() {
    // 100 nested parens
    let expr_src = format!(
        "fn f() {{ let _ = {}1{}; }}",
        "(".repeat(100),
        ")".repeat(100)
    );
    let (_, _, diags1, _) = parse(&expr_src);
    assert!(diags1.has_errors());
    assert!(
        diags1
            .iter()
            .any(|d| d.message.contains("expression nesting exceeds"))
    );

    // 100 nested blocks
    let block_src = format!("fn f() {}", "{ ".repeat(100) + &"}".repeat(100));
    let (_, _, diags2, _) = parse(&block_src);
    assert!(diags2.has_errors());
    assert!(
        diags2
            .iter()
            .any(|d| d.message.contains("block nesting exceeds"))
    );
}

#[test]
fn multi_error_recovery_continues_to_valid_items() {
    let src = r#"
fn broken( {
    let = 1;
}

pub fn valid(x: u64) -> u64 {
    x + 1u64
}
"#;
    let (prog, interner, diags, _) = parse(src);
    assert!(diags.has_errors());
    assert!(
        prog.items
            .iter()
            .any(|item| matches!(item, Item::Fn(f) if interner.resolve(f.name) == "valid")),
        "parser should recover and parse subsequent valid item"
    );
}

#[test]
fn every_parsed_expr_has_unique_non_zero_id() {
    let src = "fn f(x: u64, y: u64) -> u64 { x + y * 2u64 }";
    let (prog, _, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    let Item::Fn(f) = &prog.items[0] else {
        panic!()
    };
    let tail = f.body.tail.as_deref().unwrap();
    assert_ne!(tail.id(), ExprId::SYNTHETIC);
    let Expr::Binary { lhs, rhs, .. } = tail else {
        panic!()
    };
    assert_ne!(lhs.id(), ExprId::SYNTHETIC);
    assert_ne!(rhs.id(), ExprId::SYNTHETIC);
    assert_ne!(tail.id(), lhs.id());
    assert_ne!(tail.id(), rhs.id());
    assert_ne!(lhs.id(), rhs.id());
}

#[test]
fn block_stmt_does_not_absorb_following_deref_assignment() {
    let src = r#"
fn f(m: &mut u64) {
    proof { assert (*m)@ >= 0; }
    *m = 2u64;
}
"#;
    let (prog, _, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    let Item::Fn(f) = &prog.items[0] else {
        panic!()
    };
    assert_eq!(f.body.stmts.len(), 2);
    assert!(matches!(
        &f.body.stmts[0],
        Stmt::Expr {
            expr: Expr::ProofBlock { .. },
            ..
        }
    ));
    assert!(matches!(
        &f.body.stmts[1],
        Stmt::Expr {
            expr: Expr::Assign { .. },
            ..
        }
    ));
}

#[test]
fn parses_enum_decls_with_copy_docs_unit_and_tuple_variants() {
    let src = r#"
/// Outcome of a binary search.
#[copy]
pub enum SearchResult {
    /// Key found at index.
    Found(usize),
    /// Key absent; insertion index.
    NotFound(usize),
}

enum Mixed<T> {
    Unit,
    Single(T),
    Pair(u8, u64,),
}
"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 2);

    let Item::Enum(sr) = &prog.items[0] else {
        panic!("expected enum item");
    };
    assert_eq!(sr.vis, Visibility::Public);
    assert_eq!(sr.docs.len(), 1);
    assert_eq!(sr.attrs.len(), 1);
    assert_eq!(interner.resolve(sr.attrs[0].name), "copy");
    assert_eq!(interner.resolve(sr.name), "SearchResult");
    assert_eq!(sr.variants.len(), 2);
    assert_eq!(interner.resolve(sr.variants[0].name), "Found");
    assert_eq!(sr.variants[0].docs.len(), 1);
    assert_eq!(sr.variants[0].fields.len(), 1);
    assert_eq!(interner.resolve(sr.variants[1].name), "NotFound");
    assert_eq!(sr.variants[1].fields.len(), 1);

    let Item::Enum(mixed) = &prog.items[1] else {
        panic!("expected second enum item");
    };
    assert_eq!(mixed.generics.len(), 1);
    assert_eq!(mixed.variants.len(), 3);
    assert!(mixed.variants[0].fields.is_empty());
    assert_eq!(mixed.variants[1].fields.len(), 1);
    assert_eq!(mixed.variants[2].fields.len(), 2);
}

#[test]
fn rejects_empty_tuple_variant_parens() {
    let (_, _, diags, _) = parse("enum Bad { Foo() }");
    assert!(diags.has_errors(), "empty Foo() variant must fail to parse");
}

#[test]
fn match_block_arms_without_commas_do_not_absorb_neg_or_tuple_patterns() {
    let src = r#"
fn classify(x: i64, p: (i64, bool)) -> i64 {
    let a: i64 = match x {
        0 => { 10 }
        -1 => { 20 }
        _ => 30
    };
    let b: i64 = match p {
        (0, true) => { 1 }
        (-1, false) => { 2 }
        (v, _) => v,
    };
    a + b
}
"#;
    let (prog, _, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    let Item::Fn(f) = &prog.items[0] else {
        panic!("expected fn");
    };
    let Stmt::Let {
        value: Expr::Match { arms, .. },
        ..
    } = &f.body.stmts[0]
    else {
        panic!("expected first match");
    };
    assert_eq!(arms.len(), 3);
    assert!(matches!(arms[0].pat, Pattern::IntLit { neg: false, .. }));
    assert!(matches!(arms[1].pat, Pattern::IntLit { neg: true, .. }));
    assert!(matches!(arms[2].pat, Pattern::Wildcard { .. }));

    let Stmt::Let {
        value: Expr::Match { arms: arms2, .. },
        ..
    } = &f.body.stmts[1]
    else {
        panic!("expected second match");
    };
    assert_eq!(arms2.len(), 3);
    assert!(matches!(&arms2[0].pat, Pattern::Tuple { elems, .. } if elems.len() == 2));
    assert!(matches!(&arms2[1].pat, Pattern::Tuple { elems, .. } if elems.len() == 2));
    assert!(matches!(&arms2[2].pat, Pattern::Tuple { elems, .. } if elems.len() == 2));
}

#[test]
fn match_stmt_does_not_absorb_following_deref_assignment_and_disallows_struct_lit_scrutinee() {
    let src = r#"
enum Flag { On, Off }

fn f(flag: Flag, m: &mut u64) {
    match flag {
        Flag::On => { *m = 10u64; }
        Flag::Off => { *m = 20u64; }
    }
    *m = 1u64;
}
"#;
    let (prog, _, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    let Item::Fn(f) = &prog.items[1] else {
        panic!("expected fn");
    };
    assert_eq!(f.body.stmts.len(), 2);
    assert!(matches!(
        &f.body.stmts[0],
        Stmt::Expr {
            expr: Expr::Match { scrutinee, arms, .. },
            has_semi: false,
            ..
        } if matches!(scrutinee.as_ref(), Expr::Path { .. }) && arms.len() == 2
    ));
    assert!(matches!(
        &f.body.stmts[1],
        Stmt::Expr {
            expr: Expr::Assign { .. },
            ..
        }
    ));
}

#[test]
fn parses_decreases_on_spec_fn_exec_fn_and_sealed_fn() {
    let src = r#"
spec fn seq_sum(s: seq<int>, n: int) -> int
    decreases n
{
    if n <= 0 { 0 } else { seq_sum(s, n - 1) + s[n - 1] }
}

fn countdown(n: u64) -> u64
    decreases n@
{
    if n == 0u64 { 0u64 } else { countdown(n - 1u64) }
}

pub sealed fn fact(n: u64) -> u64
    requires n@ <= 12
    ensures result@ >= 1
    decreases n@
{
    if n == 0u64 { 1u64 } else { n * fact(n - 1u64) }
}
"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 3);

    let Item::Fn(f0) = &prog.items[0] else {
        panic!("expected spec fn");
    };
    assert_eq!(f0.kind, FnKind::Spec);
    assert_eq!(interner.resolve(f0.name), "seq_sum");
    assert_eq!(f0.contracts.len(), 1);
    assert!(matches!(f0.contracts[0], ContractClause::Decreases { .. }));

    let Item::Fn(f1) = &prog.items[1] else {
        panic!("expected exec fn");
    };
    assert_eq!(f1.kind, FnKind::Exec);
    assert_eq!(f1.contracts.len(), 1);
    assert!(matches!(f1.contracts[0], ContractClause::Decreases { .. }));

    let Item::Fn(f2) = &prog.items[2] else {
        panic!("expected sealed fn");
    };
    assert_eq!(f2.kind, FnKind::Sealed);
    assert_eq!(f2.contracts.len(), 3);
    assert!(matches!(f2.contracts[0], ContractClause::Requires { .. }));
    assert!(matches!(f2.contracts[1], ContractClause::Ensures { .. }));
    assert!(matches!(f2.contracts[2], ContractClause::Decreases { .. }));
}

#[test]
fn parses_copy_bounds_mid_path_turbofish_and_variant_pattern_turbofish() {
    let src = r#"
#[copy]
enum Option<T> {
    None,
    Some(T),
}

fn dup<'a, T: Copy, U>(x: T, y: U) -> (T, T, U) {
    let o1 = Option::<u64>::Some(42u64);
    let o2 = Option::<u64>::None;
    let o3 = Option::Some::<u64>(7u64);
    let _v = match o1 {
        Option::<u64>::Some(n) => n,
        Option::<u64>::None => 0u64,
    };
    let _ = o2;
    let _ = o3;
    (x, x, y)
}
"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 2);

    let Item::Fn(f) = &prog.items[1] else {
        panic!("expected fn item");
    };
    assert_eq!(f.generics.len(), 3);
    assert!(matches!(
        f.generics[0],
        parser::GenericParam::Lifetime { .. }
    ));
    match &f.generics[1] {
        parser::GenericParam::Type { name, is_copy, .. } => {
            assert_eq!(interner.resolve(*name), "T");
            assert!(*is_copy);
        }
        other => panic!("expected T: Copy, got {other:?}"),
    }
    match &f.generics[2] {
        parser::GenericParam::Type { name, is_copy, .. } => {
            assert_eq!(interner.resolve(*name), "U");
            assert!(!*is_copy);
        }
        other => panic!("expected U without Copy, got {other:?}"),
    }

    // o1: Option::<u64>::Some(42u64)
    let Stmt::Let {
        value: Expr::Call { callee, .. },
        ..
    } = &f.body.stmts[0]
    else {
        panic!("expected Call for o1");
    };
    match callee.as_ref() {
        Expr::Path {
            segments, generics, ..
        } => {
            assert_eq!(segments.len(), 2);
            assert_eq!(interner.resolve(segments[0]), "Option");
            assert_eq!(interner.resolve(segments[1]), "Some");
            assert_eq!(generics.len(), 1);
        }
        other => panic!("expected Path callee, got {other:?}"),
    }

    // o2: Option::<u64>::None
    let Stmt::Let {
        value: Expr::Path {
            segments, generics, ..
        },
        ..
    } = &f.body.stmts[1]
    else {
        panic!("expected Path for o2");
    };
    assert_eq!(segments.len(), 2);
    assert_eq!(interner.resolve(segments[0]), "Option");
    assert_eq!(interner.resolve(segments[1]), "None");
    assert_eq!(generics.len(), 1);

    // o3: Option::Some::<u64>(7u64)
    let Stmt::Let {
        value: Expr::Call { callee, .. },
        ..
    } = &f.body.stmts[2]
    else {
        panic!("expected Call for o3");
    };
    match callee.as_ref() {
        Expr::Path {
            segments, generics, ..
        } => {
            assert_eq!(segments.len(), 2);
            assert_eq!(interner.resolve(segments[0]), "Option");
            assert_eq!(interner.resolve(segments[1]), "Some");
            assert_eq!(generics.len(), 1);
        }
        other => panic!("expected Path callee, got {other:?}"),
    }

    // match arms with Pattern::Variant turbofish
    let Stmt::Let {
        value: Expr::Match { arms, .. },
        ..
    } = &f.body.stmts[3]
    else {
        panic!("expected Match");
    };
    assert_eq!(arms.len(), 2);
    match &arms[0].pat {
        Pattern::Variant {
            segments,
            generics,
            fields,
            ..
        } => {
            assert_eq!(segments.len(), 2);
            assert_eq!(generics.len(), 1);
            assert_eq!(fields.len(), 1);
        }
        other => panic!("expected Variant pattern, got {other:?}"),
    }
    match &arms[1].pat {
        Pattern::Variant {
            segments,
            generics,
            fields,
            ..
        } => {
            assert_eq!(segments.len(), 2);
            assert_eq!(generics.len(), 1);
            assert!(fields.is_empty());
        }
        other => panic!("expected Variant pattern, got {other:?}"),
    }

    // Malformed bound (missing trait path after `:`) must fail cleanly.
    let (_, _, bad_bound_diags, _) = parse("fn bad<T: >(x: T) -> T { x }");
    assert!(bad_bound_diags.has_errors());

    // Negative: duplicate turbofish in path expression must fail cleanly.
    let (_, _, dup_expr_diags, _) = parse("fn bad() { let _ = Option::<u64>::Some::<u64>(1u64); }");
    assert!(dup_expr_diags.has_errors());

    // Negative: duplicate turbofish in variant pattern must fail cleanly.
    let (_, _, dup_pat_diags, _) = parse(
        "fn bad(o: Option<u64>) -> u64 { match o { Option::<u64>::Some::<u64>(x) => x, _ => 0u64 } }",
    );
    assert!(dup_pat_diags.has_errors());
}

#[test]
fn parses_mod_declarations_nested_inline_and_dfs_helpers() {
    let src = r#"
mod ext;
pub mod pub_ext;

mod a {
    //! inner doc inside inline module
    #![allow]

    pub const C1: u64 = 1u64;
    pub fn f1() -> u64 { C1 }

    pub mod b {
        pub fn f2() -> u64 { 2u64 }
        pub theorem thm1(x: int) ensures x == x {}
        pub axiom ax1(x: int) ensures x == x;
    }
}

fn root_fn() -> u64 { 3u64 }
"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 4);

    match &prog.items[0] {
        Item::Mod(m) => {
            assert_eq!(m.vis, Visibility::Private);
            assert_eq!(interner.resolve(m.name), "ext");
            assert!(m.items.is_none());
        }
        other => panic!("expected Mod, got {other:?}"),
    }
    match &prog.items[1] {
        Item::Mod(m) => {
            assert_eq!(m.vis, Visibility::Public);
            assert_eq!(interner.resolve(m.name), "pub_ext");
            assert!(m.items.is_none());
        }
        other => panic!("expected pub Mod, got {other:?}"),
    }
    match &prog.items[2] {
        Item::Mod(m) => {
            assert_eq!(interner.resolve(m.name), "a");
            let sub = m.items.as_ref().expect("inline mod a");
            assert_eq!(sub.len(), 3);
            match &sub[2] {
                Item::Mod(b) => {
                    assert_eq!(b.vis, Visibility::Public);
                    assert_eq!(interner.resolve(b.name), "b");
                    assert_eq!(b.items.as_ref().expect("inline mod b").len(), 3);
                }
                other => panic!("expected nested Mod b, got {other:?}"),
            }
        }
        other => panic!("expected inline Mod a, got {other:?}"),
    }

    // Verify deterministic pre-order DFS collection helpers.
    let fn_names: Vec<&str> = prog
        .collect_fn_decls()
        .iter()
        .map(|f| interner.resolve(f.name))
        .collect();
    assert_eq!(fn_names, vec!["f1", "f2", "root_fn"]);
    assert_eq!(prog.collect_theorem_decls().len(), 1);
    assert_eq!(prog.collect_axiom_decls().len(), 1);
    assert_eq!(prog.collect_const_decls().len(), 1);
}

#[test]
fn parses_use_trees_aliases_groups_and_rejects_empty_group() {
    let src = r#"
use a::b;
use a::b as c;
use a::{x, y as z, sub::w};
pub use a::b::Item;
"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 4);

    // 1. `use a::b;`
    let Item::Use(u0) = &prog.items[0] else {
        panic!("expected Use");
    };
    assert_eq!(u0.vis, Visibility::Private);
    match &u0.tree {
        UseTree::Path { prefix, tree, .. } => {
            assert_eq!(interner.resolve(*prefix), "a");
            assert!(matches!(
                tree.as_ref(),
                UseTree::Name { name, alias: None, .. } if interner.resolve(*name) == "b"
            ));
        }
        other => panic!("expected UseTree::Path, got {other:?}"),
    }

    // 2. `use a::b as c;`
    let Item::Use(u1) = &prog.items[1] else {
        panic!("expected Use");
    };
    match &u1.tree {
        UseTree::Path { tree, .. } => {
            assert!(matches!(
                tree.as_ref(),
                UseTree::Name { name, alias: Some(a), .. }
                    if interner.resolve(*name) == "b" && interner.resolve(*a) == "c"
            ));
        }
        other => panic!("expected UseTree::Path, got {other:?}"),
    }

    // 3. `use a::{x, y as z, sub::w};`
    let Item::Use(u2) = &prog.items[2] else {
        panic!("expected Use");
    };
    match &u2.tree {
        UseTree::Path { prefix, tree, .. } => {
            assert_eq!(interner.resolve(*prefix), "a");
            let UseTree::Group { items, .. } = tree.as_ref() else {
                panic!("expected UseTree::Group");
            };
            assert_eq!(items.len(), 3);
            assert!(matches!(
                &items[0],
                UseTree::Name { name, alias: None, .. } if interner.resolve(*name) == "x"
            ));
            assert!(matches!(
                &items[1],
                UseTree::Name { name, alias: Some(a), .. }
                    if interner.resolve(*name) == "y" && interner.resolve(*a) == "z"
            ));
            assert!(matches!(
                &items[2],
                UseTree::Path { prefix, .. } if interner.resolve(*prefix) == "sub"
            ));
        }
        other => panic!("expected UseTree::Path, got {other:?}"),
    }

    // 4. `pub use a::b::Item;`
    let Item::Use(u3) = &prog.items[3] else {
        panic!("expected Use");
    };
    assert_eq!(u3.vis, Visibility::Public);

    // Negative: empty `{}` group must be rejected.
    let (_, _, bad_diags, _) = parse("use a::{};");
    assert!(bad_diags.has_errors());
}

#[test]
fn inline_module_error_recovery_preserves_enclosing_rbrace() {
    let src = r#"
mod broken {
    fn bad( ???
    pub fn recovered_inside() -> u64 { 1u64 }
}

fn after_mod() -> u64 { 2u64 }
"#;
    let (prog, interner, diags, _) = parse(src);
    assert!(diags.has_errors());
    assert_eq!(prog.items.len(), 2);

    let Item::Mod(m) = &prog.items[0] else {
        panic!("expected inline Mod");
    };
    let sub = m.items.as_ref().expect("inline mod items");
    assert!(sub.iter().any(|i| matches!(i, Item::Error { .. })));
    assert!(sub.iter().any(|i| matches!(
        i,
        Item::Fn(f) if interner.resolve(f.name) == "recovered_inside"
    )));
    assert!(matches!(
        &prog.items[1],
        Item::Fn(f) if interner.resolve(f.name) == "after_mod"
    ));
}

#[test]
fn parse_source_with_base_produces_disjoint_expr_id_ranges() {
    let mut sm = SourceMap::new();
    let src_a = "fn a() -> u64 { let x = 1u64 + 2u64; x }";
    let src_b = "fn b() -> u64 { let y = 3u64 * 4u64; y }";
    let fa = sm.add_file("a.sgl", src_a);
    let fb = sm.add_file("b.sgl", src_b);

    let mut interner = Interner::new();
    let (prog_a, diags_a, next_a) = parse_source_with_base(fa, src_a, &mut interner, 0);
    assert_no_errors(&diags_a, &sm);
    assert!(next_a > 0);

    let (prog_b, diags_b, next_b) = parse_source_with_base(fb, src_b, &mut interner, next_a);
    assert_no_errors(&diags_b, &sm);
    assert!(next_b > next_a);

    fn collect_block_expr_ids(f: &parser::FnDecl) -> Vec<u32> {
        let mut ids = Vec::new();
        for s in &f.body.stmts {
            if let Stmt::Let { value, .. } = s {
                ids.push(value.id().as_u32());
                if let Expr::Binary { lhs, rhs, .. } = value {
                    ids.push(lhs.id().as_u32());
                    ids.push(rhs.id().as_u32());
                }
            }
        }
        if let Some(t) = &f.body.tail {
            ids.push(t.id().as_u32());
        }
        ids
    }

    let ids_a = collect_block_expr_ids(prog_a.collect_fn_decls()[0]);
    let ids_b = collect_block_expr_ids(prog_b.collect_fn_decls()[0]);
    assert!(ids_a.iter().all(|&id| id >= 1 && id <= next_a));
    assert!(ids_b.iter().all(|&id| id > next_a && id <= next_b));
}

#[test]
fn parses_struct_invariants_impl_blocks_receivers_and_self_paths() {
    let src = r#"
struct RingBuffer<T: Copy, const N: usize>
    invariant self.len@ <= N@
    invariant N@ > 0
{
    data: [T; N],
    len: usize,
}

impl<T: Copy, const N: usize> RingBuffer<T, N> {
    pub fn new(zero: T) -> Self {
        Self { data: [zero; N], len: 0usize }
    }

    pub fn make_default(zero: T) -> Self {
        Self::new(zero)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn len_lt<'a>(&'a self) -> usize {
        self.len
    }

    pub fn push(&mut self, val: T) {
        self.data[0usize] = val;
    }

    pub fn push_lt<'a>(&'a mut self, val: T) {
        self.data[0usize] = val;
    }

    pub fn consume(self) -> usize {
        self.len
    }

    pub fn consume_mut(mut self) -> usize {
        self.len = 0usize;
        self.len
    }

    pub fn explicit_self(self: Self) -> usize {
        self.len
    }

    pub fn explicit_ref_self(self: &mut Self) -> usize {
        self.len
    }
}

enum MyOpt<T> {
    None,
    Some(T),
}

impl<T> MyOpt<T> {
    pub fn none() -> Self {
        Self::None
    }

    pub fn some(x: T) -> Self {
        Self::Some(x)
    }

    pub fn is_some(&self) -> bool {
        match *self {
            Self::Some(_) => true,
            Self::None => false,
        }
    }
}
"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 4);

    // Struct invariants
    let Item::Struct(s) = &prog.items[0] else {
        panic!("expected Struct");
    };
    assert_eq!(s.invariants.len(), 2);
    assert!(matches!(s.invariants[0], ContractClause::Invariant { .. }));
    assert!(matches!(s.invariants[1], ContractClause::Invariant { .. }));

    // Impl block & receivers
    let Item::Impl(imp) = &prog.items[1] else {
        panic!("expected Impl");
    };
    assert_eq!(imp.generics.len(), 2);
    assert_eq!(imp.methods.len(), 10);
    assert!(imp.methods[0].receiver.is_none());
    assert!(matches!(
        imp.methods[0].return_type,
        Some(TypeExpr::SelfType { .. })
    ));
    assert!(matches!(
        imp.methods[2].receiver,
        Some(parser::SelfReceiver::Ref {
            lifetime: None,
            is_mut: false,
            ..
        })
    ));
    assert_eq!(imp.methods[2].params.len(), 1);
    assert_eq!(interner.resolve(imp.methods[2].params[0].name), "self");
    assert!(matches!(
        imp.methods[3].receiver,
        Some(parser::SelfReceiver::Ref {
            lifetime: Some(_),
            is_mut: false,
            ..
        })
    ));
    assert!(matches!(
        imp.methods[4].receiver,
        Some(parser::SelfReceiver::Ref {
            lifetime: None,
            is_mut: true,
            ..
        })
    ));
    assert!(matches!(
        imp.methods[5].receiver,
        Some(parser::SelfReceiver::Ref {
            lifetime: Some(_),
            is_mut: true,
            ..
        })
    ));
    assert!(matches!(
        imp.methods[6].receiver,
        Some(parser::SelfReceiver::Value { is_mut: false, .. })
    ));
    assert!(matches!(
        imp.methods[7].receiver,
        Some(parser::SelfReceiver::Value { is_mut: true, .. })
    ));
    assert!(imp.methods[7].params[0].is_mut);
    assert!(matches!(
        imp.methods[8].receiver,
        Some(parser::SelfReceiver::Value { is_mut: false, .. })
    ));
    assert!(matches!(
        imp.methods[9].receiver,
        Some(parser::SelfReceiver::Ref {
            lifetime: None,
            is_mut: true,
            ..
        })
    ));

    // DFS collect_fn_decls includes all methods from both impl blocks in order.
    let all_fns: Vec<&str> = prog
        .collect_fn_decls()
        .iter()
        .map(|f| interner.resolve(f.name))
        .collect();
    assert_eq!(
        all_fns,
        vec![
            "new",
            "make_default",
            "len",
            "len_lt",
            "push",
            "push_lt",
            "consume",
            "consume_mut",
            "explicit_self",
            "explicit_ref_self",
            "none",
            "some",
            "is_some",
        ]
    );
}

#[test]
fn impl_self_and_self_type_negative_parse_cases() {
    // `pub impl` rejected
    let (_, _, d1, _) = parse("pub impl Foo { fn a(&self) {} }");
    assert!(d1.has_errors());

    // `self` at index > 0 rejected
    let (_, _, d2, _) = parse("impl Foo { fn a(x: u64, self) {} }");
    assert!(d2.has_errors());

    // `&self` at index > 0 rejected
    let (_, _, d3, _) = parse("impl Foo { fn a(x: u64, &self) {} }");
    assert!(d3.has_errors());

    // `Self<T>` rejected in type position
    let (_, _, d4, _) = parse("impl Foo { fn a() -> Self<u64> { Self {} } }");
    assert!(d4.has_errors());

    // `Self::Assoc` rejected in type position
    let (_, _, d5, _) = parse("impl Foo { fn a() -> Self::Item { 0u64 } }");
    assert!(d5.has_errors());

    // `&&self` rejected cleanly without corrupting recovery
    let (_, _, d6, _) = parse("impl Foo { fn a(&&self) {} fn ok(&self) {} }");
    assert!(d6.has_errors());

    // Per-method recovery inside `impl` preserves enclosing `}` and following items
    let (prog, interner, d7, _) = parse(
        r#"
impl Foo {
    fn broken( ???
    pub fn good(&self) -> u64 { 1u64 }
}
fn after() -> u64 { 2u64 }
"#,
    );
    assert!(d7.has_errors());
    assert_eq!(prog.items.len(), 2);
    let Item::Impl(imp) = &prog.items[0] else {
        panic!("expected Impl");
    };
    assert!(
        imp.methods
            .iter()
            .any(|m| interner.resolve(m.name) == "good")
    );
    assert!(matches!(
        &prog.items[1],
        Item::Fn(f) if interner.resolve(f.name) == "after"
    ));
}

#[test]
fn parses_traits_trait_impls_bounds_and_law_proofs() {
    let src = r#"
/// Total order trait with verified mathematical laws.
pub trait Ord {
    spec fn le(a: Self, b: Self) -> prop;

    sealed fn cmp(&self, other: &Self) -> i32
        ensures result == -1i32 ==> (Self::le(*self, *other) && *self != *other)
        ensures result == 0i32 ==> *self == *other
        ensures result == 1i32 ==> (Self::le(*other, *self) && *self != *other);

    theorem law_reflexive(a: Self)
        ensures Self::le(a, a);

    theorem law_transitive(a: Self, b: Self, c: Self)
        requires Self::le(a, b)
        requires Self::le(b, c)
        ensures Self::le(a, c);
}

#[copy]
pub struct Wrapper<T: Ord + Copy> {
    pub inner: T,
}

impl Ord for u64 {
    spec fn le(a: Self, b: Self) -> prop {
        a@ <= b@
    }

    sealed fn cmp(&self, other: &Self) -> i32 {
        if *self < *other { -1i32 } else if *self > *other { 1i32 } else { 0i32 }
    }

    theorem law_reflexive(a: Self)
        ensures Self::le(a, a)
    {
    }
}

impl<T: Ord + Copy> Ord for Wrapper<T> {
    spec fn le(a: Self, b: Self) -> prop {
        T::le(a.inner, b.inner)
    }

    sealed fn cmp(&self, other: &Self) -> i32 {
        self.inner.cmp(&other.inner)
    }

    theorem law_transitive(a: Self, b: Self, c: Self)
        requires Self::le(a, b)
        requires Self::le(b, c)
        ensures Self::le(a, c)
    {
    }
}

fn bounded_qualified<T: core::ord::Ord + Copy>(x: T) -> T { x }

theorem top_thm()
    ensures true
{}
"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 6);

    let Item::Trait(tr) = &prog.items[0] else {
        panic!("expected Trait item");
    };
    assert_eq!(tr.vis, Visibility::Public);
    assert_eq!(interner.resolve(tr.name), "Ord");
    assert_eq!(tr.methods.len(), 2);
    assert_eq!(tr.methods[0].kind, FnKind::Spec);
    assert_eq!(interner.resolve(tr.methods[0].name), "le");
    assert_eq!(tr.methods[1].kind, FnKind::Sealed);
    assert_eq!(interner.resolve(tr.methods[1].name), "cmp");
    assert!(matches!(
        tr.methods[1].receiver,
        Some(parser::SelfReceiver::Ref { is_mut: false, .. })
    ));
    assert_eq!(tr.methods[1].contracts.len(), 3);
    assert_eq!(tr.laws.len(), 2);
    assert_eq!(interner.resolve(tr.laws[0].name), "law_reflexive");
    assert_eq!(interner.resolve(tr.laws[1].name), "law_transitive");

    // Check `T: Ord + Copy` on Wrapper
    let Item::Struct(st) = &prog.items[1] else {
        panic!("expected Struct item");
    };
    match &st.generics[0] {
        parser::GenericParam::Type {
            name,
            is_copy,
            bounds,
            ..
        } => {
            assert_eq!(interner.resolve(*name), "T");
            assert!(*is_copy);
            assert_eq!(bounds.len(), 1);
            assert_eq!(bounds[0].path.len(), 1);
            assert_eq!(interner.resolve(bounds[0].path[0]), "Ord");
        }
        other => panic!("expected Type param, got {other:?}"),
    }

    // Check `impl Ord for u64`
    let Item::Impl(imp1) = &prog.items[2] else {
        panic!("expected Impl item");
    };
    assert!(imp1.trait_ref.is_some());
    assert_eq!(imp1.methods.len(), 2);
    assert_eq!(imp1.proofs.len(), 1);

    // Check `impl<T: Ord + Copy> Ord for Wrapper<T>`
    let Item::Impl(imp2) = &prog.items[3] else {
        panic!("expected Impl item");
    };
    assert!(imp2.trait_ref.is_some());
    assert_eq!(imp2.generics.len(), 1);
    assert_eq!(imp2.methods.len(), 2);
    assert_eq!(imp2.proofs.len(), 1);

    // Check qualified path bound `T: core::ord::Ord + Copy`
    let Item::Fn(bf) = &prog.items[4] else {
        panic!("expected Fn item");
    };
    match &bf.generics[0] {
        parser::GenericParam::Type {
            is_copy, bounds, ..
        } => {
            assert!(*is_copy);
            assert_eq!(bounds.len(), 1);
            let segs: Vec<&str> = bounds[0]
                .path
                .iter()
                .map(|s| interner.resolve(*s))
                .collect();
            assert_eq!(segs, vec!["core", "ord", "Ord"]);
        }
        other => panic!("expected Type param, got {other:?}"),
    }

    // CRITICAL DFS INVARIANT: collect_theorem_decls visits impl proofs in pre-order DFS!
    let all_thms: Vec<&str> = prog
        .collect_theorem_decls()
        .iter()
        .map(|t| interner.resolve(t.name))
        .collect();
    assert_eq!(all_thms, vec!["law_reflexive", "law_transitive", "top_thm"]);
}

#[test]
fn trait_and_trait_impl_negative_parse_cases() {
    // `pub` on trait method rejected
    let (_, _, d1, _) = parse("trait T { pub fn f(&self); }");
    assert!(d1.has_errors());

    // `pub` on trait law rejected
    let (_, _, d2, _) = parse("trait T { pub theorem l(a: Self) ensures true; }");
    assert!(d2.has_errors());

    // Default method body `{ ... }` inside trait rejected cleanly without losing following items
    let (p3, interner3, d3, _) = parse("trait T { fn f(&self) { } } fn ok() {}");
    assert!(d3.has_errors());
    assert!(
        p3.items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if interner3.resolve(f.name) == "ok"))
    );

    // Law proof body `{ ... }` inside trait rejected cleanly
    let (p4, interner4, d4, _) = parse("trait T { theorem l() ensures true {} } fn ok() {}");
    assert!(d4.has_errors());
    assert!(
        p4.items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if interner4.resolve(f.name) == "ok"))
    );

    // `theorem` inside inherent `impl` rejected
    let (_, _, d5, _) = parse("impl Foo { theorem l() ensures true {} }");
    assert!(d5.has_errors());

    // Trailing `+` in trait bound rejected
    let (_, _, d6, _) = parse("fn bad<T: Ord +>(x: T) -> T { x }");
    assert!(d6.has_errors());

    // `pub impl Ord for u64` rejected
    let (_, _, d7, _) = parse("pub impl Ord for u64 {}");
    assert!(d7.has_errors());
}

#[test]
fn parses_extern_c_blocks_with_contracts_and_dfs_collection() {
    let src = r#"
/// C standard library bindings.
extern "C" {
    /// Write bytes to a file descriptor.
    pub fn write(fd: i32, buf: *const u8, count: usize) -> isize
        requires fd@ >= 0
        ensures result@ <= count@;

    unsafe fn strlen<'a>(s: &'a u8) -> usize;
}

mod nested {
    extern {
        pub unsafe fn abort();
    }
}

fn caller() {}
"#;
    let (prog, interner, diags, sm) = parse(src);
    assert_no_errors(&diags, &sm);
    assert_eq!(prog.items.len(), 3);

    let Item::ExternBlock(eb) = &prog.items[0] else {
        panic!("expected ExternBlock item");
    };
    assert_eq!(eb.abi, "C");
    assert_eq!(eb.docs.len(), 1);
    assert_eq!(eb.fns.len(), 2);
    assert_eq!(eb.fns[0].vis, Visibility::Public);
    assert_eq!(interner.resolve(eb.fns[0].name), "write");
    assert_eq!(eb.fns[0].params.len(), 3);
    assert_eq!(eb.fns[0].contracts.len(), 2);
    assert!(matches!(
        eb.fns[0].contracts[0],
        ContractClause::Requires { .. }
    ));
    assert!(matches!(
        eb.fns[0].contracts[1],
        ContractClause::Ensures { .. }
    ));

    assert_eq!(eb.fns[1].vis, Visibility::Private);
    assert_eq!(interner.resolve(eb.fns[1].name), "strlen");
    assert_eq!(eb.fns[1].generics.len(), 1);

    // Pre-order DFS helper collects extern fns across modules, and `collect_fn_decls` stays separate!
    let extern_names: Vec<(&str, &str)> = prog
        .collect_extern_fn_decls()
        .iter()
        .map(|(b, f)| (b.abi.as_str(), interner.resolve(f.name)))
        .collect();
    assert_eq!(
        extern_names,
        vec![("C", "write"), ("C", "strlen"), ("C", "abort")]
    );
    let fn_names: Vec<&str> = prog
        .collect_fn_decls()
        .iter()
        .map(|f| interner.resolve(f.name))
        .collect();
    assert_eq!(fn_names, vec!["caller"]);
}

#[test]
fn extern_block_negative_parse_cases_and_recovery() {
    // `pub extern` rejected cleanly and recovers to following item.
    let (p1, i1, d1, _) = parse(r#"pub extern "C" { fn f(); } fn ok() {}"#);
    assert!(d1.has_errors());
    assert!(
        p1.items
            .iter()
            .any(|it| matches!(it, Item::Fn(f) if i1.resolve(f.name) == "ok"))
    );

    // Function body `{ ... }` inside `extern` rejected cleanly and recovers to next decl.
    let (p2, i2, d2, _) = parse(
        r#"
extern "C" {
    fn has_body(x: u32) -> u32 { x }
    pub fn good(x: u32) -> u32;
}
fn after() {}
"#,
    );
    assert!(d2.has_errors());
    let ext_names: Vec<&str> = p2
        .collect_extern_fn_decls()
        .iter()
        .map(|(_, f)| i2.resolve(f.name))
        .collect();
    assert_eq!(ext_names, vec!["good"]);
    assert!(
        p2.items
            .iter()
            .any(|it| matches!(it, Item::Fn(f) if i2.resolve(f.name) == "after"))
    );

    // `sealed fn` inside `extern` rejected cleanly.
    let (p3, i3, d3, _) = parse(
        r#"
extern "C" {
    sealed fn bad(x: u32) -> u32;
    fn ok(x: u32) -> u32;
}
"#,
    );
    assert!(d3.has_errors());
    assert_eq!(
        p3.collect_extern_fn_decls()
            .iter()
            .map(|(_, f)| i3.resolve(f.name))
            .collect::<Vec<_>>(),
        vec!["ok"]
    );

    // `spec fn` inside `extern` rejected cleanly.
    let (_, _, d4, _) = parse(r#"extern "C" { spec fn bad(x: int) -> int; }"#);
    assert!(d4.has_errors());

    // `self` / `&self` receivers inside `extern` rejected cleanly.
    let (_, _, d5, _) = parse(r#"extern "C" { fn bad(&self) -> u32; }"#);
    assert!(d5.has_errors());
    let (_, _, d6, _) = parse(r#"extern "C" { fn bad(self) -> u32; }"#);
    assert!(d6.has_errors());
}
