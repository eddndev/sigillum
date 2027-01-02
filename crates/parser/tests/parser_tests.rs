use diagnostics::{ColorMode, DiagnosticBag, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use parser::{
    BinOp, ContractClause, Expr, ExprId, FnKind, Item, Pattern, PrimType, Program, QuantifierKind,
    Stmt, TypeExpr, UnaryOp, Visibility, parse_source,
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

    // Negative: unsupported bound `: Clone` must fail cleanly.
    let (_, _, bad_bound_diags, _) = parse("fn bad<T: Clone>(x: T) -> T { x }");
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
