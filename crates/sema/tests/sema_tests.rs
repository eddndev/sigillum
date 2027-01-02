use diagnostics::{ColorMode, DiagnosticBag, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use parser::parse_source;
use sema::{DefId, PtrWidth, SemaResult, analyze_program};

fn check(src: &str) -> (SemaResult, Interner, DiagnosticBag, SourceMap) {
    let mut sm = SourceMap::new();
    let file = sm.add_file("test.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    (sema, interner, diags, sm)
}

fn assert_ok(src: &str) -> (SemaResult, Interner) {
    let (sema, interner, diags, sm) = check(src);
    if diags.has_errors() {
        let renderer = DiagnosticRenderer::new(&sm, ColorMode::Never);
        panic!(
            "unexpected diagnostics:\n{}",
            renderer.render_all(diags.as_slice())
        );
    }
    (sema, interner)
}

fn assert_error_code(src: &str, expected_code: &str) {
    let (_, _, diags, sm) = check(src);
    if !diags
        .iter()
        .any(|d| d.code.as_deref() == Some(expected_code))
    {
        let renderer = DiagnosticRenderer::new(&sm, ColorMode::Never);
        panic!(
            "expected error `{expected_code}`, got:\n{}",
            renderer.render_all(diags.as_slice())
        );
    }
}

// ============================================================================
// Positive end-to-end tests (Lexer -> Parser -> Sema)
// ============================================================================

#[test]
fn accepts_full_zero_prefix_example() {
    let src = r#"
pub sealed fn zero_prefix<'a>(buf: &'a mut [u8], n: usize)
    requires n@ <= buf@.len()
    ensures forall(k: int) 0 <= k && k < n@ ==> buf@[k] == 0
{
    let mut i: usize = 0usize;
    while i < n
        invariant i@ <= n@
        invariant forall(k: int) 0 <= k && k < i@ ==> buf@[k] == 0
        decreases n@ - i@
    {
        proof { assert i@ < buf@.len(); }
        buf[i] = 0x00_u8;
        i += 1usize;
    }
}
"#;
    assert_ok(src);
}

#[test]
fn accepts_full_binary_search_example() {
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

theorem lemma_sorted_suffix_gt(s: seq<int>, mid: int, key: int)
    requires is_sorted(s)
    requires 0 <= mid && mid < s.len()
    requires key < s[mid]
    ensures forall(k: int) mid <= k && k < s.len() ==> key < s[k]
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
            proof { lemma_sorted_suffix_gt(xs@, mid@, key@); }
            hi = mid;
        } else {
            return (mid, true);
        }
    }

    return (lo, false);
}
"#;
    assert_ok(src);
}

#[test]
fn accepts_saturating_accum_and_scoped_end_borrow() {
    let src = r#"
sealed fn saturating_accum(acc: &mut u64, delta: u64, cap: u64)
    requires (*acc)@ <= cap@
    ensures (*acc)@ <= cap@
    ensures old(*acc)@ + delta@ <= cap@ ==> (*acc)@ == old(*acc)@ + delta@
    ensures old(*acc)@ + delta@ > cap@ ==> (*acc)@ == cap@
{
    if delta <= cap - *acc {
        *acc = *acc + delta;
    } else {
        *acc = cap;
    }
}

sealed fn driver() -> u64 {
    let mut x: u64 = 10u64;
    // Sequential temporary &mut borrows release cleanly after each call.
    saturating_accum(&mut x, 5u64, 100u64);
    saturating_accum(&mut x, 20u64, 100u64);
    // Scoped lexical &mut borrow ends on `}` (`EndBorrow`), restoring `x`.
    {
        let m: &mut u64 = &mut x;
        *m = (*m).wrapping_add(1u64);
    }
    proof { assert x@ >= 0; }
    x
}
"#;
    assert_ok(src);
}

#[test]
fn repr_c_layout_matches_lean_specification() {
    let src = r#"
#[copy]
struct Padded {
    a: u8,
    b: u64,
    c: u16,
}

fn use_padded(p: Padded) -> u64 {
    let p1 = p;
    let p2 = p; // legal because `Padded` is `#[copy]`
    p1.b + p2.b
}
"#;
    let (sema, interner) = assert_ok(src);
    let sym = interner.lookup("Padded").unwrap();
    let DefId::Struct(sid) = sema.symbols.top_level[&sym].0 else {
        panic!("expected StructId");
    };
    let layout = sema.symbols.struct_layout(sid, PtrWidth::W64).unwrap();
    assert_eq!(layout.field_offsets, vec![0, 8, 16]);
    assert_eq!(layout.align, 8);
    assert_eq!(layout.size, 24);
}

#[test]
fn accepts_unsafe_raw_ptr_and_total_intrinsics() {
    let src = r#"
unsafe fn read_and_wrap(p: *const u32, delta: u32) -> (u32, bool) {
    let v = *p;
    let w = v.wrapping_add(delta);
    w.overflowing_sub(1u32)
}
"#;
    assert_ok(src);
}

// ============================================================================
// Modal Non-Interference Laws (mirroring `lean/Sigillum/Typing.lean`)
// ============================================================================

#[test]
fn ni_var_blocks_ghost_and_view_in_exec() {
    assert_error_code(
        r#"
fn f(x: u64) -> u64 {
    ghost let g: int = x@;
    g
}
"#,
        "E0301",
    );
    assert_error_code(
        r#"
fn f(x: u64) -> u64 {
    let _ = x@;
    x
}
"#,
        "E0301",
    );
}

#[test]
fn ni_ctrl_blocks_non_bool_condition_in_exec() {
    assert_error_code(
        r#"
fn f(x: u64) {
    if x {
    }
}
"#,
        "E0302",
    );
}

#[test]
fn ni_frame_blocks_mutation_in_proof() {
    assert_error_code(
        r#"
fn f() {
    let mut x: u64 = 1u64;
    proof {
        x = 2u64;
    }
}
"#,
        "E0303",
    );
}

#[test]
fn ni_view_canonical_blocks_view_during_mut_loan() {
    assert_error_code(
        r#"
fn f() {
    let mut x: u64 = 1u64;
    let m: &mut u64 = &mut x;
    proof {
        assert x@ == 1;
    }
    *m = 2u64;
}
"#,
        "E0304",
    );
}

#[test]
fn ni_call_enforces_world_and_seal_segregation() {
    // Exec cannot call `spec fn`.
    assert_error_code(
        r#"
spec fn double(n: int) -> int { n + n }
fn f() { let _ = double(1); }
"#,
        "E0305",
    );
    // `sealed fn` cannot call unsealed `fn`.
    assert_error_code(
        r#"
fn unsealed() -> u64 { 1u64 }
sealed fn sealed_caller() -> u64 { unsealed() }
"#,
        "E0305",
    );
    // `spec fn` cannot call runtime `fn`.
    assert_error_code(
        r#"
fn runtime_fn() -> u64 { 1u64 }
spec fn bad_spec() -> int { runtime_fn()@ }
"#,
        "E0305",
    );
    // `theorem` cannot be called directly from `Exec` (must be inside `proof {}`).
    assert_error_code(
        r#"
theorem trivial() ensures true {}
fn bad_exec() { trivial(); }
"#,
        "E0305",
    );
}

// ============================================================================
// Affine Ownership, Borrowing & Safety Rules
// ============================================================================

#[test]
fn affine_use_after_move_rejected_e0401() {
    assert_error_code(
        r#"
struct Handle { id: u64 }
fn consume(h: Handle) -> u64 { h.id }
fn bad(h: Handle) -> u64 {
    let a = consume(h);
    let b = consume(h);
    a + b
}
"#,
        "E0401",
    );
}

#[test]
fn immutable_mutation_rejected_e0402() {
    assert_error_code(
        r#"
fn bad() {
    let x: u64 = 1u64;
    x = 2u64;
}
"#,
        "E0402",
    );
}

#[test]
fn aliasing_xor_mutability_rejected_in_block_and_call() {
    // `&x` active when taking `&mut x`
    assert_error_code(
        r#"
fn bad() {
    let mut x: u64 = 1u64;
    let r = &x;
    let m = &mut x;
    *m = *r;
}
"#,
        "E0403",
    );
    // Double `&mut x` in call arguments
    assert_error_code(
        r#"
fn two(a: &mut u64, b: &mut u64) { *a = *b; }
fn bad() {
    let mut x: u64 = 1u64;
    two(&mut x, &mut x);
}
"#,
        "E0404",
    );
}

#[test]
fn outer_move_inside_loop_rejected_e0405() {
    assert_error_code(
        r#"
struct Token { id: u64 }
fn drop_tok(t: Token) -> u64 { t.id }
fn bad(t: Token, n: usize) {
    let mut i: usize = 0usize;
    while i < n {
        let _ = drop_tok(t);
        i += 1usize;
    }
}
"#,
        "E0405",
    );
}

#[test]
fn raw_ptr_deref_outside_unsafe_rejected_e0406() {
    assert_error_code(
        r#"
fn bad(p: *const u64) -> u64 { *p }
"#,
        "E0406",
    );
}

// ============================================================================
// Structural, Contract & Type Safety Rules
// ============================================================================

#[test]
fn copy_struct_with_non_copy_field_rejected_e0203() {
    assert_error_code(
        r#"
struct Owned { id: u64 }
#[copy]
struct BadCopy { inner: Owned }
"#,
        "E0203",
    );
}

#[test]
fn mut_ref_in_struct_or_return_rejected_in_v0_e0205() {
    assert_error_code(
        r#"
struct Bad<'a> { r: &'a mut u64 }
"#,
        "E0205",
    );
    assert_error_code(
        r#"
fn bad<'a>(r: &'a mut u64) -> &'a mut u64 { r }
"#,
        "E0205",
    );
}

#[test]
fn old_and_result_misuse_and_missing_decreases_rejected() {
    assert_error_code(
        r#"
fn bad(x: &mut u64)
    requires old(*x)@ == 0
{}
"#,
        "E0306",
    );
    assert_error_code(
        r#"
fn bad() -> u64
    requires result@ == 0
{ 0u64 }
"#,
        "E0307",
    );
    assert_error_code(
        r#"
sealed fn bad_loop(n: usize) {
    let mut i: usize = 0usize;
    while i < n {
        i += 1usize;
    }
}
"#,
        "E0308",
    );
}

#[test]
fn implicit_numeric_coercion_rejected_e0310() {
    assert_error_code(
        r#"
fn bad(a: u64, b: u32) -> u64 { a + b }
"#,
        "E0310",
    );
}

#[test]
fn locals_inside_both_if_else_branches_preserve_perms_invariant() {
    assert_ok(
        r#"
fn branch_locals(flag: bool, x: u64) -> u64 {
    if flag {
        let a: u64 = x.wrapping_add(1u64);
        let b: u64 = a.wrapping_add(2u64);
        b
    } else {
        let c: u64 = x.wrapping_add(3u64);
        let d: u64 = c.wrapping_add(4u64);
        d
    }
}
"#,
    );
}

#[test]
fn array_repeat_length_and_array_to_slice_unsizing() {
    let (sema, _) = assert_ok(
        r#"
fn read_slice(xs: &[u8]) -> usize {
    xs.len()
}

fn zero_first(buf: &mut [u8]) {
    buf[0usize] = 0u8;
}

fn driver() -> usize {
    let mut arr: [u8; 8] = [0u8; 8];
    let inferred: [u8; 8] = [1; 8];
    zero_first(&mut arr);
    let a: usize = read_slice(&arr);
    let b: usize = read_slice(&mut arr);
    let c: usize = read_slice(&inferred);
    let d: usize = read_slice(&[1, 2, 3]);
    a + b + c + d
}
"#,
    );
    // Verify the `[0u8; 8]` array repeat inferred length 8 (not 0).
    assert!(
        sema.expr_types.values().any(|ty| matches!(
            ty,
            sema::Ty::Array(elem, 8)
                if **elem == sema::Ty::Int(sema::Signedness::Unsigned, sema::IntWidth::B8)
        )),
        "expected `[u8; 8]` in expr_types"
    );

    // Immutable `&[u8; 8]` cannot coerce to `&mut [u8]`.
    assert_error_code(
        r#"
fn zero_first(buf: &mut [u8]) { buf[0usize] = 0u8; }
fn bad() {
    let arr: [u8; 8] = [0u8; 8];
    zero_first(&arr);
}
"#,
        "E0310",
    );

    // Mismatched array repeat length `[0u8; 4]` assigned to `[u8; 8]` must fail.
    assert_error_code(
        r#"
fn bad() {
    let _arr: [u8; 8] = [0u8; 4];
}
"#,
        "E0310",
    );
}

#[test]
fn auto_deref_field_and_tuple_mutation_checks_mutability() {
    assert_ok(
        r#"
#[copy]
struct Point {
    x: u64,
    y: u64,
}

fn mutate_point(s: &mut Point) {
    s.x = 1u64;
    s.y += 2u64;
}

fn mutate_tuple(t: &mut (u64, bool)) -> u64 {
    t.0 = 42u64;
    t.1 = true;
    t.0
}
"#,
    );

    // Mutating through `&Struct` must fail with E0402.
    assert_error_code(
        r#"
#[copy]
struct Point {
    x: u64,
    y: u64,
}

fn bad(s: &Point) {
    s.x = 1u64;
}
"#,
        "E0402",
    );

    // Mutating through `&(u64, bool)` must fail with E0402.
    assert_error_code(
        r#"
fn bad(t: &(u64, bool)) {
    t.0 = 1u64;
}
"#,
        "E0402",
    );
}

#[test]
fn subslice_and_field_mut_borrows_enforce_mutability_and_loans() {
    assert_ok(
        r#"
fn touch(s: &mut [u8]) { s[0usize] = 1u8; }
fn ok_mut_subslice() {
    let mut buf: [u8; 8] = [0u8; 8];
    touch(&mut buf[0usize..2usize]);
    touch(&mut buf[2usize..4usize]);
}
"#,
    );

    // `&mut buf[0..2]` on immutable `buf` must be rejected with E0402.
    assert_error_code(
        r#"
fn touch(s: &mut [u8]) { s[0usize] = 1u8; }
fn bad_immut_subslice() {
    let buf: [u8; 8] = [0u8; 8];
    touch(&mut buf[0usize..2usize]);
}
"#,
        "E0402",
    );

    // `&mut buf[0..2]` on immutable slice ref `&[u8]` must be rejected with E0402.
    assert_error_code(
        r#"
fn touch(s: &mut [u8]) { s[0usize] = 1u8; }
fn bad_immut_ref_subslice(buf: &[u8]) {
    touch(&mut buf[0usize..2usize]);
}
"#,
        "E0402",
    );

    // Double `&mut buf[..]` aliasing in one call must be rejected with E0404.
    assert_error_code(
        r#"
fn two(a: &mut [u8], b: &mut [u8]) { a[0usize] = b[0usize]; }
fn bad_alias() {
    let mut buf: [u8; 8] = [0u8; 8];
    two(&mut buf[0usize..2usize], &mut buf[2usize..4usize]);
}
"#,
        "E0404",
    );
}
