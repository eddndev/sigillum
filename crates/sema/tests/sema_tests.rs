use diagnostics::{ColorMode, DiagnosticBag, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use parser::parse_source;
use sema::{DefId, PtrWidth, ResolvedTraitImpl, SemaResult, Ty, analyze_program};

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
    let layout = sema
        .symbols
        .struct_layout(sid, &[], &[], PtrWidth::W64)
        .unwrap();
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
            sema::Ty::Array(elem, sema::ConstVal::Value(8))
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

// ============================================================================
// Phase 3A: Algebraic Data Types (`enum`) & Exhaustive `match`
// ============================================================================

#[test]
fn enum_layout_matches_lean_repr_c_spec() {
    let src = r#"
#[copy]
pub enum Color {
    Red,
    Green,
    Blue,
}

#[copy]
pub enum SearchResult {
    Found(usize),
    NotFound(usize),
}

#[copy]
pub enum Padded {
    Empty,
    Small(u8, u16),
    Big(u8, u64, u16),
}

#[copy]
pub enum Align2 {
    A(u16),
    B(u8, u8),
}
"#;
    let (sema, interner) = assert_ok(src);

    let get_enum = |name: &str| {
        let sym = interner.lookup(name).unwrap();
        let DefId::Enum(eid) = sema.symbols.top_level[&sym].0 else {
            panic!("expected EnumId for {name}");
        };
        eid
    };

    // Unit-only enum: tag only (size 4, align 4, payload_size 0, payload_offset 4)
    let color_l = sema
        .symbols
        .enum_layout(get_enum("Color"), &[], &[], PtrWidth::W64)
        .unwrap();
    assert_eq!(color_l.size, 4);
    assert_eq!(color_l.align, 4);
    assert_eq!(color_l.payload_offset, 4);
    assert_eq!(color_l.payload_size, 0);

    // SearchResult on W64: tag(4) + pad(4) + usize(8) = 16, align 8
    let sr_w64 = sema
        .symbols
        .enum_layout(get_enum("SearchResult"), &[], &[], PtrWidth::W64)
        .unwrap();
    assert_eq!(sr_w64.size, 16);
    assert_eq!(sr_w64.align, 8);
    assert_eq!(sr_w64.payload_offset, 8);
    assert_eq!(sr_w64.payload_size, 8);

    // SearchResult on W32: tag(4) + usize(4) = 8, align 4
    let sr_w32 = sema
        .symbols
        .enum_layout(get_enum("SearchResult"), &[], &[], PtrWidth::W32)
        .unwrap();
    assert_eq!(sr_w32.size, 8);
    assert_eq!(sr_w32.align, 4);
    assert_eq!(sr_w32.payload_offset, 4);
    assert_eq!(sr_w32.payload_size, 4);

    // Padded: Big(u8, u64, u16) has size 24, align 8 => offset 8, total 32
    let pad_l = sema
        .symbols
        .enum_layout(get_enum("Padded"), &[], &[], PtrWidth::W64)
        .unwrap();
    assert_eq!(pad_l.size, 32);
    assert_eq!(pad_l.align, 8);
    assert_eq!(pad_l.payload_offset, 8);
    assert_eq!(pad_l.payload_size, 24);
    assert_eq!(pad_l.variant_layouts[2].field_offsets, vec![0, 8, 16]);

    // Align2: payload_align = 2, align = max(4, 2) = 4, payload_offset = align_up(4, 2) = 4, size = 8
    let a2_l = sema
        .symbols
        .enum_layout(get_enum("Align2"), &[], &[], PtrWidth::W64)
        .unwrap();
    assert_eq!(a2_l.size, 8);
    assert_eq!(a2_l.align, 4);
    assert_eq!(a2_l.payload_offset, 4);
    assert_eq!(a2_l.payload_size, 2);
}

#[test]
fn enum_pass1_validation_codes_e0201_e0202_e0203_e0204_e0205() {
    // E0201: duplicate variant name
    assert_error_code("enum Dup { A, A }", "E0201");
    // E0201: duplicate top-level name
    assert_error_code("enum Foo { A } struct Foo { x: u64 }", "E0201");
    // E0201: duplicate binding in same pattern
    assert_error_code(
        r#"
enum Pair { Both(u64, u64) }
fn bad(p: Pair) -> u64 {
    match p { Pair::Both(x, x) => x }
}
"#,
        "E0201",
    );

    // E0202: direct recursive enum
    assert_error_code("enum Inf { Cons(u64, Inf), Nil }", "E0202");
    // E0202: mutual struct <-> enum recursion
    assert_error_code(
        "struct Node { next: OptNode } enum OptNode { Some(Node), None }",
        "E0202",
    );

    // E0203: #[copy] enum containing non-Copy struct
    assert_error_code(
        "struct MoveBox { v: u64 } #[copy] enum BadCopy { Wrap(MoveBox), Empty }",
        "E0203",
    );
    // E0203: #[copy] struct containing non-Copy enum
    assert_error_code(
        "enum MoveEnum { A(u64) } #[copy] struct BadStruct { e: MoveEnum }",
        "E0203",
    );

    // E0204: 0-variant enum
    assert_error_code("enum Empty {}", "E0204");
    // E0204: spec-only sort in enum variant
    assert_error_code("enum BadSpec { Math(int) }", "E0204");

    // E0205: &mut in enum variant
    assert_error_code("enum BadMut<'a> { Ref(&'a mut u64) }", "E0205");
}

#[test]
fn enum_variant_arity_equality_and_int_pattern_range_checks() {
    // E0312: tuple variant used without args
    assert_error_code("enum E { A(u64), B } fn f() -> E { E::A }", "E0312");
    // E0312: unit variant called with args
    assert_error_code("enum E { A(u64), B } fn f() -> E { E::B(1u64) }", "E0312");

    // Unit-only enum supports == / != in Exec
    assert_ok(
        r#"
#[copy]
enum Color { Red, Green, Blue }
fn is_red(c: Color) -> bool { c == Color::Red && c != Color::Blue }
"#,
    );

    // Payload-carrying enum rejects == in Exec
    assert_error_code(
        r#"
#[copy]
enum Res { Ok(u64), Err(u64) }
fn eq_bad(a: Res, b: Res) -> bool { a == b }
"#,
        "E0310",
    );

    // Negative pattern on unsigned int rejected
    assert_error_code(
        r#"
fn bad_neg(x: u32) -> u32 {
    match x { -1 => 0u32, _ => 1u32 }
}
"#,
        "E0310",
    );

    // Out-of-range integer pattern rejected
    assert_error_code(
        r#"
fn bad_range(x: i8) -> i8 {
    match x { 128 => 0i8, _ => 1i8 }
}
"#,
        "E0310",
    );
    // Boundary i8::MIN (-128) is valid!
    assert_ok(
        r#"
fn ok_min(x: i8) -> i8 {
    match x { -128 => 0i8, 127 => 1i8, _ => 2i8 }
}
"#,
    );
}

#[test]
fn match_exhaustiveness_e0320_and_unreachable_arms_e0321() {
    // Missing enum variant names the missing witness
    let (_, _, diags, _) = check(
        r#"
#[copy]
enum SearchResult { Found(usize), NotFound(usize) }
fn bad(r: SearchResult) -> usize {
    match r {
        SearchResult::Found(i) => i,
    }
}
"#,
    );
    let e0320 = diags
        .iter()
        .find(|d| d.code.as_deref() == Some("E0320"))
        .expect("expected E0320");
    assert!(
        e0320.message.contains("SearchResult::NotFound(_)"),
        "expected missing witness in message, got: {}",
        e0320.message
    );

    // Nested tuple + enum missing witness
    let (_, _, diags2, _) = check(
        r#"
#[copy]
enum Color { Red, Blue }
fn bad_nested(x: (Color, bool)) -> u64 {
    match x {
        (Color::Red, true) => 1u64,
        (Color::Red, false) => 2u64,
        (Color::Blue, true) => 3u64,
    }
}
"#,
    );
    let e0320_2 = diags2
        .iter()
        .find(|d| d.code.as_deref() == Some("E0320"))
        .expect("expected E0320 for nested tuple+enum");
    assert!(
        e0320_2.message.contains("(Color::Blue, false)"),
        "expected `(Color::Blue, false)` witness, got: {}",
        e0320_2.message
    );

    // Unreachable wildcard after exhaustive enum
    assert_error_code(
        r#"
#[copy]
enum Color { Red, Blue }
fn dead(c: Color) -> u64 {
    match c {
        Color::Red => 1u64,
        Color::Blue => 2u64,
        _ => 3u64,
    }
}
"#,
        "E0321",
    );

    // Unreachable duplicate variant arm
    assert_error_code(
        r#"
#[copy]
enum SearchResult { Found(usize), NotFound(usize) }
fn dup(r: SearchResult) -> usize {
    match r {
        SearchResult::Found(i) => i,
        SearchResult::Found(j) => j,
        SearchResult::NotFound(k) => k,
    }
}
"#,
        "E0321",
    );
}

#[test]
fn match_affine_moves_across_arms_and_loans_in_variants() {
    // Moving non-Copy outer variable in ONE arm marks it moved after `match` (E0401)
    assert_error_code(
        r#"
struct Token { id: u64 }
#[copy]
enum Flag { A, B }
fn consume(t: Token) -> u64 { t.id }
fn bad(f: Flag, t: Token) -> u64 {
    let x: u64 = match f {
        Flag::A => consume(t),
        Flag::B => 0u64,
    };
    x + t.id
}
"#,
        "E0401",
    );

    // Moving outer non-Copy enum as match scrutinee inside a loop (E0405)
    assert_error_code(
        r#"
enum Linear { Val(u64), Empty }
fn bad_loop(mut n: u64, x: Linear) -> u64 {
    let mut acc: u64 = 0u64;
    while n > 0u64 {
        acc += match x {
            Linear::Val(v) => v,
            Linear::Empty => 0u64,
        };
        n -= 1u64;
    }
    acc
}
"#,
        "E0405",
    );

    // Loan held inside tuple variant constructor `RefOpt::Some(&x)` blocks `&mut x` (E0403)
    assert_error_code(
        r#"
enum RefOpt<'a> { Some(&'a u64), None }
fn bad_loan() -> u64 {
    let mut x: u64 = 1u64;
    let opt = RefOpt::Some(&x);
    let m = &mut x;
    *m = 2u64;
    match opt {
        RefOpt::Some(r) => *r,
        RefOpt::None => 0u64,
    }
}
"#,
        "E0403",
    );
}

#[test]
fn match_works_in_spec_fn_ensures_and_proof_preserving_ni_frame() {
    assert_ok(
        r#"
#[copy]
pub enum SearchResult {
    Found(usize),
    NotFound(usize),
}

spec fn result_index(r: SearchResult) -> int {
    match r {
        SearchResult::Found(i) => i@,
        SearchResult::NotFound(i) => i@,
    }
}

pub sealed fn classify(x: usize) -> SearchResult
    ensures match result {
        SearchResult::Found(i) => i@ == x@ && result@ == SearchResult::Found(x),
        SearchResult::NotFound(i) => i@ == 0,
    }
{
    let r = if x > 0usize {
        SearchResult::Found(x)
    } else {
        SearchResult::NotFound(0usize)
    };
    proof {
        let idx: int = match r@ {
            SearchResult::Found(i) => i,
            SearchResult::NotFound(i) => i,
        };
        assert idx == result_index(r);
    }
    r
}
"#,
    );

    // Mutation inside `match` in a `proof` block violates NI-Frame (E0303)
    assert_error_code(
        r#"
#[copy]
enum Flag { On, Off }
fn bad_proof(f: Flag) {
    let mut x: u64 = 0u64;
    proof {
        match f {
            Flag::On => { x = 1u64; }
            Flag::Off => {}
        }
    }
}
"#,
        "E0303",
    );
}

#[test]
fn struct_view_seq_tuple_erased_compatibility_and_type_alias_struct_lit() {
    // S1: Struct <-> StructView in spec fn calls, seq<Struct> compatibility, ensures equality,
    // tuple erased unification, and type-alias struct literals (`type Pt = Point; Pt { ... }`).
    assert_ok(
        r#"
#[copy]
pub struct Point {
    x: u64,
    y: u64,
}

type Pt = Point;

spec fn sum_point(p: Point) -> int {
    p.x@ + p.y@
}

spec fn seq_len_ok(s: seq<Point>) -> prop {
    s.len() >= 0
}

pub sealed fn make_point(x: u64, y: u64) -> Point
    ensures result@ == (Point { x: x, y: y })
    ensures sum_point(result@) == x@ + y@
    ensures sum_point(result) == sum_point(result@)
{
    let p: Point = Pt { x: x, y: y };
    proof {
        let pv = p@;
        assert pv == p;
        assert p == pv;
        assert (p@, p) == (p, p@);
    }
    p
}

pub sealed fn check_slice_seq(pts: &[Point]) -> usize
    requires seq_len_ok(pts@)
    ensures result@ == pts@.len()
{
    proof {
        let s: seq<Point> = pts@;
        assert s == pts@;
        assert seq_len_ok(s);
    }
    pts.len()
}
"#,
    );
}

#[test]
fn exec_equality_rejected_on_aggregates_but_allowed_in_spec_and_proof() {
    // S2: `s1 == s2` on structs rejected with E0310 in Exec
    assert_error_code(
        r#"
#[copy]
struct Point { x: u64, y: u64 }
fn eq_points(a: Point, b: Point) -> bool {
    a == b
}
"#,
        "E0310",
    );

    // `!=` on tuples rejected with E0310 in Exec
    assert_error_code(
        r#"
fn ne_tuples(a: (u64, bool), b: (u64, bool)) -> bool {
    a != b
}
"#,
        "E0310",
    );

    // `==` on arrays rejected with E0310 in Exec
    assert_error_code(
        r#"
fn eq_arrays(a: [u64; 2], b: [u64; 2]) -> bool {
    a == b
}
"#,
        "E0310",
    );

    // `==` and `!=` on structs, tuples, enums, and seqs accepted in Spec and Proof
    assert_ok(
        r#"
#[copy]
struct Point { x: u64, y: u64 }
#[copy]
enum Opt { Some(u64), None }

spec fn same_point(a: Point, b: Point) -> prop {
    a == b && a@ == b@ && a@ == b
}

spec fn same_tuple(a: (Point, Opt), b: (Point, Opt)) -> prop {
    a == b && a@ == b@
}

fn proof_eq(a: Point, b: Point, xs: &[Point], ys: &[Point]) -> u64
    requires a == b
    requires xs@ == ys@
    ensures a@ == b@
{
    proof {
        assert same_point(a, b);
        assert (a, Opt::Some(1u64)) == (b, Opt::Some(1u64));
        assert xs@ == ys@;
    }
    a.x
}
"#,
    );
}

#[test]
fn aggregate_borrow_checker_loan_forwarding() {
    // S3: Struct literal holding `&x` blocks `&mut x` (E0403)
    assert_error_code(
        r#"
struct Holder<'a> { r: &'a u64 }
fn bad_struct_loan() -> u64 {
    let mut x: u64 = 1u64;
    let h = Holder { r: &x };
    let m = &mut x;
    *m = 2u64;
    *h.r
}
"#,
        "E0403",
    );

    // Tuple holding `&x` blocks `&mut x` (E0403)
    assert_error_code(
        r#"
fn bad_tuple_loan() -> u64 {
    let mut x: u64 = 1u64;
    let t = (&x, 10u64);
    let m = &mut x;
    *m = 2u64;
    *t.0
}
"#,
        "E0403",
    );

    // Array literal holding `&x` blocks `&mut x` (E0403)
    assert_error_code(
        r#"
fn bad_array_loan() -> u64 {
    let mut x: u64 = 1u64;
    let a = [&x, &x];
    let m = &mut x;
    *m = 2u64;
    *a[0usize]
}
"#,
        "E0403",
    );

    // Array repeat holding `&x` blocks `&mut x` (E0403)
    assert_error_code(
        r#"
fn bad_array_repeat_loan() -> u64 {
    let mut x: u64 = 1u64;
    let a = [&x; 2];
    let m = &mut x;
    *m = 2u64;
    *a[0usize]
}
"#,
        "E0403",
    );
}

#[test]
fn recursion_and_decreases_positive_cases() {
    // Direct recursive `spec fn` with `decreases`, helper call in `decreases` outside SCC,
    // recursive `sealed fn`, mutually recursive `sealed fn`s with `decreases`,
    // and unsealed partial-correctness recursion (Rule R2).
    assert_ok(
        r#"
spec fn measure_helper(n: int) -> int {
    if n < 0 { 0 } else { n }
}

spec fn rec_sum(n: int) -> int
    decreases measure_helper(n)
{
    if n <= 0 { 0 } else { n + rec_sum(n - 1) }
}

sealed fn sealed_fact(n: u64) -> u64
    requires n@ <= 10
    decreases n@
{
    if n == 0u64 { 1u64 } else { n * sealed_fact(n - 1u64) }
}

sealed fn is_even(n: u64) -> bool
    decreases n@
{
    if n == 0u64 { true } else { is_odd(n - 1u64) }
}

sealed fn is_odd(n: u64) -> bool
    decreases n@
{
    if n == 0u64 { false } else { is_even(n - 1u64) }
}

// Rule R2: unsealed `fn` recursion (direct and mutual) allowed without `decreases`.
fn unsealed_direct(n: u64) -> u64 {
    if n == 0u64 { 0u64 } else { unsealed_direct(n - 1u64) }
}

fn unsealed_a(n: u64) -> u64 {
    if n == 0u64 { 0u64 } else { unsealed_b(n - 1u64) }
}

fn unsealed_b(n: u64) -> u64 {
    if n == 0u64 { 1u64 } else { unsealed_a(n - 1u64) }
}
"#,
    );
}

#[test]
fn recursion_and_decreases_negative_rules_s1_s2_r1_and_contract_validation() {
    // Rule S2: direct recursive `spec fn` without `decreases` -> E0308.
    assert_error_code(
        r#"
spec fn no_dec_spec(n: int) -> int {
    if n <= 0 { 0 } else { no_dec_spec(n - 1) }
}
"#,
        "E0308",
    );

    // Rule S2: mutually recursive `spec fn` missing `decreases` on one member -> E0308.
    assert_error_code(
        r#"
spec fn spec_a(n: int) -> int
    decreases n
{
    if n <= 0 { 0 } else { spec_b(n - 1) }
}

spec fn spec_b(n: int) -> int {
    if n <= 0 { 0 } else { spec_a(n - 1) }
}
"#,
        "E0308",
    );

    // Rule S1: `decreases` of `spec fn` calls itself -> E0309.
    assert_error_code(
        r#"
spec fn self_in_dec(n: int) -> int
    decreases self_in_dec(n)
{
    0
}
"#,
        "E0309",
    );

    // Rule S1: `decreases` of `spec fn` calls another `spec fn` in its own SCC -> E0309.
    assert_error_code(
        r#"
spec fn mut_dec_a(n: int) -> int
    decreases mut_dec_b(n)
{
    if n <= 0 { 0 } else { mut_dec_b(n - 1) }
}

spec fn mut_dec_b(n: int) -> int
    decreases n
{
    if n <= 0 { 0 } else { mut_dec_a(n - 1) }
}
"#,
        "E0309",
    );

    // Rule R1: direct recursive `sealed fn` without `decreases` -> E0308.
    assert_error_code(
        r#"
sealed fn sealed_no_dec(n: u64) -> u64 {
    if n == 0u64 { 0u64 } else { sealed_no_dec(n - 1u64) }
}
"#,
        "E0308",
    );

    // Rule R1: mixed mutual SCC (`sealed fn` + unsealed `fn`) where unsealed lacks `decreases` -> E0308.
    assert_error_code(
        r#"
sealed fn sealed_m(n: u64) -> u64
    decreases n@
{
    if n == 0u64 { 0u64 } else { helper_m(n - 1u64) }
}

fn helper_m(n: u64) -> u64 {
    if n == 0u64 { 1u64 } else { sealed_m(n - 1u64) }
}
"#,
        "E0308",
    );

    // Rule R1: unsealed mutual SCC where one declares `decreases` and the other does not -> E0308.
    assert_error_code(
        r#"
fn half_dec_a(n: u64) -> u64
    decreases n@
{
    if n == 0u64 { 0u64 } else { half_dec_b(n - 1u64) }
}

fn half_dec_b(n: u64) -> u64 {
    if n == 0u64 { 1u64 } else { half_dec_a(n - 1u64) }
}
"#,
        "E0308",
    );

    // Duplicate `decreases` on `fn` / `spec fn` -> E0309.
    assert_error_code(
        r#"
sealed fn dup_dec(n: u64) -> u64
    decreases n@
    decreases n@
{
    n
}
"#,
        "E0309",
    );

    // `requires` on `spec fn` -> E0309.
    assert_error_code(
        r#"
spec fn spec_with_req(n: int) -> int
    requires n >= 0
{
    n
}
"#,
        "E0309",
    );

    // `ensures` on `spec fn` -> E0309.
    assert_error_code(
        r#"
spec fn spec_with_ens(n: int) -> int
    ensures result >= 0
{
    n
}
"#,
        "E0309",
    );

    // `decreases` on `axiom` -> E0309.
    assert_error_code(
        r#"
axiom bad_ax_dec(n: int)
    decreases n
    ensures n == n;
"#,
        "E0309",
    );
}

#[test]
fn generic_adts_bidirectional_inference_and_layouts() {
    let src = r#"
#[copy]
enum Option<T> {
    None,
    Some(T),
}

#[copy]
enum Result<T, E> {
    Ok(T),
    Err(E),
}

#[copy]
struct Pair<A, B> {
    first: A,
    second: B,
}

type MyOpt<T> = Option<T>;

fn unwrap_or<T>(opt: Option<T>, default: T) -> T {
    match opt {
        Option::Some(v) => v,
        Option::None => default,
    }
}

fn make_pair<A, B>(a: A, b: B) -> Pair<A, B> {
    Pair { first: a, second: b }
}

fn test_all() -> u64 {
    // Bidirectional inference: Step A peeks `42u64`, seeding `Option::None` as `Option<u64>`.
    let a: u64 = unwrap_or(Option::None, 42u64);
    // Expected-type seeding for `Option::None` and nested `Option<Option<u64>>`.
    let o: Option<u64> = Option::None;
    let nested: MyOpt<Option<u64>> = Option::Some(Option::None);
    let b: u64 = match nested {
        Option::<Option<u64>>::Some(Option::<u64>::Some(v)) => v,
        Option::<Option<u64>>::Some(Option::<u64>::None) => 1u64,
        Option::<Option<u64>>::None => 2u64,
    };
    let p = make_pair(10u64, true);
    let r: Result<Pair<u64, bool>, u32> = Result::Ok(p);
    let c: u64 = match r {
        Result::Ok(pr) => if pr.second { pr.first } else { 0u64 },
        Result::Err(code) => code as u64,
    };
    // Unsuffixed literal defaults to `i64` in `Exec`.
    let inferred_i64 = Option::Some(7);
    let d: i64 = unwrap_or(inferred_i64, 0i64);
    a + b + c + unwrap_or(o, 0u64) + (d as u64)
}
"#;
    let (sema, interner) = assert_ok(src);

    // Check `struct_layout` and `enum_layout` for concrete generic instantiations vs open `Ty::Param`.
    let opt_sym = interner.lookup("Option").unwrap();
    let DefId::Enum(opt_eid) = sema.symbols.top_level[&opt_sym].0 else {
        panic!("expected Option enum");
    };
    let opt_u64 = sema
        .symbols
        .enum_layout(
            opt_eid,
            &[Ty::Int(sema::Signedness::Unsigned, sema::IntWidth::B64)],
            &[],
            PtrWidth::W64,
        )
        .unwrap();
    assert_eq!(opt_u64.size, 16);
    assert_eq!(opt_u64.align, 8);
    assert_eq!(opt_u64.payload_size, 8);

    let opt_unit = sema
        .symbols
        .enum_layout(opt_eid, &[Ty::Unit], &[], PtrWidth::W64)
        .unwrap();
    assert_eq!(opt_unit.size, 4);
    assert_eq!(opt_unit.align, 4);
    assert_eq!(opt_unit.payload_size, 0);

    // Open `Ty::Param` must return `None` from layout queries.
    let param_ty = Ty::Param {
        index: 0,
        name: opt_sym,
    };
    assert!(
        sema.symbols
            .enum_layout(opt_eid, &[param_ty], &[], PtrWidth::W64)
            .is_none()
    );

    let pair_sym = interner.lookup("Pair").unwrap();
    let DefId::Struct(pair_sid) = sema.symbols.top_level[&pair_sym].0 else {
        panic!("expected Pair struct");
    };
    let pair_layout = sema
        .symbols
        .struct_layout(
            pair_sid,
            &[
                Ty::Int(sema::Signedness::Unsigned, sema::IntWidth::B8),
                Ty::Int(sema::Signedness::Unsigned, sema::IntWidth::B64),
            ],
            &[],
            PtrWidth::W64,
        )
        .unwrap();
    assert_eq!(pair_layout.size, 16);
    assert_eq!(pair_layout.align, 8);
    assert_eq!(pair_layout.field_offsets, vec![0, 8]);
}

#[test]
fn generic_copy_bounds_and_affine_type_params() {
    // Positive: `T: Copy` allows duplicating `x`, and `#[copy]` generic struct is Copy when fields are Copy.
    let ok_src = r#"
#[copy]
struct Pair<A, B> {
    a: A,
    b: B,
}

struct NonCopy {
    v: u64,
}

fn dup<T: Copy>(x: T) -> (T, T) {
    (x, x)
}

fn consume_pair(p: Pair<u64, NonCopy>) -> u64 {
    p.b.v
}

fn ok() -> u64 {
    let xy = dup(10u64);
    let p = Pair { a: 1u64, b: true };
    let pp = dup(p);
    let nc_pair = Pair { a: 3u64, b: NonCopy { v: 4u64 } };
    xy.0 + xy.1 + pp.0.a + pp.1.a + consume_pair(nc_pair)
}
"#;
    assert_ok(ok_src);

    // Negative E0401: unbounded `T` is affine `Move` by default.
    assert_error_code(
        r#"
fn bad_move_param<T>(x: T) -> (T, T) {
    (x, x)
}
"#,
        "E0401",
    );

    // Negative E0401: passing `NonCopy` to `T: Copy`.
    assert_error_code(
        r#"
struct NonCopy { v: u64 }
fn dup<T: Copy>(x: T) -> (T, T) { (x, x) }
fn bad() {
    let _ = dup(NonCopy { v: 1u64 });
}
"#,
        "E0401",
    );

    // Negative E0401: `#[copy] struct Pair<A, B>` instantiated with a non-Copy field is NOT Copy!
    assert_error_code(
        r#"
struct NonCopy { v: u64 }
#[copy]
struct Pair<A, B> { a: A, b: B }
fn dup<T: Copy>(x: T) -> (T, T) { (x, x) }
fn bad() {
    let p = Pair { a: 1u64, b: NonCopy { v: 2u64 } };
    let _ = dup(p);
}
"#,
        "E0401",
    );

    // Negative E0401: generic struct with `T: Copy` instantiated with `NonCopy` in type position.
    assert_error_code(
        r#"
struct NonCopy { v: u64 }
#[copy]
struct CopyBox<T: Copy> { inner: T }
fn bad(b: CopyBox<NonCopy>) -> u64 { b.inner.v }
"#,
        "E0401",
    );
}

#[test]
fn generic_restrictions_mut_ref_spec_only_cycles_non_regular_recursion_main_and_exhaustiveness() {
    // `&mut` banned as generic type arg (`E0205`) in both type expressions and calls.
    assert_error_code(
        r#"
enum Option<T> { None, Some(T) }
fn bad(o: Option<&mut u64>) { let _ = o; }
"#,
        "E0205",
    );
    assert_error_code(
        r#"
fn id<T>(x: T) -> T { x }
fn bad() {
    let mut x: u64 = 1u64;
    let _ = id(&mut x);
}
"#,
        "E0205",
    );

    // Spec-only type arg banned in `Exec` (`E0301`).
    assert_error_code(
        r#"
enum Option<T> { None, Some(T) }
fn bad() {
    let _ = Option::<int>::None;
}
"#,
        "E0301",
    );
    assert_error_code(
        r#"
fn id<T>(x: T) -> T { x }
fn bad() {
    let _ = id::<int>(1);
}
"#,
        "E0301",
    );

    // By-value cycle through generic wrapper (`E0202`).
    assert_error_code(
        r#"
struct Wrap<T> { inner: T }
struct Bad { w: Wrap<Bad> }
"#,
        "E0202",
    );

    // Pointer-mediated regular generic recursion is ALLOWED!
    assert_ok(
        r#"
struct Node<T> {
    next: *const Node<T>,
    val: T,
}
struct PtrBox<T> {
    p: *const T,
}
struct Linked {
    head: PtrBox<Linked>,
}
"#,
    );

    // Non-regular polymorphic ADT cycle even behind `*const` (`E0202`).
    assert_error_code(
        r#"
struct BadNest<T> {
    next: *const BadNest<(T, T)>,
    val: T,
}
"#,
        "E0202",
    );

    // Non-regular polymorphic function recursion (`E0308`).
    assert_error_code(
        r#"
fn blowup<T>(n: u64, x: T) -> u64 {
    if n == 0u64 { 0u64 } else { blowup(n - 1u64, (x, x)) }
}
"#,
        "E0308",
    );

    // Regular polymorphic self and mutual recursion (with swapped type params) is ALLOWED!
    assert_ok(
        r#"
fn rec_id<T>(n: u64, x: T) -> T {
    if n == 0u64 { x } else { rec_id(n - 1u64, x) }
}
fn ping<A, B>(n: u64, a: A, b: B) -> A {
    if n == 0u64 { a } else { pong(n - 1u64, b, a) }
}
fn pong<X, Y>(n: u64, x: X, y: Y) -> Y {
    if n == 0u64 { y } else { ping(n - 1u64, y, x) }
}
"#,
    );

    // Generic `fn main<T>()` is rejected with `E0310`.
    assert_error_code("fn main<T>() {}", "E0310");

    // Maranget exhaustiveness on generic `Option<u64>` and `Option<bool>`:
    // missing `Option::None` -> E0320.
    assert_error_code(
        r#"
enum Option<T> { None, Some(T) }
fn bad(o: Option<u64>) -> u64 {
    match o {
        Option::Some(v) => v,
    }
}
"#,
        "E0320",
    );

    // Missing `Option::Some(false)` on `Option<bool>` -> E0320.
    assert_error_code(
        r#"
enum Option<T> { None, Some(T) }
fn bad(o: Option<bool>) -> u64 {
    match o {
        Option::None => 0u64,
        Option::Some(true) => 1u64,
    }
}
"#,
        "E0320",
    );

    // Unreachable arm on `Option<u64>` -> E0321.
    assert_error_code(
        r#"
enum Option<T> { None, Some(T) }
fn bad(o: Option<u64>) -> u64 {
    match o {
        Option::None => 0u64,
        Option::Some(_) => 1u64,
        Option::Some(x) => x,
    }
}
"#,
        "E0321",
    );

    // Matching on open `Ty::Param` requires a wildcard/binding (`finite_ctors(&Ty::Param) == None`).
    assert_ok(
        r#"
fn id_match<T>(x: T) -> T {
    match x {
        v => v,
    }
}
"#,
    );
}

// ============================================================================
// Phase 4B: Multi-file Modules, `use`/`pub use`, Visibility (`E0210`), Paths
// ============================================================================

#[test]
fn module_scope_isolation_rejects_unqualified_cross_module_lookup() {
    // Root item is NOT visible unqualified inside a submodule.
    assert_error_code(
        r#"
fn root_helper() -> u64 { 1u64 }
mod sub {
    pub fn caller() -> u64 { root_helper() }
}
"#,
        "E0206",
    );

    // Submodule item is NOT visible unqualified in root.
    assert_error_code(
        r#"
mod sub {
    pub fn inner() -> u64 { 1u64 }
}
fn caller() -> u64 { inner() }
"#,
        "E0206",
    );

    // Sibling submodule item is NOT visible unqualified in another sibling.
    assert_error_code(
        r#"
mod a {
    pub fn helper() -> u64 { 1u64 }
}
mod b {
    pub fn caller() -> u64 { helper() }
}
"#,
        "E0206",
    );

    // Unexpanded external `mod foo;` emits `E0211`.
    assert_error_code("mod external;", "E0211");
}

#[test]
fn use_aliases_groups_and_pub_use_reexport_chains() {
    let src = r#"
use mid::Point as Pt;
use mid::{add_one, deep_val as dv, leaf::Tag};

mod mid {
    pub use inner::Point;
    pub use inner::add_one;
    pub use inner::deep_val;
    pub use inner::leaf;

    mod inner {
        pub mod leaf {
            #[copy]
            pub struct Point {
                pub x: u64,
                pub y: u64,
            }

            pub enum Tag {
                Zero,
                One(u64),
            }

            pub const DEEP: u64 = 42u64;

            pub fn add_one(v: u64) -> u64 { v + 1u64 }
            pub fn deep_val() -> u64 { DEEP }
        }

        pub use leaf::Point;
        pub use leaf::add_one;
        pub use leaf::deep_val;
    }
}

fn driver() -> u64 {
    let p = Pt { x: dv(), y: add_one(1u64) };
    let t = Tag::One(p.x + p.y);
    match t {
        Tag::Zero => 0u64,
        Tag::One(v) => v,
    }
}
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("chains.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    // Exercise `SourceMap` directly as a `SourceProvider`.
    let sema = analyze_program(&program, &sm, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "unexpected errors: {:?}",
        diags.as_slice()
    );

    // Verify display names and MIR stems for nested items vs root items.
    let sid = sema.symbols.structs[0].id;
    assert_eq!(
        sema.symbols.struct_display_name(sid, &interner),
        "mid::inner::leaf::Point"
    );
    assert_eq!(
        sema.symbols.struct_mir_stem(sid, &interner),
        "mid__inner__leaf__Point"
    );
    let eid = sema.symbols.enums[0].id;
    assert_eq!(
        sema.symbols.enum_display_name(eid, &interner),
        "mid::inner::leaf::Tag"
    );
    assert_eq!(
        sema.symbols.enum_mir_stem(eid, &interner),
        "mid__inner__leaf__Tag"
    );
    let root_fn = sema
        .symbols
        .fns
        .iter()
        .find(|f| interner.resolve(f.name) == "driver")
        .unwrap();
    assert_eq!(sema.symbols.fn_mir_stem(root_fn.id, &interner), "driver");
    let leaf_fn = sema
        .symbols
        .fns
        .iter()
        .find(|f| interner.resolve(f.name) == "add_one")
        .unwrap();
    assert_eq!(
        sema.symbols.fn_mir_stem(leaf_fn.id, &interner),
        "mid__inner__leaf__add_one"
    );
}

#[test]
fn cyclic_pub_use_emits_e0202_and_unresolved_use_emits_e0206() {
    // Mutual `pub use` cycle -> E0202.
    assert_error_code(
        r#"
mod a { pub use b::Foo; }
mod b { pub use a::Foo; }
"#,
        "E0202",
    );

    // Self-referential `pub use` cycle -> E0202.
    assert_error_code(
        r#"
mod a { pub use a::Foo; }
"#,
        "E0202",
    );

    // Unresolved `use` -> E0206.
    assert_error_code(
        r#"
mod a {}
use a::Missing;
"#,
        "E0206",
    );
}

#[test]
fn privacy_e0210_on_items_modules_fields_and_struct_literals() {
    // Private `fn`
    assert_error_code(
        r#"
mod m { fn secret() -> u64 { 1u64 } }
fn main() -> u64 { m::secret() }
"#,
        "E0210",
    );

    // Private `struct`
    assert_error_code(
        r#"
mod m { struct Hidden { pub x: u64 } }
fn f(h: m::Hidden) -> u64 { h.x }
"#,
        "E0210",
    );

    // Private `enum`
    assert_error_code(
        r#"
mod m { enum Hidden { A } }
fn f() -> m::Hidden { m::Hidden::A }
"#,
        "E0210",
    );

    // Private `const`
    assert_error_code(
        r#"
mod m { const K: u64 = 7u64; }
fn f() -> u64 { m::K }
"#,
        "E0210",
    );

    // Private `type` alias
    assert_error_code(
        r#"
mod m { type Word = u64; }
fn f(x: m::Word) -> u64 { x }
"#,
        "E0210",
    );

    // Private nested `mod`
    assert_error_code(
        r#"
mod outer {
    mod secret {
        pub fn f() -> u64 { 1u64 }
    }
}
fn main() -> u64 { outer::secret::f() }
"#,
        "E0210",
    );

    // Private `use` does not leak outside module
    assert_error_code(
        r#"
mod a { pub fn f() -> u64 { 1u64 } }
mod b { use a::f; }
fn main() -> u64 { b::f() }
"#,
        "E0210",
    );

    // Private struct field read
    assert_error_code(
        r#"
mod m {
    pub struct Boxed {
        pub open: u64,
        secret: u64,
    }
    pub fn make() -> Boxed { Boxed { open: 1u64, secret: 2u64 } }
}
fn main() -> u64 {
    let b = m::make();
    b.secret
}
"#,
        "E0210",
    );

    // Private struct field write
    assert_error_code(
        r#"
mod m {
    pub struct Boxed {
        pub open: u64,
        secret: u64,
    }
    pub fn make() -> Boxed { Boxed { open: 1u64, secret: 2u64 } }
}
fn main() {
    let mut b = m::make();
    b.secret = 9u64;
}
"#,
        "E0210",
    );

    // Cross-module struct literal with private field provided
    assert_error_code(
        r#"
mod m {
    pub struct Boxed {
        pub open: u64,
        secret: u64,
    }
}
fn main() -> m::Boxed {
    m::Boxed { open: 1u64, secret: 2u64 }
}
"#,
        "E0210",
    );

    // Cross-module struct literal with private field omitted
    assert_error_code(
        r#"
mod m {
    pub struct Boxed {
        pub open: u64,
        secret: u64,
    }
}
fn main() -> m::Boxed {
    m::Boxed { open: 1u64 }
}
"#,
        "E0210",
    );

    // Descendant submodule CAN access parent's private items and private struct fields.
    assert_ok(
        r#"
mod parent {
    struct Secret {
        val: u64,
    }
    fn make() -> Secret { Secret { val: 7u64 } }

    mod child {
        use parent::Secret;
        use parent::make;

        pub fn read() -> u64 {
            let s: Secret = make();
            let s2 = Secret { val: s.val + 1u64 };
            s2.val
        }
    }
}
"#,
    );
}

#[test]
fn bare_enum_variant_import_rejected_with_e0206_and_note() {
    for src in [
        r#"
enum Option { None, Some(u64) }
use Option::None;
"#,
        r#"
mod m { pub enum Option { None, Some(u64) } }
use m::Option::None;
"#,
    ] {
        let (_, _, diags, _) = check(src);
        let diag = diags
            .iter()
            .find(|d| d.code.as_deref() == Some("E0206"))
            .expect("expected E0206 on bare variant import");
        assert!(
            !diag.notes.is_empty(),
            "expected helpful note on bare variant import diagnostic"
        );
    }
}

#[test]
fn multi_segment_struct_enum_turbofish_and_side_tables() {
    let src = r#"
mod a {
    pub mod b {
        #[copy]
        pub struct Pair<T> {
            pub fst: T,
            pub snd: T,
        }

        #[copy]
        pub enum Opt<T> {
            None,
            Some(T),
        }

        pub spec fn ok(p: Pair<u64>) -> prop {
            forall(x: Pair<u64>) x.fst == x.fst
        }
    }
}

mod other {
    // Non-root `fn main<T>` is allowed (only root `main` forbids generics).
    pub fn main<T>(x: T) -> T { x }
}

fn use_qualified() -> u64 {
    let p = a::b::Pair::<u64> { fst: 10u64, snd: 20u64 };
    let o1: a::b::Opt<u64> = a::b::Opt::<u64>::None;
    let o2 = a::b::Opt::<u64>::Some(p.fst + p.snd);
    let r1 = match o1 {
        a::b::Opt::<u64>::None => 0u64,
        a::b::Opt::<u64>::Some(v) => v,
    };
    let r2 = match o2 {
        a::b::Opt::None => 0u64,
        a::b::Opt::Some(v) => v,
    };
    other::main::<u64>(r1 + r2)
}
"#;
    let (sema, _) = assert_ok(src);

    // `expr_defs` records `DefId::Struct` on `Expr::StructLit`.
    assert!(
        sema.expr_defs
            .values()
            .any(|d| matches!(d, DefId::Struct(_))),
        "expected DefId::Struct recorded in expr_defs for StructLit"
    );

    // `pat_variants` records resolved `(EnumId, u32)` for all 4 `Pattern::Variant` arms.
    assert_eq!(sema.pat_variants.len(), 4);

    // `quant_binder_types` records the resolved `Ty::Struct` for `forall(x: Pair<u64>)`.
    assert_eq!(sema.quant_binder_types.len(), 1);
    assert!(
        sema.quant_binder_types
            .values()
            .all(|ty| matches!(ty, Ty::Struct(_, args, _) if args.len() == 1))
    );
}

#[test]
fn cross_module_mutual_recursion_enforces_decreases_e0308() {
    // Mutual recursion across modules without `decreases` on `sealed fn` -> E0308.
    assert_error_code(
        r#"
mod a {
    pub sealed fn even(n: u64) -> bool {
        if n == 0u64 { true } else { b::odd(n - 1u64) }
    }
}
mod b {
    pub sealed fn odd(n: u64) -> bool {
        if n == 0u64 { false } else { a::even(n - 1u64) }
    }
}
"#,
        "E0308",
    );

    // Mutual recursion across modules without `decreases` on `spec fn` -> E0308.
    assert_error_code(
        r#"
mod a {
    pub spec fn s_even(n: nat) -> bool {
        if n == 0nat { true } else { b::s_odd(n - 1nat) }
    }
}
mod b {
    pub spec fn s_odd(n: nat) -> bool {
        if n == 0nat { false } else { a::s_even(n - 1nat) }
    }
}
"#,
        "E0308",
    );

    // With `decreases` on both cross-module functions, it passes cleanly!
    assert_ok(
        r#"
mod a {
    pub sealed fn even(n: u64) -> bool
        decreases n@
    {
        if n == 0u64 { true } else { b::odd(n - 1u64) }
    }
}
mod b {
    pub sealed fn odd(n: u64) -> bool
        decreases n@
    {
        if n == 0u64 { false } else { a::even(n - 1u64) }
    }
}
"#,
    );
}

#[test]
fn const_generics_arrays_consts_inference_and_repr_c_layout() {
    let src = r#"
const BASE_CAP: usize = 4;
const CAP: usize = BASE_CAP * 2;

struct RingBuffer<T: Copy, const N: usize> {
    data: [T; N],
    head: usize,
    len: usize,
}

type DefaultBuf = RingBuffer<u64, CAP>;
type CustomBuf<const M: usize> = RingBuffer<u8, M>;

fn make_zeroed<T: Copy, const N: usize>(zero: T) -> [T; N] {
    [zero; N]
}

fn array_len_const<T: Copy, const N: usize>(arr: &[T; N]) -> usize
    ensures result@ == N@
{
    let _ = arr;
    N
}

fn main() -> usize {
    let a: [u64; CAP] = make_zeroed::<u64, { 4 + 4 }>(0u64);
    let n1 = array_len_const(&a);
    let b: [u8; 4] = make_zeroed(1u8);
    let n2 = array_len_const(&b);
    let rb: DefaultBuf = RingBuffer { data: [0u64; CAP], head: 0usize, len: 0usize };
    let cb: CustomBuf<16> = RingBuffer { data: [0u8; 16], head: 0usize, len: 0usize };
    let _ = rb;
    let _ = cb;
    n1 + n2
}
"#;
    let (sema, interner) = assert_ok(src);

    // Check const_usize_values evaluated properly.
    let base_sym = interner.lookup("BASE_CAP").unwrap();
    let cap_sym = interner.lookup("CAP").unwrap();
    let DefId::Const(base_cid) = sema.symbols.top_level[&base_sym].0 else {
        panic!("expected ConstId");
    };
    let DefId::Const(cap_cid) = sema.symbols.top_level[&cap_sym].0 else {
        panic!("expected ConstId");
    };
    assert_eq!(
        sema.symbols.const_usize_values[base_cid.0 as usize],
        Some(4)
    );
    assert_eq!(sema.symbols.const_usize_values[cap_cid.0 as usize], Some(8));

    // Check repr(C) struct_layout for concrete RingBuffer<u64, 8> vs open ConstVal::Param.
    let rb_sym = interner.lookup("RingBuffer").unwrap();
    let DefId::Struct(rb_sid) = sema.symbols.top_level[&rb_sym].0 else {
        panic!("expected StructId");
    };
    let layout = sema
        .symbols
        .struct_layout(
            rb_sid,
            &[Ty::Int(sema::Signedness::Unsigned, sema::IntWidth::B64)],
            &[sema::ConstVal::Value(8)],
            PtrWidth::W64,
        )
        .unwrap();
    // data: [u64; 8] = 64 bytes @ 0, head: usize = 8 @ 64, len: usize = 8 @ 72 => total 80, align 8
    assert_eq!(layout.size, 80);
    assert_eq!(layout.align, 8);
    assert_eq!(layout.field_offsets, vec![0, 64, 72]);

    // Open ConstVal::Param returns None from layout queries.
    let open_layout = sema.symbols.struct_layout(
        rb_sid,
        &[Ty::Int(sema::Signedness::Unsigned, sema::IntWidth::B64)],
        &[sema::ConstVal::Param {
            index: 0,
            name: rb_sym,
        }],
        PtrWidth::W64,
    );
    assert!(open_layout.is_none());

    // Check expr_const_args recorded for inferred const generic calls (`make_zeroed` / `array_len_const`).
    assert!(
        sema.expr_const_args
            .values()
            .any(|v| v == &[sema::ConstVal::Value(8)])
    );
    assert!(
        sema.expr_const_args
            .values()
            .any(|v| v == &[sema::ConstVal::Value(4)])
    );
}

#[test]
fn const_generics_negative_diagnostics_e0202_e0206_e0207_e0310() {
    // Non-usize const param -> E0207
    assert_error_code("struct Bad<const N: u32> { x: u32 }", "E0207");

    // Arithmetic over ConstVal::Param -> E0207
    assert_error_code(
        "fn bad<const N: usize>(a: [u64; N + 1]) { let _ = a; }",
        "E0207",
    );

    // Cyclic const declarations -> E0202
    assert_error_code("const A: usize = B; const B: usize = A;", "E0202");

    // Non-usize const used as array length -> E0207
    assert_error_code(
        "const C: u32 = 4u32; fn f(a: [u8; C]) { let _ = a; }",
        "E0207",
    );

    // Const mismatch `[u64; 4]` vs `[u64; 8]` -> E0310
    assert_error_code(
        r#"
fn take8(a: [u64; 8]) { let _ = a; }
fn caller() {
    let a: [u64; 4] = [0u64; 4];
    take8(a);
}
"#,
        "E0310",
    );

    // Const mismatch on struct `Buf<4>` vs `Buf<8>` -> E0310
    assert_error_code(
        r#"
struct Buf<const N: usize> { data: [u8; N] }
fn take(b: Buf<8>) { let _ = b; }
fn caller() {
    let b: Buf<4> = Buf { data: [0u8; 4] };
    take(b);
}
"#,
        "E0310",
    );

    // Generic `main<const N: usize>` rejected -> E0310
    assert_error_code("fn main<const N: usize>() {}", "E0310");

    // Const parameter used as a type -> E0206
    assert_error_code("fn bad<const N: usize>(x: N) { let _ = x; }", "E0206");

    // Unconstrained const param on impl -> E0207
    assert_error_code(
        r#"
struct S { x: u64 }
impl<const N: usize> S {
    fn get(&self) -> usize { N }
}
"#,
        "E0207",
    );
}

#[test]
fn inherent_impl_methods_auto_ref_reborrow_and_enum_self() {
    let src = r#"
struct RingBuffer<T: Copy, const N: usize> {
    data: [T; N],
    len: usize,
}

impl<T: Copy, const N: usize> RingBuffer<T, N> {
    pub fn new(zero: T) -> Self {
        Self { data: [zero; N], len: 0usize }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn push(&mut self, val: T)
        requires self.len@ < N@
    {
        self.data[self.len] = val;
        self.len += 1usize;
    }

    pub fn tag<U: Copy>(&self, extra: U) -> (usize, U) {
        (self.len, extra)
    }

    pub fn into_len(self) -> usize {
        self.len
    }

    pub spec fn is_empty(&self) -> prop {
        self.len@ == 0
    }
}

#[copy]
enum Maybe<T> {
    None,
    Some(T),
}

impl<T: Copy> Maybe<T> {
    pub fn none() -> Self {
        Self::None
    }

    pub fn some(x: T) -> Self {
        Self::Some(x)
    }

    pub fn unwrap_or(self, default: T) -> T {
        match self {
            Self::Some(v) => v,
            Self::None => default,
        }
    }
}

fn use_ref(r: &mut RingBuffer<u64, 4>) -> usize
    requires r.len@ < 4
{
    r.push(10u64);
    r.len()
}

fn main() -> u64 {
    let mut rb: RingBuffer<u64, 4> = RingBuffer::new(0u64);
    proof {
        assert rb.is_empty();
        assert rb@.is_empty();
    }
    rb.push(1u64);
    let _ = use_ref(&mut rb);
    let pair = rb.tag::<bool>(true);
    let _ = pair.0;
    let _ = rb.into_len();

    let m1: Maybe<u64> = Maybe::some(42u64);
    let m2 = Maybe::<u64>::none();
    let rm1 = &m1;
    // Copy enum allows auto-deref on by-value `self` method.
    let v1 = rm1.unwrap_or(0u64);
    let v2 = m2.unwrap_or(7u64);
    v1 + v2
}
"#;
    let (sema, interner) = assert_ok(src);

    // Check `fn_display_name` and `fn_mir_stem` for inherent methods.
    let push_sig = sema
        .symbols
        .fns
        .iter()
        .find(|f| interner.resolve(f.name) == "push")
        .expect("push method");
    assert_eq!(
        sema.symbols.fn_display_name(push_sig.id, &interner),
        "RingBuffer::push"
    );
    assert_eq!(
        sema.symbols.fn_mir_stem(push_sig.id, &interner),
        "RingBuffer__push"
    );
}

#[test]
fn inherent_impl_negative_borrow_visibility_modal_and_recursion_checks() {
    // Calling `&mut self` on immutable local -> E0402
    assert_error_code(
        r#"
struct Counter { n: u64 }
impl Counter {
    fn inc(&mut self) { self.n += 1u64; }
}
fn bad() {
    let c = Counter { n: 0u64 };
    c.inc();
}
"#,
        "E0402",
    );

    // Calling `&mut self` on immutable `&Counter` -> E0402
    assert_error_code(
        r#"
struct Counter { n: u64 }
impl Counter {
    fn inc(&mut self) { self.n += 1u64; }
}
fn bad(c: &Counter) {
    c.inc();
}
"#,
        "E0402",
    );

    // Calling `&self` method while mutably borrowed -> E0404
    assert_error_code(
        r#"
struct Counter { n: u64 }
impl Counter {
    fn get(&self) -> u64 { self.n }
    fn add(&mut self, v: u64) { self.n += v; }
}
fn bad() {
    let mut c = Counter { n: 1u64 };
    c.add(c.get());
}
"#,
        "E0404",
    );

    // Use-after-move after by-value `self` on non-Copy struct -> E0401
    assert_error_code(
        r#"
struct Handle { id: u64 }
impl Handle {
    fn close(self) {}
    fn id(&self) -> u64 { self.id }
}
fn bad() -> u64 {
    let h = Handle { id: 1u64 };
    h.close();
    h.id()
}
"#,
        "E0401",
    );

    // Auto-deref by-value `self` through `&Handle` on non-Copy struct -> E0401
    assert_error_code(
        r#"
struct Handle { id: u64 }
impl Handle {
    fn close(self) {}
}
fn bad(h: &Handle) {
    h.close();
}
"#,
        "E0401",
    );

    // Private method called from another module -> E0210
    assert_error_code(
        r#"
mod m {
    pub struct S { pub x: u64 }
    impl S {
        fn secret(&self) -> u64 { self.x }
    }
}
fn bad() -> u64 {
    let s = m::S { x: 1u64 };
    s.secret()
}
"#,
        "E0210",
    );

    // Duplicate method across two `impl` blocks -> E0201
    assert_error_code(
        r#"
struct S { x: u64 }
impl S { fn f(&self) -> u64 { self.x } }
impl S { fn f(&self) -> u64 { self.x } }
"#,
        "E0201",
    );

    // Method colliding with enum variant -> E0201
    assert_error_code(
        r#"
enum E { Foo, Bar }
impl E { fn Foo(&self) -> u64 { 0u64 } }
"#,
        "E0201",
    );

    // Calling `spec fn` method from `Exec` -> E0305
    assert_error_code(
        r#"
struct S { x: u64 }
impl S { spec fn s(&self) -> int { self.x@ } }
fn bad(s: &S) -> int { s.s() }
"#,
        "E0305",
    );

    // `&mut self` on `spec fn` -> E0303
    assert_error_code(
        r#"
struct S { x: u64 }
impl S { spec fn bad(&mut self) -> int { self.x@ } }
"#,
        "E0303",
    );

    // Recursive `sealed fn` method via `self.countdown(...)` without `decreases` -> E0308
    assert_error_code(
        r#"
struct S { x: u64 }
impl S {
    sealed fn countdown(&self, n: u64) -> u64 {
        if n == 0u64 { self.x } else { self.countdown(n - 1u64) }
    }
}
"#,
        "E0308",
    );

    // Inherent `impl` on primitive -> E0206
    assert_error_code("impl u64 { fn f(&self) -> u64 { *self } }", "E0206");

    // `Self` outside `impl` -> E0206
    assert_error_code("fn bad() -> Self { 0u64 }", "E0206");

    // Calling associated function via dot syntax -> E0311
    assert_error_code(
        r#"
struct S { x: u64 }
impl S { fn new() -> Self { Self { x: 0u64 } } }
fn bad() {
    let s = S::new();
    let _ = s.new();
}
"#,
        "E0311",
    );
}

#[test]
fn struct_representation_invariants_positive_and_negative() {
    // Positive: struct invariant with `self`, fields, const param `N@`, and logical operators.
    assert_ok(
        r#"
struct RingBuffer<T: Copy, const N: usize>
    invariant self.len@ <= N@
    invariant self.head@ < N@
    invariant N@ > 0
{
    data: [T; N],
    head: usize,
    len: usize,
}
"#,
    );

    // Negative: `old(...)` forbidden in struct invariant -> E0306
    assert_error_code(
        r#"
struct BadOld
    invariant old(self.x)@ >= 0
{
    x: u64,
}
"#,
        "E0306",
    );

    // Negative: `result` forbidden in struct invariant -> E0307
    assert_error_code(
        r#"
struct BadResult
    invariant result == 0
{
    x: u64,
}
"#,
        "E0307",
    );

    // Negative: non-prop / non-bool struct invariant -> E0310
    assert_error_code(
        r#"
struct BadTy
    invariant self.x
{
    x: u64,
}
"#,
        "E0310",
    );
}

// ============================================================================
// Stage 6 Phase 6B Wave 1: Traits with Verified Mathematical Laws
// ============================================================================

#[test]
fn traits_full_workflow_all_four_call_syntaxes_and_side_tables() {
    let src = r#"
mod ord {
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
}

use ord::Ord;

#[copy]
struct Wrapper<T: Ord + Copy> {
    inner: T,
}

struct NonCopyKey {
    id: u64,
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

impl Ord for NonCopyKey {
    spec fn le(a: NonCopyKey, b: NonCopyKey) -> prop {
        a.id@ <= b.id@
    }

    sealed fn cmp(&self, other: &Self) -> i32 {
        if self.id < other.id { -1i32 } else if self.id > other.id { 1i32 } else { 0i32 }
    }
}

impl Ord for (u64, u64) {
    spec fn le(a: Self, b: Self) -> prop {
        a.0@ < b.0@ || (a.0@ == b.0@ && a.1@ <= b.1@)
    }

    sealed fn cmp(&self, other: &Self) -> i32 {
        if self.0 < other.0 { -1i32 }
        else if self.0 > other.0 { 1i32 }
        else { self.1.cmp(&other.1) }
    }
}

impl<T: Ord, const N: usize> Ord for [T; N] {
    spec fn le(a: Self, b: Self) -> prop {
        a == b
    }

    sealed fn cmp(&self, _other: &Self) -> i32 {
        0i32
    }
}

// Generic function using all 3 parametric call syntaxes: method, T::, Ord::
sealed fn min_val<T: Ord + Copy>(a: T, b: T) -> T
    ensures T::le(result, a) && Ord::le(result, b)
{
    let c1 = a.cmp(&b);
    let c2 = T::cmp(&a, &b);
    let c3 = Ord::cmp(&a, &b);
    if c1 <= 0i32 && c2 <= 0i32 && c3 <= 0i32 { a } else { b }
}

// Non-Copy struct calling trait `&self` method does NOT move receiver!
sealed fn compare_non_copy(a: NonCopyKey, b: NonCopyKey) -> (i32, NonCopyKey, NonCopyKey)
    ensures Ord::le(a@, a@)
{
    let r1 = a.cmp(&b);
    let r2 = Ord::cmp(&a, &b);
    let r3 = ord::Ord::cmp::<u64>(&a.id, &b.id);
    (r1 + r2 + r3, a, b)
}

// Non-Copy generic `T: Ord` calling `a.cmp(&b)` does NOT move `a`!
sealed fn compare_generic_non_copy<T: Ord>(a: T, b: T) -> (i32, T, T) {
    let r = a.cmp(&b);
    (r, a, b)
}

sealed fn use_nested_wrapper(w1: Wrapper<Wrapper<u64>>, w2: Wrapper<Wrapper<u64>>) -> i32 {
    let r1 = w1.cmp(&w2);
    let p1 = (1u64, 2u64);
    let p2 = (1u64, 3u64);
    let r2 = p1.cmp(&p2);
    let arr1 = [1u64, 2u64];
    let arr2 = [1u64, 2u64];
    let r3 = arr1.cmp(&arr2);
    let _ = min_val(w1, w2);
    r1 + r2 + r3
}
"#;
    let (sema, interner) = assert_ok(src);

    assert_eq!(sema.symbols.traits.len(), 1);
    let ord_id = sema.symbols.traits[0].id;
    assert_eq!(
        sema.symbols.trait_display_name(ord_id, &interner),
        "ord::Ord"
    );
    assert_eq!(sema.symbols.traits[0].methods.len(), 2);
    assert_eq!(sema.symbols.traits[0].laws.len(), 2);
    assert_eq!(sema.symbols.trait_impls.len(), 5);

    // Check law_proofs recorded on `impl Ord for u64` and `impl<T: Ord + Copy> Ord for Wrapper<T>`
    assert!(sema.symbols.trait_impls[0].law_proofs[0].is_some());
    assert!(sema.symbols.trait_impls[0].law_proofs[1].is_none());
    assert!(sema.symbols.trait_impls[1].law_proofs[0].is_none());
    assert!(sema.symbols.trait_impls[1].law_proofs[1].is_some());
    assert_eq!(sema.symbols.theorems.len(), 2);

    // Verify `impl_method_info` and `fn_display_name` / `fn_mir_stem`
    let u64_cmp_fid = sema.symbols.trait_impls[0].methods[1].unwrap();
    assert_eq!(
        sema.symbols.impl_method_info.get(&u64_cmp_fid),
        Some(&(sema.symbols.trait_impls[0].id, 1))
    );
    assert_eq!(
        sema.symbols.fn_display_name(u64_cmp_fid, &interner),
        "<u64 as ord::Ord>::cmp"
    );
    assert_eq!(
        sema.symbols.fn_mir_stem(u64_cmp_fid, &interner),
        "trait_impl_0__cmp"
    );

    // Verify `resolve_trait_impl_in_bounds` for concrete, nested generic, and StructView
    let u64_ty = Ty::Int(sema::Signedness::Unsigned, sema::IntWidth::B64);
    assert!(matches!(
        sema.symbols
            .resolve_trait_impl_in_bounds(&u64_ty, ord_id, &[]),
        Some(ResolvedTraitImpl::Concrete { impl_id, .. }) if impl_id == sema.symbols.trait_impls[0].id
    ));
    let wrapper_sid = sema.symbols.structs[0].id;
    let nested_wrapper = Ty::Struct(
        wrapper_sid,
        vec![Ty::Struct(wrapper_sid, vec![u64_ty.clone()], vec![])],
        vec![],
    );
    assert!(matches!(
        sema.symbols
            .resolve_trait_impl_in_bounds(&nested_wrapper, ord_id, &[]),
        Some(ResolvedTraitImpl::Concrete { impl_id, .. }) if impl_id == sema.symbols.trait_impls[1].id
    ));
    let key_sid = sema.symbols.structs[1].id;
    let key_view = Ty::StructView(key_sid, vec![], vec![]);
    assert!(matches!(
        sema.symbols
            .resolve_trait_impl_in_bounds(&key_view, ord_id, &[]),
        Some(ResolvedTraitImpl::Concrete { impl_id, .. }) if impl_id == sema.symbols.trait_impls[2].id
    ));

    // Verify `DefId::TraitMethod` + `expr_type_args` recorded for all trait calls!
    let trait_method_calls: Vec<_> = sema
        .expr_defs
        .iter()
        .filter(|(_, def)| matches!(def, DefId::TraitMethod(tid, _) if *tid == ord_id))
        .collect();
    assert!(
        trait_method_calls.len() >= 10,
        "expected >= 10 TraitMethod expr_defs entries, got {}",
        trait_method_calls.len()
    );
    for &(eid, _) in &trait_method_calls {
        let targs = sema
            .expr_type_args
            .get(eid)
            .expect("expected expr_type_args[eid] = vec![self_ty] for TraitMethod call");
        assert_eq!(targs.len(), 1);
    }
}

#[test]
fn traits_inherent_method_priority_and_disjoint_impls() {
    let src = r#"
trait Foo {
    fn tag(&self) -> u64;
}

struct Item {
    v: u64,
}

impl Item {
    fn tag(&self) -> u64 {
        self.v + 1u64
    }
}

impl Foo for Item {
    fn tag(&self) -> u64 {
        self.v + 2u64
    }
}

struct Pair<A, B> {
    a: A,
    b: B,
}

impl<T: Foo> Foo for Pair<T, T> {
    fn tag(&self) -> u64 {
        self.a.tag()
    }
}

// Disjoint from `Pair<T, T>` because `u64 != u32`!
impl Foo for Pair<u64, u32> {
    fn tag(&self) -> u64 {
        self.a
    }
}

// Disjoint fixed-length array impls (`4 != 8`)!
impl Foo for [u64; 4] {
    fn tag(&self) -> u64 {
        4u64
    }
}

impl Foo for [u64; 8] {
    fn tag(&self) -> u64 {
        8u64
    }
}

fn call_both(it: Item) -> u64 {
    let a = it.tag();        // inherent priority -> DefId::Fn
    let b = Foo::tag(&it);   // explicit trait -> DefId::TraitMethod
    a + b
}
"#;
    let (sema, _) = assert_ok(src);
    assert!(
        sema.expr_defs.values().any(|d| matches!(d, DefId::Fn(_))),
        "expected inherent call to resolve to DefId::Fn"
    );
    assert!(
        sema.expr_defs
            .values()
            .any(|d| matches!(d, DefId::TraitMethod(_, 0))),
        "expected Foo::tag(&it) to resolve to DefId::TraitMethod"
    );
}

#[test]
fn traits_coherence_overlap_blanket_orphan_e0220() {
    // Duplicate concrete impl -> E0220
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
impl Ord for u64 { fn cmp(&self, other: &Self) -> i32 { 0i32 } }
impl Ord for u64 { fn cmp(&self, other: &Self) -> i32 { 1i32 } }
"#,
        "E0220",
    );

    // Overlapping generic vs concrete via structural unification (`Pair<T, T>` vs `Pair<u64, u64>`) -> E0220
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
struct Pair<A, B> { a: A, b: B }
impl<T: Ord> Ord for Pair<T, T> { fn cmp(&self, other: &Self) -> i32 { 0i32 } }
impl Ord for Pair<u64, u64> { fn cmp(&self, other: &Self) -> i32 { 0i32 } }
"#,
        "E0220",
    );

    // Overlapping const-generic array impls (`[T; 4]` vs `[T; N]`) -> E0220
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
impl<T: Ord> Ord for [T; 4] { fn cmp(&self, other: &Self) -> i32 { 0i32 } }
impl<T: Ord, const N: usize> Ord for [T; N] { fn cmp(&self, other: &Self) -> i32 { 0i32 } }
"#,
        "E0220",
    );

    // Blanket impl `impl<T> Ord for T` -> E0220
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
impl<T> Ord for T { fn cmp(&self, other: &Self) -> i32 { 0i32 } }
"#,
        "E0220",
    );

    // Unsupported target type (`&u64`) -> E0220
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
impl Ord for &u64 { fn cmp(&self, other: &Self) -> i32 { 0i32 } }
"#,
        "E0220",
    );

    // Unconstrained type param in trait impl -> E0220
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
impl<T> Ord for u64 { fn cmp(&self, other: &Self) -> i32 { 0i32 } }
"#,
        "E0220",
    );

    // Orphan rule: user code outside `core` implementing `core` trait for primitive `u64` -> E0220
    assert_error_code(
        r#"
mod core {
    pub mod ord {
        pub trait Ord { fn cmp(&self, other: &Self) -> i32; }
    }
}
impl core::ord::Ord for u64 {
    fn cmp(&self, other: &Self) -> i32 { 0i32 }
}
"#,
        "E0220",
    );

    // Orphan rule: user code outside `core` implementing `core` trait for `core` ADT -> E0220
    assert_error_code(
        r#"
mod core {
    pub mod ord {
        pub trait Ord { fn cmp(&self, other: &Self) -> i32; }
        pub struct CoreBox { pub v: u64 }
    }
}
impl core::ord::Ord for core::ord::CoreBox {
    fn cmp(&self, other: &Self) -> i32 { 0i32 }
}
"#,
        "E0220",
    );

    // Orphan rule positive: user code CAN implement a `core` trait for a local user struct!
    assert_ok(
        r#"
mod core {
    pub mod ord {
        pub trait Ord { fn cmp(&self, other: &Self) -> i32; }
    }
}
struct LocalKey { v: u64 }
impl core::ord::Ord for LocalKey {
    fn cmp(&self, other: &Self) -> i32 {
        if self.v < other.v { -1i32 } else if self.v > other.v { 1i32 } else { 0i32 }
    }
}
"#,
    );
}

#[test]
fn traits_completeness_e0221_and_conformance_e0222() {
    // Missing executable method -> E0221
    assert_error_code(
        r#"
trait Ord {
    spec fn le(a: Self, b: Self) -> prop;
    fn cmp(&self, other: &Self) -> i32;
}
impl Ord for u64 {
    spec fn le(a: Self, b: Self) -> prop { a@ <= b@ }
}
"#,
        "E0221",
    );

    // Missing spec fn -> E0221
    assert_error_code(
        r#"
trait Ord {
    spec fn le(a: Self, b: Self) -> prop;
    fn cmp(&self, other: &Self) -> i32;
}
impl Ord for u64 {
    fn cmp(&self, other: &Self) -> i32 { 0i32 }
}
"#,
        "E0221",
    );

    // Unknown method in impl -> E0222
    assert_error_code(
        r#"
trait T { fn a(&self) -> u64; }
impl T for u64 {
    fn a(&self) -> u64 { *self }
    fn extra(&self) -> u64 { 0u64 }
}
"#,
        "E0222",
    );

    // Unknown law proof theorem in impl -> E0222
    assert_error_code(
        r#"
trait T { fn a(&self) -> u64; }
impl T for u64 {
    fn a(&self) -> u64 { *self }
    theorem bogus_law(x: Self) ensures true {}
}
"#,
        "E0222",
    );

    // `sealed fn` in trait implemented as unsealed `fn` -> E0222
    assert_error_code(
        r#"
trait T { sealed fn a(&self) -> u64; }
impl T for u64 { fn a(&self) -> u64 { *self } }
"#,
        "E0222",
    );

    // Positive: unsealed `fn` in trait implemented as stronger `sealed fn` is allowed!
    assert_ok(
        r#"
trait T { fn a(&self) -> u64; }
impl T for u64 { sealed fn a(&self) -> u64 { *self } }
"#,
    );

    // Safe trait `fn` implemented as `unsafe fn` -> E0222
    assert_error_code(
        r#"
trait T { fn a(&self) -> u64; }
impl T for u64 { unsafe fn a(&self) -> u64 { *self } }
"#,
        "E0222",
    );

    // Positive: `unsafe fn` in trait implemented as safe `fn` is allowed!
    assert_ok(
        r#"
trait T { unsafe fn a(&self) -> u64; }
impl T for u64 { fn a(&self) -> u64 { *self } }
"#,
    );

    // Receiver mismatch (`&self` vs `self`) -> E0222
    assert_error_code(
        r#"
trait T { fn a(&self) -> u64; }
impl T for u64 { fn a(self) -> u64 { self } }
"#,
        "E0222",
    );

    // Return type mismatch -> E0222
    assert_error_code(
        r#"
trait T { fn a(&self) -> u64; }
impl T for u64 { fn a(&self) -> u32 { 0u32 } }
"#,
        "E0222",
    );

    // `requires` forbidden on trait-impl method -> E0222
    assert_error_code(
        r#"
trait T { fn a(&self, x: u64) -> u64; }
impl T for u64 {
    fn a(&self, x: u64) -> u64
        requires x@ > 0
    { x }
}
"#,
        "E0222",
    );

    // Positive: extra `ensures` on trait-impl method IS allowed!
    assert_ok(
        r#"
trait T { fn a(&self, x: u64) -> u64; }
impl T for u64 {
    fn a(&self, x: u64) -> u64
        ensures result == x
    { x }
}
"#,
    );

    // Generic params on trait decl -> E0222
    assert_error_code("trait Bad<T> { fn f(&self) -> T; }", "E0222");

    // Generic params on trait method -> E0222
    assert_error_code("trait Bad { fn f<U>(&self, x: U) -> U; }", "E0222");

    // `requires`/`ensures` on trait `spec fn` -> E0222
    assert_error_code(
        "trait Bad { spec fn f(x: Self) -> prop requires true; }",
        "E0222",
    );
}

#[test]
fn traits_ambiguity_e0223_bounds_e0405_copy_e0401_and_privacy_e0210() {
    // Ambiguous method call `x.foo()` on `T: A + B` -> E0223
    assert_error_code(
        r#"
trait A { fn foo(&self) -> u64; }
trait B { fn foo(&self) -> u64; }
fn bad<T: A + B>(x: &T) -> u64 {
    x.foo()
}
"#,
        "E0223",
    );

    // Ambiguous type-param path `T::foo(x)` on `T: A + B` -> E0223
    assert_error_code(
        r#"
trait A { fn foo(&self) -> u64; }
trait B { fn foo(&self) -> u64; }
fn bad<T: A + B>(x: &T) -> u64 {
    T::foo(x)
}
"#,
        "E0223",
    );

    // Ambiguous method call on concrete type implementing two in-scope traits -> E0223
    assert_error_code(
        r#"
trait A { fn foo(&self) -> u64; }
trait B { fn foo(&self) -> u64; }
impl A for u64 { fn foo(&self) -> u64 { 1u64 } }
impl B for u64 { fn foo(&self) -> u64 { 2u64 } }
fn bad(x: u64) -> u64 { x.foo() }
"#,
        "E0223",
    );

    // Disambiguation via qualified trait path `A::foo(&x)` + `B::foo(&x)` succeeds!
    assert_ok(
        r#"
trait A { fn foo(&self) -> u64; }
trait B { fn foo(&self) -> u64; }
impl A for u64 { fn foo(&self) -> u64 { 1u64 } }
impl B for u64 { fn foo(&self) -> u64 { 2u64 } }
fn ok<T: A + B>(x: &T, y: u64) -> u64 {
    A::foo(x) + B::foo(x) + A::foo(&y) + B::foo(&y)
}
"#,
    );

    // Unsatisfied trait bound on generic fn call -> E0405
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
struct Plain { v: u64 }
fn need_ord<T: Ord>(a: &T, b: &T) -> i32 { a.cmp(b) }
fn bad(a: Plain, b: Plain) -> i32 { need_ord(&a, &b) }
"#,
        "E0405",
    );

    // Unsatisfied trait bound on qualified trait call `Ord::cmp(&a, &b)` -> E0405
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
struct Plain { v: u64 }
fn bad(a: Plain, b: Plain) -> i32 { Ord::cmp(&a, &b) }
"#,
        "E0405",
    );

    // Unsatisfied trait bound on generic struct type position -> E0405
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
struct OrdBox<T: Ord> { inner: T }
struct Plain { v: u64 }
fn bad(b: OrdBox<Plain>) -> u64 { b.inner.v }
"#,
        "E0405",
    );

    // Unsatisfied trait bound on generic struct field -> E0405
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
struct OrdBox<T: Ord> { inner: T }
struct Plain { v: u64 }
struct Holder { b: OrdBox<Plain> }
"#,
        "E0405",
    );

    // Combined `T: Ord + Copy` rejects non-Copy type that DOES impl `Ord` with E0401!
    assert_error_code(
        r#"
trait Ord { fn cmp(&self, other: &Self) -> i32; }
struct NonCopyOrd { v: u64 }
impl Ord for NonCopyOrd { fn cmp(&self, other: &Self) -> i32 { 0i32 } }
fn dup_cmp<T: Ord + Copy>(x: T) -> (T, T) { (x, x) }
fn bad(x: NonCopyOrd) -> (NonCopyOrd, NonCopyOrd) { dup_cmp(x) }
"#,
        "E0401",
    );

    // Private trait bound from outside module -> E0210
    assert_error_code(
        r#"
mod hidden {
    trait Secret { fn f(&self) -> u64; }
}
fn bad<T: hidden::Secret>(x: &T) -> u64 { x.f() }
"#,
        "E0210",
    );

    // Modal segregation on trait methods: calling `spec fn` from `Exec` -> E0305
    assert_error_code(
        r#"
trait Ord { spec fn le(a: Self, b: Self) -> prop; }
impl Ord for u64 { spec fn le(a: Self, b: Self) -> prop { a@ <= b@ } }
fn bad(a: u64, b: u64) -> prop { Ord::le(a, b) }
"#,
        "E0305",
    );
}

#[test]
fn traits_recursion_cycles_e0308_and_regular_generic_impl_termination() {
    // Mutual recursion cycle through parametric trait call without `decreases` -> E0308
    assert_error_code(
        r#"
trait Step {
    sealed fn step(&self, n: u64) -> u64;
}
sealed fn dispatch<T: Step>(x: &T, n: u64) -> u64 {
    if n == 0u64 { 0u64 } else { x.step(n - 1u64) }
}
struct Counter { v: u64 }
impl Step for Counter {
    sealed fn step(&self, n: u64) -> u64 {
        dispatch(self, n)
    }
}
"#,
        "E0308",
    );

    // Same mutual recursion WITH `decreases` on both -> OK!
    assert_ok(
        r#"
trait Step {
    sealed fn step(&self, n: u64) -> u64;
}
sealed fn dispatch<T: Step>(x: &T, n: u64) -> u64
    decreases n@
{
    if n == 0u64 { 0u64 } else { x.step(n - 1u64) }
}
struct Counter { v: u64 }
impl Step for Counter {
    sealed fn step(&self, n: u64) -> u64
        decreases n@
    {
        if n == 0u64 { self.v } else { dispatch(self, n - 1u64) }
    }
}
"#,
    );

    // Regular self-recursion inside generic `impl<T: Step> Step for Wrapper<T>` WITH `decreases` -> OK!
    assert_ok(
        r#"
trait Step {
    sealed fn step(&self, n: u64) -> u64;
}
struct Wrapper<T> { inner: T }
impl<T: Step> Step for Wrapper<T> {
    sealed fn step(&self, n: u64) -> u64
        decreases n@
    {
        if n == 0u64 { 0u64 } else { self.step(n - 1u64) }
    }
}
"#,
    );

    // Type-increasing mutual cycle (`Counter::step` constructs `Wrapper<Counter>` and calls `step`,
    // which delegates back to `T::step`) without `decreases` -> E0308!
    assert_error_code(
        r#"
trait Step {
    sealed fn step(&self, n: u64) -> u64;
}
#[copy]
struct Counter { v: u64 }
#[copy]
struct Wrapper<T> { inner: T }
impl<T: Step> Step for Wrapper<T> {
    sealed fn step(&self, n: u64) -> u64 {
        self.inner.step(n)
    }
}
impl Step for Counter {
    sealed fn step(&self, n: u64) -> u64 {
        let w = Wrapper { inner: *self };
        w.step(n)
    }
}
"#,
        "E0308",
    );
}

#[test]
fn extern_c_ffi_positive_contracts_visibility_and_sealed_unsafe() {
    let (sema, interner) = assert_ok(
        r#"
mod ffi {
    extern "C" {
        pub fn write(fd: i32, buf: *const u8, count: usize) -> isize
            requires fd@ >= 0
            ensures result@ <= count@;

        pub fn bump<'a>(p: &'a mut u64) -> u64
            ensures (*p)@ == old(*p)@ + 1 && result == *p;
    }
}

mod dup_ok {
    extern "C" {
        pub fn write(f: i32, ptr: *const u8, n: usize) -> isize;
    }
}

use ffi::write;

sealed fn log_bytes(buf: &[u8]) -> isize {
    unsafe { write(1i32, buf.as_ptr(), buf.len()) }
}

unsafe fn raw_caller(buf: &[u8], x: &mut u64) -> (isize, u64) {
    let n = write(1i32, buf.as_ptr(), buf.len());
    let v = ffi::bump(x);
    (n, v)
}
"#,
    );
    assert_eq!(sema.symbols.extern_fns.len(), 3);
    assert_eq!(sema.symbols.fns.len(), 2);
    assert_eq!(interner.resolve(sema.symbols.extern_fns[0].name), "write");
    assert_eq!(sema.symbols.extern_fns[0].abi, "C");
    assert!(
        sema.expr_defs
            .values()
            .any(|d| matches!(d, DefId::ExternFn(_))),
        "expected DefId::ExternFn recorded in expr_defs"
    );
}

#[test]
fn extern_c_ffi_diagnostics_e0406_e0305_e0225_e0204_e0205_e0210_e0309() {
    // Calling `extern "C"` outside `unsafe` -> E0406
    assert_error_code(
        r#"
extern "C" { fn foo(x: u32) -> u32; }
fn bad() -> u32 { foo(1u32) }
"#,
        "E0406",
    );

    // Calling `extern "C"` inside `Spec` -> E0305
    assert_error_code(
        r#"
extern "C" { fn foo(x: u32) -> u32; }
spec fn bad(x: u32) -> u32 { foo(x) }
"#,
        "E0305",
    );

    // Calling `extern "C"` inside `Proof` -> E0305
    assert_error_code(
        r#"
extern "C" { fn foo(x: u32) -> u32; }
theorem bad(x: u32) ensures true { let _ = foo(x); }
"#,
        "E0305",
    );

    // Non-"C" ABI -> E0225
    assert_error_code(r#"extern "Rust" { fn foo(x: u32) -> u32; }"#, "E0225");

    // Generic type param on extern fn -> E0225
    assert_error_code(r#"extern "C" { fn foo<T>(x: T) -> T; }"#, "E0225");

    // Const generic param on extern fn -> E0225
    assert_error_code(
        r#"extern "C" { fn foo<const N: usize>(x: [u8; N]); }"#,
        "E0225",
    );

    // Ghost param on extern fn -> E0225
    assert_error_code(r#"extern "C" { fn foo(ghost n: int); }"#, "E0225");

    // Spec-only param/return type -> E0204
    assert_error_code(r#"extern "C" { fn foo(x: int) -> u32; }"#, "E0204");
    assert_error_code(r#"extern "C" { fn foo(x: u32) -> seq<int>; }"#, "E0204");

    // `&mut` return type -> E0205
    assert_error_code(
        r#"extern "C" { fn foo<'a>(x: &'a mut u32) -> &'a mut u32; }"#,
        "E0205",
    );

    // Fat slice `&[T]`, `&mut [T]`, `&str` -> E0225
    assert_error_code(r#"extern "C" { fn foo(xs: &[u8]); }"#, "E0225");
    assert_error_code(r#"extern "C" { fn foo(xs: &mut [u8]); }"#, "E0225");
    assert_error_code(r#"extern "C" { fn foo(s: &str); }"#, "E0225");
    assert_error_code(r#"extern "C" { fn foo() -> &[u8]; }"#, "E0225");

    // Conflicting cross-module `extern "C"` signatures -> E0225
    assert_error_code(
        r#"
mod a { extern "C" { pub fn c_fn(x: u32) -> i32; } }
mod b { extern "C" { pub fn c_fn(x: u64) -> i32; } }
"#,
        "E0225",
    );

    // Private `extern "C"` fn visibility -> E0210
    assert_error_code(
        r#"
mod hidden { extern "C" { fn secret() -> i32; } }
unsafe fn bad() -> i32 { hidden::secret() }
"#,
        "E0210",
    );

    // `decreases` on `extern "C"` fn -> E0309
    assert_error_code(
        r#"extern "C" { fn foo(n: u64) -> u64 decreases n@; }"#,
        "E0309",
    );

    // `old(...)` in `requires` of `extern "C"` fn -> E0306
    assert_error_code(
        r#"extern "C" { fn foo(x: &mut u64) requires old(*x)@ > 0; }"#,
        "E0306",
    );
}

#[test]
fn byte_string_lit_fixed_array_type_unsizing_and_const_inference() {
    let (sema, _) = assert_ok(
        r#"
fn take_exact(s: &[u8; 6]) -> u8 { s[0usize] }
fn take_slice(s: &[u8]) -> usize { s.len() }
fn infer_len<const N: usize>(s: &[u8; N]) -> usize { N }

fn test_all() -> (u8, usize, usize, usize, usize) {
    let exact: &[u8; 6] = b"hello\n";
    let coerced: &[u8] = b"hello\n";
    let a = take_exact(b"hello\n");
    let b = take_slice(b"hello\n");
    let c = infer_len(b"hello\n");
    let d = infer_len(b"\x00\xFF");
    let e = infer_len(b"");
    let _ = (exact, coerced);
    (a, b, c, d, e)
}
"#,
    );
    // Verify const generic inference captured `N = 6`, `N = 2`, `N = 0`.
    let inferred_consts: Vec<u64> = sema
        .expr_const_args
        .values()
        .filter_map(|v| v.first().and_then(|c| c.as_u64()))
        .collect();
    assert!(
        inferred_consts.contains(&6),
        "expected N=6 inferred: {inferred_consts:?}"
    );
    assert!(
        inferred_consts.contains(&2),
        "expected N=2 inferred: {inferred_consts:?}"
    );
    assert!(
        inferred_consts.contains(&0),
        "expected N=0 inferred: {inferred_consts:?}"
    );

    // Wrong fixed length must fail with E0310.
    assert_error_code(r#"fn bad() { let _x: &[u8; 5] = b"hello\n"; }"#, "E0310");
}

#[test]
fn pointer_methods_as_ptr_as_mut_ptr_and_ptr_add() {
    // Safe `.as_ptr()` and `.as_mut_ptr()` without `unsafe`; `ptr.add()` inside `unsafe`.
    assert_ok(
        r#"
fn test_ptrs(
    sl: &[u8],
    msl: &mut [u8],
    arr_ref: &[u32; 4],
    marr_ref: &mut [u32; 4],
    s: &str,
) -> (*const u8, *const u8, *const u32, *const u32, *const u8, *const u8, *mut u8, *mut u32, *mut u16) {
    let arr: [u8; 3] = [1u8, 2u8, 3u8];
    let mut marr: [u16; 2] = [10u16, 20u16];
    let p1: *const u8 = sl.as_ptr();
    let p2: *const u8 = msl.as_ptr();
    let p3: *const u32 = arr_ref.as_ptr();
    let p4: *const u32 = marr_ref.as_ptr();
    let p5: *const u8 = arr.as_ptr();
    let p6: *const u8 = s.as_ptr();
    let p7: *const u8 = b"hi\n".as_ptr();
    let m1: *mut u8 = msl.as_mut_ptr();
    let m2: *mut u32 = marr_ref.as_mut_ptr();
    let m3: *mut u16 = marr.as_mut_ptr();
    let _ = unsafe { (p1.add(1usize), m1.add(2usize), p7.add(0usize)) };
    (p1, p2, p3, p4, p5, p6, m1, m2, m3)
}
"#,
    );

    // Immutable `.as_mut_ptr()` -> E0402
    assert_error_code(
        r#"fn bad(sl: &[u8]) -> *mut u8 { sl.as_mut_ptr() }"#,
        "E0402",
    );
    assert_error_code(
        r#"fn bad(ar: &[u8; 4]) -> *mut u8 { ar.as_mut_ptr() }"#,
        "E0402",
    );
    assert_error_code(
        r#"fn bad() -> *mut u8 { let a: [u8; 2] = [0u8, 1u8]; a.as_mut_ptr() }"#,
        "E0402",
    );

    // `ptr.add()` without `unsafe` -> E0406
    assert_error_code(
        r#"fn bad(p: *const u8) -> *const u8 { p.add(1usize) }"#,
        "E0406",
    );

    // `.as_ptr()` / `.as_mut_ptr()` / `ptr.add()` in Spec -> E0303
    assert_error_code(
        r#"spec fn bad(xs: &[u8]) -> *const u8 { xs.as_ptr() }"#,
        "E0303",
    );
    assert_error_code(
        r#"spec fn bad(p: *const u8) -> *const u8 { p.add(1usize) }"#,
        "E0303",
    );

    // `ptr.add()` with non-usize offset -> E0310
    assert_error_code(
        r#"unsafe fn bad(p: *const u8) -> *const u8 { p.add(1u32) }"#,
        "E0310",
    );
}

#[test]
fn raw_pointer_casts_and_spec_deref_restrictions() {
    // Allowed raw pointer casts in Exec (safe without unsafe).
    assert_ok(
        r#"
fn test_casts(x: &u64, mx: &mut u64) -> (usize, isize, *const u8, *mut u8) {
    let p1: *const u64 = x as *const u64;
    let p2: *const u64 = mx as *const u64;
    let p3: *mut u64 = mx as *mut u64;
    let addr_u: usize = p1 as usize;
    let addr_i: isize = p3 as isize;
    let from_u: *const u8 = addr_u as *const u8;
    let from_i: *mut u8 = addr_i as *mut u8;
    let retyped: *const u8 = p2 as *const u8;
    let _ = (retyped, 0usize as *const u8, 0 as *mut u8);
    (addr_u, addr_i, from_u, from_i)
}
"#,
    );

    // Immutable `&T as *mut T` -> E0310
    assert_error_code(r#"fn bad(x: &u64) -> *mut u64 { x as *mut u64 }"#, "E0310");

    // Mismatched pointee `&u32 as *const u64` -> E0310
    assert_error_code(
        r#"fn bad(x: &u32) -> *const u64 { x as *const u64 }"#,
        "E0310",
    );

    // Unsized pointee `&[u8] as *const [u8]` and `&str as *const str` -> E0310
    assert_error_code(
        r#"fn bad(xs: &[u8]) -> *const [u8] { xs as *const [u8] }"#,
        "E0310",
    );
    assert_error_code(
        r#"fn bad(s: &str) -> *const str { s as *const str }"#,
        "E0310",
    );

    // Non-pointer-sized integer casts (`u64 <-> *const u8`) -> E0310
    assert_error_code(r#"fn bad(n: u64) -> *const u8 { n as *const u8 }"#, "E0310");
    assert_error_code(r#"fn bad(p: *const u8) -> u64 { p as u64 }"#, "E0310");

    // Raw pointer casts in Spec / Proof -> E0303
    assert_error_code(
        r#"spec fn bad(p: *const u8) -> usize { p as usize }"#,
        "E0303",
    );
    assert_error_code(
        r#"spec fn bad(x: &u64) -> *const u64 { x as *const u64 }"#,
        "E0303",
    );
    assert_error_code(
        r#"theorem bad(p: *const u8) ensures true { let _ = p as *const u32; }"#,
        "E0303",
    );

    // Dereferencing raw pointer in Spec / Proof -> E0303
    assert_error_code(r#"spec fn bad(p: *const u64) -> u64 { *p }"#, "E0303");
    assert_error_code(
        r#"theorem bad(p: *const u64) ensures (*p)@ >= 0 {}"#,
        "E0303",
    );
}
