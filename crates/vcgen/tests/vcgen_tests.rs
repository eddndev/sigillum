use diagnostics::{ColorMode, DiagnosticBag, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use parser::parse_source;
use sema::{PtrWidth, analyze_program};
use vcgen::{
    DischargeReport, DischargeSummary, UnitStatus, VcKind, VerifyOptions, discharge_with_lean,
    discharge_with_lean_options, generate_vcs,
};

fn verify(src: &str) -> (DischargeSummary, DiagnosticBag, SourceMap) {
    let mut sm = SourceMap::new();
    let file = sm.add_file("test.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema failed before vcgen:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    let vcs = generate_vcs(&program, &sema, src, &interner, PtrWidth::W64);
    let summary = discharge_with_lean(&vcs, &mut diags).expect("lean invocation failed");
    (summary, diags, sm)
}

#[test]
fn lean_proves_safe_checked_add_and_postcondition() {
    let src = r#"
sealed fn safe_add(a: u64, b: u64) -> u64
    requires a@ <= 1000
    requires b@ <= 1000
    ensures result@ == a@ + b@
{
    a + b
}
"#;
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert!(summary.total_vcs >= 2);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert_eq!(summary.failed_vcs, 0);
}

#[test]
fn lean_rejects_unproved_u64_overflow_with_e0500() {
    let src = r#"
fn buggy_add(a: u64, b: u64) -> u64 {
    a + b
}
"#;
    let (summary, diags, _) = verify(src);
    assert!(summary.failed_vcs >= 1);
    assert!(diags.iter().any(|d| d.code.as_deref() == Some("E0500")));
}

#[test]
fn lean_proves_safe_slice_index_and_rejects_unchecked_oob() {
    let ok_src = r#"
sealed fn get_sealed<'a>(xs: &'a [u64], i: usize) -> u64
    requires i@ < xs@.len()
{
    xs[i]
}
"#;
    let (summary, diags, sm) = verify(ok_src);
    assert!(
        !diags.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert!(summary.proved_vcs >= 1);

    let bad_src = r#"
fn get_buggy<'a>(xs: &'a [u64], i: usize) -> u64 {
    xs[i]
}
"#;
    let (bad_summary, bad_diags, _) = verify(bad_src);
    assert_eq!(bad_summary.failed_vcs, 1);
    assert!(bad_diags.iter().any(|d| d.code.as_deref() == Some("E0500")));
}

#[test]
fn lean_proves_verified_counting_loop_and_zero_prefix_bounds() {
    let src = r#"
pub sealed fn zero_prefix<'a>(buf: &'a mut [u8], n: usize)
    requires n@ <= buf@.len()
{
    let mut i: usize = 0usize;
    while i < n
        invariant 0 <= i@ && i@ <= n@
        decreases n@ - i@
    {
        proof { assert i@ < buf@.len(); }
        buf[i] = 0x00_u8;
        i += 1usize;
    }
}
"#;
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert!(summary.total_vcs >= 6);
    assert_eq!(summary.failed_vcs, 0);
}

#[test]
fn lean_proves_saturating_accum_contract() {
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
"#;
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert!(summary.total_vcs >= 4);
    assert_eq!(summary.failed_vcs, 0);
}

#[test]
fn call_violating_requires_fails_with_e0500() {
    let bad_src = r#"
sealed fn bounded(x: u64) -> u64
    requires x@ <= 10
    ensures result@ == x@ + 1
{
    x + 1u64
}

fn bad_caller() -> u64 {
    bounded(50u64)
}
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("bad_call.sgl", bad_src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, bad_src, &mut interner);
    let sema = analyze_program(&program, bad_src, &interner, &mut diags);
    assert!(!diags.has_errors());
    let vcs = generate_vcs(&program, &sema, bad_src, &interner, PtrWidth::W64);
    assert!(
        vcs.iter().any(|v| v.kind == VcKind::CallPrecondition),
        "expected a CallPrecondition VC to be emitted"
    );
    let summary = discharge_with_lean(&vcs, &mut diags).expect("lean invocation failed");
    assert_eq!(summary.failed_vcs, 1);
    assert!(diags.iter().any(|d| d.code.as_deref() == Some("E0500")));

    let ok_src = r#"
sealed fn bounded(x: u64) -> u64
    requires x@ <= 10
    ensures result@ == x@ + 1
{
    x + 1u64
}

fn good_caller() -> u64
    ensures result@ == 6
{
    bounded(5u64)
}
"#;
    let (ok_summary, ok_diags, ok_sm) = verify(ok_src);
    assert!(
        !ok_diags.has_errors(),
        "{}",
        DiagnosticRenderer::new(&ok_sm, ColorMode::Never).render_all(ok_diags.as_slice())
    );
    assert_eq!(ok_summary.failed_vcs, 0);
}

#[test]
fn call_saturating_accum_proves_requires_and_propagates_ensures() {
    let ok_src = r#"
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

sealed fn caller_ok() -> u64
    ensures result@ == 42
{
    let mut total: u64 = 10u64;
    saturating_accum(&mut total, 15u64, 100u64);
    assert total@ == 25;
    saturating_accum(&mut total, 90u64, 42u64);
    assert total@ == 42;
    total
}
"#;
    let (summary, diags, sm) = verify(ok_src);
    assert!(
        !diags.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert!(summary.proved_vcs >= 9);

    // Second call violates `requires (*acc)@ <= cap@` because `total` is now 25 > 20!
    let bad_src = r#"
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

fn caller_violates_second_precond() {
    let mut total: u64 = 10u64;
    saturating_accum(&mut total, 15u64, 100u64);
    saturating_accum(&mut total, 5u64, 20u64);
}
"#;
    let (bad_summary, bad_diags, _) = verify(bad_src);
    assert_eq!(bad_summary.failed_vcs, 1);
    assert!(bad_diags.iter().any(|d| d.code.as_deref() == Some("E0500")));
}

#[test]
fn call_mut_arg_is_havocked_when_callee_has_no_ensures() {
    let bad_src = r#"
fn clobber(x: &mut u64) {
    *x = 999u64;
}

fn caller() {
    let mut v: u64 = 10u64;
    clobber(&mut v);
    assert v@ == 10;
}
"#;
    let (summary, diags, _) = verify(bad_src);
    assert_eq!(summary.failed_vcs, 1);
    assert!(diags.iter().any(|d| d.code.as_deref() == Some("E0500")));
}

#[test]
fn call_return_value_propagates_ensures_to_subsequent_calls_and_asserts() {
    let ok_src = r#"
sealed fn inc(x: u64) -> u64
    requires x@ < 100
    ensures result@ == x@ + 1
{
    x + 1u64
}

sealed fn chain() -> u64
    ensures result@ == 12
{
    let a: u64 = inc(10u64);
    assert a@ == 11;
    inc(a)
}
"#;
    let (summary, diags, sm) = verify(ok_src);
    assert!(
        !diags.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);

    let bad_src = r#"
sealed fn inc(x: u64) -> u64
    requires x@ < 100
    ensures result@ == x@ + 1
{
    x + 1u64
}

fn wrong_assert() {
    let a: u64 = inc(10u64);
    assert a@ == 12;
}
"#;
    let (bad_summary, bad_diags, _) = verify(bad_src);
    assert_eq!(bad_summary.failed_vcs, 1);
    assert!(bad_diags.iter().any(|d| d.code.as_deref() == Some("E0500")));
}

#[test]
fn call_with_slice_precondition_enforced() {
    let ok_src = r#"
sealed fn zero_prefix<'a>(buf: &'a mut [u8], n: usize)
    requires n@ <= buf@.len()
{
    let mut i: usize = 0usize;
    while i < n
        invariant 0 <= i@ && i@ <= n@
        decreases n@ - i@
    {
        buf[i] = 0u8;
        i += 1usize;
    }
}

sealed fn caller_ok<'a>(b: &'a mut [u8], m: usize)
    requires m@ <= b@.len()
{
    zero_prefix(b, m);
}
"#;
    let (summary, diags, sm) = verify(ok_src);
    assert!(
        !diags.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);

    let bad_src = r#"
sealed fn zero_prefix<'a>(buf: &'a mut [u8], n: usize)
    requires n@ <= buf@.len()
{
    let mut i: usize = 0usize;
    while i < n
        invariant 0 <= i@ && i@ <= n@
        decreases n@ - i@
    {
        buf[i] = 0u8;
        i += 1usize;
    }
}

fn caller_bad<'a>(b: &'a mut [u8], m: usize) {
    zero_prefix(b, m);
}
"#;
    let (bad_summary, bad_diags, _) = verify(bad_src);
    assert_eq!(bad_summary.failed_vcs, 1);
    assert!(bad_diags.iter().any(|d| d.code.as_deref() == Some("E0500")));
}

#[test]
fn call_mut_inside_while_loop_havocs_variable() {
    let ok_src = r#"
sealed fn saturating_accum(acc: &mut u64, delta: u64, cap: u64)
    requires (*acc)@ <= cap@
    ensures (*acc)@ <= cap@
{
    if delta <= cap - *acc {
        *acc = *acc + delta;
    } else {
        *acc = cap;
    }
}

sealed fn loop_accum() -> u64
    ensures result@ <= 100
{
    let mut total: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < 10u64
        invariant 0 <= i@ && i@ <= 10
        invariant total@ <= 100
        decreases 10 - i@
    {
        saturating_accum(&mut total, 5u64, 100u64);
        i += 1u64;
    }
    total
}
"#;
    let (summary, diags, sm) = verify(ok_src);
    assert!(
        !diags.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);

    // Without `invariant total@ <= 100`, `total` is havocked at loop head so the precondition fails.
    let bad_src = r#"
sealed fn saturating_accum(acc: &mut u64, delta: u64, cap: u64)
    requires (*acc)@ <= cap@
    ensures (*acc)@ <= cap@
{
    if delta <= cap - *acc {
        *acc = *acc + delta;
    } else {
        *acc = cap;
    }
}

fn loop_missing_inv() {
    let mut total: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < 10u64
        invariant 0 <= i@ && i@ <= 10
        decreases 10 - i@
    {
        saturating_accum(&mut total, 5u64, 100u64);
        i += 1u64;
    }
}
"#;
    let (bad_summary, bad_diags, _) = verify(bad_src);
    assert_eq!(bad_summary.failed_vcs, 1);
    assert!(bad_diags.iter().any(|d| d.code.as_deref() == Some("E0500")));
}

#[test]
fn signed_i64_overflow_negation_and_div_min_neg_one() {
    // 1. Signed i64 addition overflow rejected.
    let add_overflow = r#"
fn signed_add_bug(a: i64, b: i64) -> i64 {
    a + b
}
"#;
    let (s, d, _) = verify(add_overflow);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 2. Signed i64 negation overflow (-i64::MIN) rejected without guard, proved with guard.
    let neg_bad = r#"
fn neg_bug(x: i64) -> i64 {
    -x
}
"#;
    let (s, d, _) = verify(neg_bad);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    let neg_ok = r#"
sealed fn neg_safe(x: i64) -> i64
    requires x@ > -9223372036854775808
    ensures result@ == -x@
{
    -x
}
"#;
    let (s, d, sm) = verify(neg_ok);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);

    // 3. Signed i64 division by zero rejected.
    let div_zero = r#"
fn div_zero_bug(a: i64, b: i64) -> i64 {
    a / b
}
"#;
    let (s, d, _) = verify(div_zero);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 4. Signed i64 division `i64::MIN / -1` rejected even when `b != 0`!
    let div_min_neg1 = r#"
fn div_min_bug(a: i64, b: i64) -> i64
    requires b@ != 0
{
    a / b
}
"#;
    let (s, d, _) = verify(div_min_neg1);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 5. Signed i64 division proved when both `b != 0` and `!(a == MIN && b == -1)`.
    let div_ok = r#"
sealed fn div_safe(a: i64, b: i64) -> i64
    requires b@ != 0
    requires !(a@ == -9223372036854775808 && b@ == -1)
{
    a / b
}
"#;
    let (s, d, sm) = verify(div_ok);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);
}

#[test]
fn compound_assignment_overflow_and_div_checks() {
    // Unbounded `+=` through `&mut` deref MUST be rejected with E0500.
    let deref_add_bad = r#"
fn deref_add_bug(acc: &mut u64, delta: u64) {
    *acc += delta;
}
"#;
    let (s, d, _) = verify(deref_add_bad);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // Bounded `+=`, `-=`, `*=` through `&mut` deref and locals MUST pass.
    let compound_ok = r#"
sealed fn compound_safe(acc: &mut u64, delta: u64)
    requires (*acc)@ >= 5 && (*acc)@ <= 100
    requires delta@ <= 50
    ensures (*acc)@ == (old(*acc)@ + delta@) * 2 - 10
{
    *acc += delta;
    *acc *= 2u64;
    let mut tmp: u64 = *acc;
    tmp -= 10u64;
    *acc = tmp;
}
"#;
    let (s, d, sm) = verify(compound_ok);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);

    // Compound signed division `x /= y` must reject `y == 0` / `MIN / -1`.
    let div_assign_bad = r#"
fn div_assign_bug(a: i64, b: i64) -> i64
    requires b@ != 0
{
    let mut x: i64 = a;
    x /= b;
    x
}
"#;
    let (s, d, _) = verify(div_assign_bad);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn while_loop_guard_safety_checked_for_overflow_and_div_by_zero() {
    let guard_overflow = r#"
fn bad_guard_overflow(a: u64, b: u64) {
    while a + b < 10u64
        invariant true
    {
        break;
    }
}
"#;
    let (s, d, _) = verify(guard_overflow);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    let guard_div = r#"
fn bad_guard_div(a: u64, b: u64) {
    while a / b > 0u64
        invariant true
    {
        break;
    }
}
"#;
    let (s, d, _) = verify(guard_div);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    let guard_safe = r#"
sealed fn safe_guard(n: u64)
    requires n@ <= 1000
{
    let mut i: u64 = 0u64;
    while i + 1u64 <= n
        invariant 0 <= i@ && i@ <= n@
        decreases n@ - i@
    {
        i += 1u64;
    }
}
"#;
    let (s, d, sm) = verify(guard_safe);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);
}

#[test]
fn forall_quantifier_proved_and_false_forall_rejected() {
    let ok_src = r#"
sealed fn bounded_range(n: u64) -> u64
    requires n@ <= 100
    ensures forall(k: int) 0 <= k && k < result@ ==> k < 100
{
    n
}
"#;
    let (s, d, sm) = verify(ok_src);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);

    let bad_src = r#"
fn false_forall(n: u64) -> u64
    requires n@ <= 10
    ensures forall(k: int) 0 <= k && k < result@ ==> k < 5
{
    n
}
"#;
    let (s, d, _) = verify(bad_src);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn untranslatable_spec_rejected_with_e0501_never_silently_skipped() {
    // 1. Untranslatable `assert` using a struct containing an unsupported raw pointer (`*const u64`).
    let bad_struct_assert = r#"
struct RawBox {
    ptr: *const u64,
    len: u64,
}

fn unsupp_struct_assert(p: RawBox) {
    assert p@.len == 0;
}
"#;
    let (s, d, _) = verify(bad_struct_assert);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.has_errors());
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));

    // 2. Untranslatable `ensures` using sub-slicing (`xs@[0..1]`).
    let bad_subslice = r#"
sealed fn unsupp_subslice<'a>(xs: &'a [u64])
    requires xs@.len() >= 2
    ensures xs@[0..1].len() == 1
{
}
"#;
    let (s, d, _) = verify(bad_subslice);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.has_errors());
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));

    // 3. Untranslatable mutually recursive `spec fn`s with `decreases` rejected with E0501.
    let bad_recursive_spec = r#"
spec fn mut_even(n: int) -> bool
    decreases n
{
    if n <= 0 { true } else { mut_odd(n - 1) }
}

spec fn mut_odd(n: int) -> bool
    decreases n
{
    if n <= 0 { false } else { mut_even(n - 1) }
}

sealed fn uses_rec(n: u64) -> u64
    ensures mut_even(result@) || mut_odd(result@)
{
    n
}
"#;
    let (s, d, _) = verify(bad_recursive_spec);
    assert!(s.failed_vcs >= 1);
    assert!(d.has_errors());
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));

    // 4. Untranslatable callee `requires` (using struct with raw pointer) at call site must emit E0501.
    let bad_call_req = r#"
struct RawBoxed {
    ptr: *const u64,
    val: u64,
}

sealed fn needs_boxed(b: RawBoxed)
    requires b@.val == 0
{
}

fn caller_of_boxed(b: RawBoxed) {
    needs_boxed(b);
}
"#;
    let (s, d, _) = verify(bad_call_req);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.has_errors());
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));
}

#[test]
fn live_examples_zero_prefix_binary_search_and_verified_sum_discharge() {
    let zero_prefix_src = include_str!("../../../examples/zero_prefix.sgl");
    let (zp_summary, zp_diags, zp_sm) = verify(zero_prefix_src);
    assert!(
        !zp_diags.has_errors(),
        "examples/zero_prefix.sgl failed:\n{}",
        DiagnosticRenderer::new(&zp_sm, ColorMode::Never).render_all(zp_diags.as_slice())
    );
    assert!(zp_summary.total_vcs >= 8);
    assert_eq!(zp_summary.proved_vcs, zp_summary.total_vcs);
    assert_eq!(zp_summary.failed_vcs, 0);

    let binary_search_src = include_str!("../../../examples/binary_search.sgl");
    let (bs_summary, bs_diags, bs_sm) = verify(binary_search_src);
    assert!(
        !bs_diags.has_errors(),
        "examples/binary_search.sgl failed:\n{}",
        DiagnosticRenderer::new(&bs_sm, ColorMode::Never).render_all(bs_diags.as_slice())
    );
    assert!(bs_summary.total_vcs >= 15);
    assert_eq!(bs_summary.proved_vcs, bs_summary.total_vcs);
    assert_eq!(bs_summary.failed_vcs, 0);

    let verified_sum_src = include_str!("../../../examples/verified_sum.sgl");
    let (vs_summary, vs_diags, vs_sm) = verify(verified_sum_src);
    assert!(
        !vs_diags.has_errors(),
        "examples/verified_sum.sgl failed:\n{}",
        DiagnosticRenderer::new(&vs_sm, ColorMode::Never).render_all(vs_diags.as_slice())
    );
    assert_eq!(vs_summary.failed_vcs, 0);
}

#[test]
fn binary_search_negative_buggy_midpoint_invariant_decreases_and_missing_proof() {
    let base = include_str!("../../../examples/binary_search.sgl");

    // 1. Buggy midpoint `(lo + hi) / 2usize` overflows `usize` -> E0500.
    let buggy_mid = base.replace(
        "let diff: usize = hi - lo;\n        let mid: usize = lo + diff / 2usize;",
        "let mid: usize = (lo + hi) / 2usize;",
    );
    assert_ne!(buggy_mid, base);
    let (s, d, _) = verify(&buggy_mid);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 2. Buggy loop invariant (`lo@ < hi@` instead of `lo@ <= hi@`) -> E0500.
    let buggy_inv = base.replace("invariant lo@ <= hi@", "invariant lo@ < hi@");
    assert_ne!(buggy_inv, base);
    let (s, d, _) = verify(&buggy_inv);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 3. Non-decreasing loop update `lo = mid;` instead of `lo = mid + 1usize;` -> E0500.
    let buggy_dec = base.replace("lo = mid + 1usize;", "lo = mid;");
    assert_ne!(buggy_dec, base);
    let (s, d, _) = verify(&buggy_dec);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 4. Missing `requires is_sorted(xs@)` fails with E0500 (both lemma call precondition and invariant).
    let no_sorted_req = base.replace("requires is_sorted(xs@)", "");
    assert_ne!(no_sorted_req, base);
    let (s, d, _) = verify(&no_sorted_req);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 5. Missing `proof { lemma_sorted_prefix_lt(...); }` when `requires is_sorted(xs@)` is also
    //    omitted (or when a lemma is genuinely needed) fails with E0500.
    let no_lemma_no_sorted = base
        .replace("requires is_sorted(xs@)", "")
        .replace("proof { lemma_sorted_prefix_lt(xs@, mid@, key@); }", "");
    let (s, d, _) = verify(&no_lemma_no_sorted);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 6. Missing `proof { lemma_needed(...); }` for a lemma that cannot be proved without calling it -> E0500.
    let missing_proof_lemma = r#"
spec fn special(s: seq<int>, k: int) -> prop {
    s[k] == 77
}

axiom ax_special(s: seq<int>, k: int)
    requires 0 <= k && k < s.len()
    ensures special(s, k);

theorem lemma_special(s: seq<int>, k: int)
    requires 0 <= k && k < s.len()
    ensures special(s, k)
{
    ax_special(s, k);
}

sealed fn caller_with_lemma<'a>(xs: &'a [u64], k: usize)
    requires k@ < xs@.len()
    ensures special(xs@, k@)
{
    proof { lemma_special(xs@, k@); }
}

fn caller_missing_lemma<'a>(xs: &'a [u64], k: usize)
    requires k@ < xs@.len()
    ensures special(xs@, k@)
{
}
"#;
    let (s, d, _) = verify(missing_proof_lemma);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn buggy_zero_prefix_fails_with_e0500() {
    let base = include_str!("../../../examples/zero_prefix.sgl");

    // Writing 0x01 instead of 0x00 violates invariant & postcondition -> E0500.
    let wrong_val = base.replace("buf[i] = 0x00_u8;", "buf[i] = 0x01_u8;");
    assert_ne!(wrong_val, base);
    let (s, d, _) = verify(&wrong_val);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // Off-by-one loop leaving `buf[n - 1]` unzeroed violates postcondition -> E0500.
    let off_by_one = r#"
pub sealed fn zero_prefix_bug<'a>(buf: &'a mut [u8], n: usize)
    requires n@ <= buf@.len()
    requires n@ > 0
    ensures forall(k: int) 0 <= k && k < n@ ==> buf@[k] == 0
{
    let mut i: usize = 0usize;
    while i + 1usize < n
        invariant 0 <= i@ && i@ < n@
        invariant forall(k: int) 0 <= k && k < i@ ==> buf@[k] == 0
        decreases n@ - i@
    {
        buf[i] = 0x00_u8;
        i += 1usize;
    }
}
"#;
    let (s, d, _) = verify(off_by_one);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn false_theorem_rejected_with_e0500_and_cyclic_theorem_rejected_with_e0501() {
    let false_thm = r#"
theorem bad_lemma(x: int)
    requires x >= 0
    ensures x > 10
{
}
"#;
    let (s, d, _) = verify(false_thm);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // Self-recursive theorem must fail with E0501 (anti-circularity).
    let self_cyclic = r#"
theorem self_cycle(x: int)
    ensures x == 0
{
    self_cycle(x);
}
"#;
    let (s, d, _) = verify(self_cyclic);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));

    // Mutually cyclic / forward theorem call must fail with E0501.
    let mutual_cyclic = r#"
theorem thm_a(x: int)
    ensures x == 0
{
    thm_b(x);
}

theorem thm_b(x: int)
    ensures x == 0
{
    thm_a(x);
}
"#;
    let (s, d, _) = verify(mutual_cyclic);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));

    // Acyclic lemma chain (earlier theorem called by later theorem) must succeed!
    let acyclic_ok = r#"
theorem step1(x: int)
    requires x > 5
    ensures x > 0
{
}

theorem step2(x: int)
    requires x > 5
    ensures x + 1 > 1
{
    step1(x);
}
"#;
    let (s, d, sm) = verify(acyclic_ok);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);
}

#[test]
fn axiom_precondition_enforced_and_postcondition_propagated() {
    let ok_src = r#"
spec fn magic(x: int) -> prop {
    x == 42
}

axiom ax_magic(x: int)
    requires x > 100
    ensures magic(x);

sealed fn use_ax_ok(x: u64)
    requires x@ > 100
    ensures magic(x@)
{
    proof { ax_magic(x@); }
}
"#;
    let (s, d, sm) = verify(ok_src);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);

    // Calling axiom without satisfying its `requires` must fail with E0500.
    let bad_req = r#"
spec fn magic(x: int) -> prop {
    x == 42
}

axiom ax_magic(x: int)
    requires x > 100
    ensures magic(x);

fn use_ax_bad(x: u64) {
    proof { ax_magic(x@); }
}
"#;
    let (s, d, _) = verify(bad_req);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // Omitting `proof { ax_magic(x@); }` must fail with E0500 (axiom is never silently applied).
    let omitted_proof = r#"
spec fn magic(x: int) -> prop {
    x == 42
}

axiom ax_magic(x: int)
    requires x > 100
    ensures magic(x);

fn use_ax_omitted(x: u64)
    requires x@ > 100
    ensures magic(x@)
{
}
"#;
    let (s, d, _) = verify(omitted_proof);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // Untranslatable axiom (parameter struct contains unsupported `*const u64`) must fail with E0501.
    let bad_ax = r#"
struct RawS {
    ptr: *const u64,
    x: u64,
}

axiom ax_bad(s: RawS)
    ensures s@.x == 0;
"#;
    let (s, d, _) = verify(bad_ax);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));
}

#[test]
fn slice_call_framing_propagates_zero_prefix_and_havocs_unannotated_clobber() {
    // 1. `zero_prefix` propagates `b@[0] == 0` and preserves length across `&mut [u8]` calls
    //    (both slice params and local fixed-size `[u8; 4]` arrays!).
    let ok_src = r#"
sealed fn zero_prefix<'a>(buf: &'a mut [u8], n: usize)
    requires n@ <= buf@.len()
    ensures forall(k: int) 0 <= k && k < n@ ==> buf@[k] == 0
{
    let mut i: usize = 0usize;
    while i < n
        invariant 0 <= i@ && i@ <= n@
        invariant forall(k: int) 0 <= k && k < i@ ==> buf@[k] == 0
        decreases n@ - i@
    {
        buf[i] = 0u8;
        i += 1usize;
    }
}

sealed fn caller_slice<'a>(b: &'a mut [u8], m: usize)
    requires 0 < m@ && m@ <= b@.len()
    ensures b@[0] == 0
{
    zero_prefix(&mut *b, m);
    assert b@[0] == 0;
}

sealed fn zero_fixed_arr<'a>(buf: &'a mut [u8; 4])
    ensures forall(k: int) 0 <= k && k < 4 ==> buf@[k] == 0
{
    let mut i: usize = 0usize;
    while i < 4usize
        invariant 0 <= i@ && i@ <= 4
        invariant forall(k: int) 0 <= k && k < i@ ==> buf@[k] == 0
        decreases 4 - i@
    {
        buf[i] = 0u8;
        i += 1usize;
    }
}

sealed fn caller_array() -> u8
    ensures result@ == 0
{
    let mut arr: [u8; 4] = [7u8, 7u8, 7u8, 7u8];
    zero_fixed_arr(&mut arr);
    assert arr@[0] == 0;
    arr[0]
}
"#;
    let (s, d, sm) = verify(ok_src);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);

    // 2. Unannotated `clobber_slice` MUST havoc `b`, so `assert b@[0] == 0` fails with E0500!
    let clobber_bad = r#"
fn clobber_slice<'a>(buf: &'a mut [u8]) {
    if buf.len() > 0usize {
        buf[0] = 99u8;
    }
}

fn caller_after_clobber<'a>(b: &'a mut [u8])
    requires b@.len() > 0
    requires b@[0] == 0
{
    clobber_slice(&mut *b);
    assert b@[0] == 0;
}
"#;
    let (s, d, _) = verify(clobber_bad);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn spec_fn_with_let_if_topological_calls_and_array_lit_binary_search() {
    let src = r#"
spec fn clamped_double(x: int, hi: int) -> int {
    let d = double_val(x);
    if d > hi { hi } else { d }
}

spec fn double_val(x: int) -> int {
    x + x
}

spec fn is_sorted(s: seq<int>) -> prop {
    forall(i: int, j: int) 0 <= i && i <= j && j < s.len() ==> s[i] <= s[j]
}

sealed fn check_spec(x: u64) -> u64
    requires x@ <= 20
    ensures result@ == clamped_double(x@, 30)
{
    let d: u64 = x + x;
    if d > 30u64 {
        30u64
    } else {
        d
    }
}

sealed fn sorted_lit_caller() -> (usize, bool)
    ensures result.1 ==> result.0@ < 3
{
    let arr: [u64; 3] = [1u64, 3u64, 5u64];
    assert is_sorted(arr@);
    (1usize, true)
}
"#;
    let (s, d, sm) = verify(src);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);
}

#[test]
fn array_repeat_tuples_and_compound_slice_store() {
    let ok_src = r#"
sealed fn triple_proj(a: u64, b: usize, ok: bool) -> (u64, usize, bool)
    requires a@ <= 100
    ensures result.0@ == a@ + 1
    ensures result.1@ == b@
    ensures result.2 ==> ok
    ensures !result.2 ==> !ok
{
    let t: (u64, usize, bool) = (a + 1u64, b, ok);
    (t.0, t.1, t.2)
}

sealed fn repeat_and_inc() -> u8
    ensures result@ == 6
{
    let mut buf = [5u8; 4];
    assert buf@.len() == 4;
    assert buf@[2] == 5;
    buf[2] += 1u8;
    assert buf@[2] == 6;
    assert buf@[0] == 5;
    buf[2]
}
"#;
    let (s, d, sm) = verify(ok_src);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);

    // Compound slice element overflow (`buf[0] += 1u8` on arbitrary u8) must fail with E0500.
    let bad_compound = r#"
fn slice_elem_overflow<'a>(buf: &'a mut [u8])
    requires buf@.len() > 0
{
    buf[0] += 1u8;
}
"#;
    let (s, d, _) = verify(bad_compound);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn lean_proves_binary_search_enum_and_caller_match_bounds_elimination() {
    let src = r#"
#[copy]
pub enum SearchResult {
    Found(usize),
    NotFound(usize),
}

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

pub sealed fn binary_search_enum<'a>(xs: &'a [u64], key: u64) -> SearchResult
    requires is_sorted(xs@)
    ensures match result {
        SearchResult::Found(idx) => idx@ < xs@.len() && xs@[idx@] == key@,
        SearchResult::NotFound(pos) =>
            pos@ <= xs@.len()
            && (forall(k: int) 0 <= k && k < pos@ ==> xs@[k] < key@)
            && (forall(k: int) pos@ <= k && k < xs@.len() ==> key@ < xs@[k]),
    }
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
            return SearchResult::Found(mid);
        }
    }

    return SearchResult::NotFound(lo);
}

pub sealed fn lookup_or_zero<'a>(xs: &'a [u64], key: u64) -> u64
    requires is_sorted(xs@)
    ensures result@ == 0 || result@ == key@
{
    match binary_search_enum(xs, key) {
        SearchResult::Found(idx) => xs[idx],
        SearchResult::NotFound(_) => 0u64,
    }
}
"#;
    let (s, d, sm) = verify(src);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);
    assert!(s.proved_vcs >= 12);
}

#[test]
fn lean_proves_exec_match_path_sensitive_overflow_div_and_early_return_guard() {
    let src = r#"
#[copy]
pub enum OptU64 {
    None,
    Some(u64),
}

#[copy]
pub enum SearchResult {
    Found(usize),
    NotFound(usize),
}

#[copy]
pub enum ModeTag {
    Fast,
    Safe,
    Audit,
}

spec fn mode_weight(m: ModeTag) -> int {
    match m {
        ModeTag::Fast => 1,
        ModeTag::Safe => 2,
        _ => 3,
    }
}

theorem lemma_mode_weight_pos(m: ModeTag)
    ensures 1 <= mode_weight(m) && mode_weight(m) <= 3
{
    proof {
        match m {
            ModeTag::Fast => { assert mode_weight(m) == 1; }
            ModeTag::Safe => { assert mode_weight(m) == 2; }
            ModeTag::Audit => { assert mode_weight(m) == 3; }
        }
    }
}

sealed fn safe_div_opt(num: u64, denom: OptU64) -> u64
    ensures match denom {
        OptU64::None => result@ == 0,
        OptU64::Some(d) => (d@ == 0 ==> result@ == 0) && (d@ != 0 ==> result@ == num@ / d@),
    }
{
    match denom {
        OptU64::None => 0u64,
        OptU64::Some(0u64) => 0u64,
        OptU64::Some(d) => num / d,
    }
}

sealed fn safe_inc_opt(opt: OptU64) -> u64
    requires match opt {
        OptU64::None => true,
        OptU64::Some(v) => v@ <= 1000,
    }
    ensures match opt {
        OptU64::None => result@ == 0,
        OptU64::Some(v) => result@ == v@ + 1,
    }
{
    match opt {
        OptU64::None => 0u64,
        OptU64::Some(v) => v + 1u64,
    }
}

sealed fn guard_clause_lookup<'a>(xs: &'a [u64], res: SearchResult) -> u64
    requires match res {
        SearchResult::Found(i) => i@ < xs@.len(),
        SearchResult::NotFound(_) => true,
    }
    ensures match res {
        SearchResult::Found(i) => result@ == xs@[i@],
        SearchResult::NotFound(_) => result@ == 0,
    }
{
    let idx: usize = match res {
        SearchResult::Found(i) => i,
        SearchResult::NotFound(_) => {
            return 0u64;
        }
    };
    xs[idx]
}

sealed fn mode_bonus(m: ModeTag, base: u64) -> u64
    requires base@ <= 100
    ensures result@ == base@ + mode_weight(m)
{
    proof { lemma_mode_weight_pos(m); }
    let mut delta: u64 = 0u64;
    match m {
        ModeTag::Fast => { delta = 1u64; }
        ModeTag::Safe => { delta = 2u64; }
        _ => { delta = 3u64; }
    }
    base + delta
}

spec fn classify_int(x: int) -> int {
    match x {
        0 => 10,
        -1 => 20,
        _ => 30,
    }
}

sealed fn exec_int_match(x: i64) -> u64
    ensures result@ == classify_int(x@)
{
    match x {
        0i64 => 10u64,
        -1i64 => 20u64,
        _ => 30u64,
    }
}
"#;
    let (s, d, sm) = verify(src);
    assert!(
        !d.has_errors(),
        "{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert_eq!(s.failed_vcs, 0);
    assert!(s.proved_vcs >= 8);
}

#[test]
fn match_negative_wrong_ensures_on_one_arm_fails_with_e0500() {
    let bad_src = r#"
#[copy]
enum Choice {
    Left(u64),
    Right(u64),
}

sealed fn bad_post(c: Choice) -> u64
    requires match c {
        Choice::Left(x) => x@ <= 100,
        Choice::Right(y) => y@ <= 100,
    }
    ensures result@ >= 10
{
    match c {
        Choice::Left(x) => x + 10u64,
        Choice::Right(y) => y,
    }
}
"#;
    let (s, d, _) = verify(bad_src);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn match_negative_unproved_overflow_in_single_arm_fails_with_e0500() {
    let bad_src = r#"
#[copy]
enum Packet {
    Small(u64),
    Large(u64),
}

fn bad_arm_overflow(p: Packet) -> u64
    requires match p {
        Packet::Small(x) => x@ <= 100,
        Packet::Large(_) => true,
    }
{
    match p {
        Packet::Small(x) => x + 1u64,
        Packet::Large(y) => y + 1u64,
    }
}
"#;
    let (s, d, _) = verify(bad_src);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn enum_with_unsupported_raw_ptr_struct_payload_fails_strictly_with_e0501() {
    let bad_src = r#"
#[copy]
struct RawPayload {
    ptr: *const u64,
    val: u64,
}

#[copy]
enum Wrapped {
    Empty,
    Full(RawPayload),
}

fn unwrap_or_zero(w: Wrapped) -> u64
    ensures result@ == 0
{
    match w {
        Wrapped::Empty => 0u64,
        Wrapped::Full(_) => 0u64,
    }
}
"#;
    let (s, d, _) = verify(bad_src);
    assert!(s.failed_vcs >= 1);
    assert!(
        d.iter().any(|diag| diag.code.as_deref() == Some("E0501")),
        "expected strict E0501 for enum with unsupported raw-ptr struct payload, got: {:?}",
        d.as_slice()
    );
}

#[test]
fn struct_literals_projections_spec_fn_extensionality_and_enum_payload() {
    let ok_src = r#"
#[copy]
struct Empty {}

#[copy]
struct Pair {
    x: u64,
    y: u64,
}

#[copy]
enum Wrapped {
    Empty,
    Full(Pair),
}

spec fn pair_sum(p: Pair) -> int {
    p.x@ + p.y@
}

theorem pair_extensionality(a: Pair, b: Pair)
    requires a.x@ == b.x@
    requires a.y@ == b.y@
    ensures a == b
{
}

theorem forall_pair_nonneg()
    ensures forall(p: Pair) p.x@ >= 0 && p.y@ >= 0
{
}

theorem forall_seq_pair_nonneg(s: seq<Pair>, k: int)
    ensures s[k].x@ >= 0 && s[k].y@ >= 0
{
}

sealed fn out_of_order_side_effects_and_views() -> Pair
    ensures result.x@ == 16 && result.y@ == 15
    ensures pair_sum(result) == 31
{
    let mut counter: u64 = 10u64;
    let p: Pair = Pair {
        y: { counter += 5u64; counter },
        x: { counter += 1u64; counter },
    };
    let e1: Empty = Empty {};
    let e2: Empty = Empty {};
    assert e1 == e2;
    assert p.x@ == 16;
    assert p@.x == 16;
    assert p.y@ == 15;
    assert p@.y == 15;
    p
}

sealed fn check_extensionality(x: u64, y: u64)
    ensures (Pair { x: x, y: y }) == (Pair { y: y, x: x })
{
    let a: Pair = Pair { x: x, y: y };
    let b: Pair = Pair { y: y, x: x };
    proof { pair_extensionality(a, b); }
    assert a == b;
}

sealed fn unwrap_payload(w: Wrapped) -> u64
    requires match w {
        Wrapped::Empty => true,
        Wrapped::Full(p) => p.x@ <= 1000 && p.y@ <= 1000,
    }
    ensures match w {
        Wrapped::Empty => result@ == 0,
        Wrapped::Full(p) => result@ == p.x@ + p.y@,
    }
{
    match w {
        Wrapped::Empty => 0u64,
        Wrapped::Full(p) => p.x + p.y,
    }
}
"#;
    let (s, d, sm) = verify(ok_src);
    assert!(
        !d.has_errors(),
        "struct_literals_projections_spec_fn_extensionality_and_enum_payload failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert!(s.total_vcs >= 12);
    assert_eq!(s.failed_vcs, 0);
}

#[test]
fn struct_field_mutation_framing_nested_and_array_lens() {
    let ok_src = r#"
#[copy]
struct Inner {
    x: u64,
    y: u64,
}

#[copy]
struct Outer {
    inner: Inner,
    arr: [u64; 4],
    tag: u64,
}

sealed fn mutate_fields_and_arrays(dx: u64, i: usize, v: u64) -> u64
    requires dx@ <= 100
    requires i@ < 4
    ensures result@ == 10 + dx@ + 20 + v@ + 99
{
    let mut o: Outer = Outer {
        inner: Inner { x: 10u64, y: 20u64 },
        arr: [1u64; 4],
        tag: 99u64,
    };
    o.inner.x += dx;
    o.arr[i] = v;
    assert o.inner.x@ == 10 + dx@;
    assert o.inner.y@ == 20;
    assert o.tag@ == 99;
    assert o.arr@[i@] == v@;

    let mut pts: [Inner; 4] = [Inner { x: 3u64, y: 7u64 }; 4];
    pts[i].x += dx;
    assert pts@[i@].x@ == 3 + dx@;
    assert pts@[i@].y@ == 7;

    // Bitwise/shift compound assignment havocs target field while framing sibling fields.
    let mut p: Inner = Inner { x: 12u64, y: 55u64 };
    p.x <<= 1u32;
    p.x &= 7u64;
    assert p.y@ == 55;

    // Checked sum (avoiding overflow since v is arbitrary u64 -> restrict in caller or return framed sum)
    if v <= 1000u64 {
        o.inner.x + o.inner.y + o.arr[i] + o.tag
    } else {
        // Still verify exact framing on o even on the else branch:
        assert o.inner.y@ == 20;
        assert o.tag@ == 99;
        // Return a known-safe expression matching ensures when v <= 1000; unreachable for ensures unless guarded
        0u64
    }
}
"#;
    // Keep `v@ <= 1000` in requires so the single arithmetic return expression proves `ensures` cleanly.
    let ok_src = ok_src.replace(
        "    requires i@ < 4\n    ensures result@ == 10 + dx@ + 20 + v@ + 99",
        "    requires i@ < 4\n    requires v@ <= 1000\n    ensures result@ == 10 + dx@ + 20 + v@ + 99",
    );
    let (s, d, sm) = verify(&ok_src);
    assert!(
        !d.has_errors(),
        "struct_field_mutation_framing_nested_and_array_lens failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert!(s.total_vcs >= 15);
    assert_eq!(s.failed_vcs, 0);

    // Negative: unguarded compound overflow `s.x += dx` must fail with E0500.
    let bad_overflow = r#"
#[copy]
struct Point {
    x: u64,
    y: u64,
}

fn bad_add(mut p: Point, dx: u64) -> u64 {
    p.x += dx;
    p.x
}
"#;
    let (s, d, _) = verify(bad_overflow);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn ref_and_mut_ref_struct_contracts_framing_loops_and_reborrows() {
    let ok_src = r#"
#[copy]
struct Point {
    x: u64,
    y: u64,
}

spec fn is_ordered(p: Point) -> prop {
    p.x@ <= p.y@
}

sealed fn read_sum<'a>(p: &'a Point) -> u64
    requires p.x@ <= 1000 && p.y@ <= 1000
    ensures result@ == p.x@ + p.y@
{
    p.x + p.y
}

sealed fn inc<'a>(n: &'a mut u64)
    requires (*n)@ < 1000
    ensures (*n)@ == old(*n)@ + 1
{
    *n += 1u64;
}

sealed fn shift_x<'a>(p: &'a mut Point, dx: u64)
    requires p.x@ + dx@ <= 1000
    requires is_ordered(*p)
    ensures old(is_ordered(*p))
    ensures old(p.x@ <= p.y@)
    ensures p.x@ == old(*p).x@ + dx@
    ensures p.y@ == old(*p).y@
{
    p.x += dx;
}

sealed fn frame_subplace_call_and_loop(mut s: Point, n: u64) -> Point
    requires s.x@ + n@ <= 500
    requires s.y@ == 77
    ensures result.x@ == old(s.x@) + n@ + 1
    ensures result.y@ == 77
{
    inc(&mut s.x);
    assert s.y@ == 77;

    let mut i: u64 = 0u64;
    while i < n
        invariant i@ <= n@
        invariant s.x@ == old(s.x@) + 1 + i@
        invariant s.y@ == 77
        decreases n@ - i@
    {
        inc(&mut s.x);
        i += 1u64;
    }
    s
}

sealed fn scoped_reborrow_writes_back() -> Point
    ensures result.x@ == 42 && result.y@ == 9
{
    let mut s: Point = Point { x: 1u64, y: 9u64 };
    {
        let m: &mut Point = &mut s;
        m.x = 42u64;
    }
    assert s.x@ == 42;
    assert s.y@ == 9;
    s
}

sealed fn scoped_reborrow_early_return<'a>(s: &'a mut Point)
    ensures s.x@ == 42 && s.y@ == old(s.y@)
{
    {
        let m: &mut Point = &mut *s;
        m.x = 42u64;
        return;
    }
}
"#;
    let (s, d, sm) = verify(ok_src);
    assert!(
        !d.has_errors(),
        "ref_and_mut_ref_struct_contracts_framing_loops_and_reborrows failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert!(s.total_vcs >= 15);
    assert_eq!(s.failed_vcs, 0);

    // Negative: unannotated `&mut Point` call must clobber all fields (cannot prove `s.y@ == 77`).
    let clobber_src = r#"
#[copy]
struct Point {
    x: u64,
    y: u64,
}

fn opaque_mutate<'a>(p: &'a mut Point) {
    p.y = 0u64;
}

fn caller()
    ensures true
{
    let mut s: Point = Point { x: 1u64, y: 77u64 };
    opaque_mutate(&mut s);
    assert s.y@ == 77;
}
"#;
    let (s, d, _) = verify(clobber_src);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn mutual_struct_enum_reverse_order_bounds_and_keyword_fields() {
    let ok_src = r#"
// Declared in REVERSE dependency order: Outcome -> Envelope -> Status!
#[copy]
enum Outcome {
    Ok(Envelope),
    Err(u8),
}

#[copy]
struct Envelope {
    status: Status,
    byte_val: u8,
}

#[copy]
enum Status {
    Ready,
    Done,
}

#[copy]
struct LeanKeywords {
    def: u64,
    mk: u64,
    ext: u64,
    recOn: u64,
}

sealed fn extract_bounded(o: Outcome) -> u64
    ensures result@ <= 255
{
    match o {
        Outcome::Ok(env) => {
            // `env.byte_val: u8` bounds (0..=255) must propagate automatically from the match arm!
            (env.byte_val as u64)
        }
        Outcome::Err(code) => (code as u64),
    }
}

sealed fn keyword_fields_roundtrip(a: u64, b: u64) -> LeanKeywords
    requires a@ <= 100 && b@ <= 100
    ensures result.def@ == a@ + 1
    ensures result.mk@ == b@
    ensures result.ext@ == a@ + b@
    ensures result.recOn@ == 7
{
    let mut k: LeanKeywords = LeanKeywords {
        def: a,
        mk: b,
        ext: a + b,
        recOn: 7u64,
    };
    k.def += 1u64;
    k
}
"#;
    let (s, d, sm) = verify(ok_src);
    assert!(
        !d.has_errors(),
        "mutual_struct_enum_reverse_order_bounds_and_keyword_fields failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert!(s.total_vcs >= 6);
    assert_eq!(s.failed_vcs, 0);
}

#[test]
fn reference_cyclic_struct_and_raw_ptr_payload_fail_strictly_with_e0501() {
    // 1. Reference-cyclic struct (`next: &'a Node<'a>`) must be excluded from Pass 0 and fail with E0501.
    let cyclic_src = r#"
struct Node<'a> {
    val: u64,
    next: &'a Node<'a>,
}

fn check_node<'a>(n: &'a Node<'a>)
    ensures n.val@ == n.val@
{
}
"#;
    let (s, d, _) = verify(cyclic_src);
    assert!(s.failed_vcs >= 1);
    assert!(
        d.iter().any(|diag| diag.code.as_deref() == Some("E0501")),
        "expected strict E0501 for reference-cyclic struct, got: {:?}",
        d.as_slice()
    );

    // 2. Direct raw-pointer enum payload must also fail strictly with E0501.
    let raw_enum_src = r#"
#[copy]
enum PtrOrVal {
    Ptr(*const u64),
    Val(u64),
}

fn check_ptr_enum(p: PtrOrVal) -> u64
    ensures result@ == 0
{
    match p {
        PtrOrVal::Ptr(_) => 0u64,
        PtrOrVal::Val(_) => 0u64,
    }
}
"#;
    let (s, d, _) = verify(raw_enum_src);
    assert!(s.failed_vcs >= 1);
    assert!(
        d.iter().any(|diag| diag.code.as_deref() == Some("E0501")),
        "expected strict E0501 for raw-pointer enum payload, got: {:?}",
        d.as_slice()
    );
}

#[test]
fn live_example_bounded_stack_discharges() {
    let src = include_str!("../../../examples/bounded_stack.sgl");
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "examples/bounded_stack.sgl failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert!(summary.total_vcs >= 50);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert_eq!(summary.failed_vcs, 0);
}

#[test]
fn live_example_recursive_sum_discharges() {
    let src = include_str!("../../../examples/recursive_sum.sgl");
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "examples/recursive_sum.sgl failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert!(summary.total_vcs >= 35);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert_eq!(summary.failed_vcs, 0);
}

#[test]
fn recursive_fact_fib_and_binary_search_rec_discharge() {
    let src = r#"
spec fn spec_fact(n: int) -> int
    decreases n
{
    if n <= 0 { 1 } else { n * spec_fact(n - 1) }
}

sealed fn fact(n: u64) -> u64
    requires n@ <= 5
    ensures result@ == spec_fact(n@)
    ensures result@ >= 1
    ensures result@ <= 120
    decreases n@
{
    if n == 0u64 {
        return 1u64;
    }
    let prev: u64 = fact(n - 1u64);
    n * prev
}

spec fn spec_fib(n: int) -> int
    decreases n
{
    if n <= 1 {
        if n <= 0 { 0 } else { 1 }
    } else {
        spec_fib(n - 1) + spec_fib(n - 2)
    }
}

sealed fn fib(n: u64) -> u64
    requires n@ <= 6
    ensures result@ == spec_fib(n@)
    ensures result@ <= 100
    decreases n@
{
    if n == 0u64 {
        return 0u64;
    }
    if n == 1u64 {
        return 1u64;
    }
    let a: u64 = fib(n - 1u64);
    let b: u64 = fib(n - 2u64);
    a + b
}

spec fn is_sorted(s: seq<int>) -> prop {
    forall(i: int, j: int) 0 <= i && i <= j && j < s.len() ==> s[i] <= s[j]
}

theorem lemma_sorted_left(s: seq<int>, mid: int, key: int)
    requires is_sorted(s)
    requires 0 <= mid && mid < s.len()
    requires s[mid] < key
    ensures forall(k: int) 0 <= k && k <= mid ==> s[k] < key
{
}

theorem lemma_sorted_right(s: seq<int>, mid: int, key: int)
    requires is_sorted(s)
    requires 0 <= mid && mid < s.len()
    requires key < s[mid]
    ensures forall(k: int) mid <= k && k < s.len() ==> key < s[k]
{
}

sealed fn binary_search_rec<'a>(xs: &'a [u64], lo: usize, hi: usize, key: u64) -> (usize, bool)
    requires is_sorted(xs@)
    requires lo@ <= hi@ && hi@ <= xs@.len()
    requires forall(k: int) 0 <= k && k < lo@ ==> xs@[k] < key@
    requires forall(k: int) hi@ <= k && k < xs@.len() ==> key@ < xs@[k]
    ensures result.1 ==> (result.0@ < xs@.len() && xs@[result.0@] == key@)
    ensures !result.1 ==> (
        result.0@ <= xs@.len()
        && (forall(k: int) 0 <= k && k < result.0@ ==> xs@[k] < key@)
        && (forall(k: int) result.0@ <= k && k < xs@.len() ==> key@ < xs@[k])
    )
    decreases hi@ - lo@
{
    if lo == hi {
        return (lo, false);
    }
    let diff: usize = hi - lo;
    let mid: usize = lo + diff / 2usize;
    let v: u64 = xs[mid];
    if v < key {
        proof { lemma_sorted_left(xs@, mid@, key@); }
        return binary_search_rec(xs, mid + 1usize, hi, key);
    } else if key < v {
        proof { lemma_sorted_right(xs@, mid@, key@); }
        return binary_search_rec(xs, lo, mid, key);
    } else {
        return (mid, true);
    }
}
"#;
    let (s, d, sm) = verify(src);
    assert!(
        !d.has_errors(),
        "recursive_fact_fib_and_binary_search_rec_discharge failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert!(s.total_vcs >= 25);
    assert_eq!(s.failed_vcs, 0);
}

#[test]
fn recursive_mut_accum_mut_param_mutual_sealed_and_spec_variants_discharge() {
    let src = r#"
#[copy]
struct StepBox {
    steps: u64,
}

// Recursive `spec fn` over `nat` (exercises parameter domain guard & struct fallback term),
// using `match` and a non-recursive wrapper `spec fn`.
spec fn tri_nat(n: nat) -> int
    decreases n
{
    match n {
        0 => 0,
        _ => n + tri_nat(n - 1),
    }
}

spec fn tri_wrapper(n: nat) -> int {
    tri_nat(n)
}

spec fn step_box_rec(n: nat) -> StepBox
    decreases n
{
    if n == 0 {
        StepBox { steps: 0u64 }
    } else {
        step_box_rec(n - 1)
    }
}

// Recursive `spec fn -> prop` using short-circuit `||`.
spec fn all_nonneg(s: seq<int>, n: int) -> prop
    decreases n
{
    n <= 0 || (s[n - 1] >= 0 && all_nonneg(s, n - 1))
}

// Recursive `sealed fn` with `&mut` accumulator AND mutated `mut n` before recursive call.
sealed fn accum_tri(mut n: u64, acc: &mut u64)
    requires n@ <= 100
    requires (*acc)@ + n@ * 100 <= 1000000
    ensures (*acc)@ == old(*acc)@ + tri_wrapper(old(n).as_nat())
    decreases n@
{
    if n == 0u64 {
        return;
    }
    *acc = *acc + n;
    n = n - 1u64;
    accum_tri(n, acc);
}

// Mutually recursive `sealed fn` pair with `decreases n@`.
sealed fn is_even(n: u64) -> bool
    ensures result <==> (n@ % 2 == 0)
    decreases n@
{
    if n == 0u64 {
        true
    } else {
        is_odd(n - 1u64)
    }
}

sealed fn is_odd(n: u64) -> bool
    ensures result <==> (n@ % 2 == 1)
    decreases n@
{
    if n == 0u64 {
        false
    } else {
        is_even(n - 1u64)
    }
}

sealed fn check_all() -> u64
    ensures result@ == 16
{
    let mut acc: u64 = 0u64;
    accum_tri(5u64, &mut acc);
    assert acc@ == 15;
    let arr: [u64; 3] = [1u64, 2u64, 3u64];
    assert all_nonneg(arr@, 3);
    assert step_box_rec(2).steps@ == 0;
    let b: bool = is_even(4u64);
    assert b;
    let bonus: u64 = if b { 1u64 } else { 0u64 };
    acc + bonus
}
"#;
    let (s, d, sm) = verify(src);
    assert!(
        !d.has_errors(),
        "recursive_mut_accum_mut_param_mutual_sealed_and_spec_variants_discharge failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(d.as_slice())
    );
    assert!(s.total_vcs >= 15);
    assert_eq!(s.failed_vcs, 0);
}

#[test]
fn negative_termination_failures_on_spec_and_sealed_fns_emit_e0500() {
    // 1. Recursive `spec fn` whose measure does not decrease -> E0500.
    let bad_spec_dec = r#"
spec fn bad_spec(n: int) -> int
    decreases n
{
    if n <= 0 { 0 } else { bad_spec(n) }
}
"#;
    let (s, d, _) = verify(bad_spec_dec);
    assert!(s.failed_vcs >= 1);
    assert!(
        d.iter().any(|diag| diag.code.as_deref() == Some("E0500")),
        "expected E0500 for non-decreasing spec fn, got: {:?}",
        d.as_slice()
    );

    // 2. Recursive `spec fn` on `nat` calling with `n - 1` without guarding `n == 0` -> E0500.
    let bad_spec_nat = r#"
spec fn bad_nat(n: nat) -> int
    decreases n
{
    bad_nat(n - 1)
}
"#;
    let (s, d, _) = verify(bad_spec_nat);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 3. Recursive `sealed fn` that mutates `mut n` upward before recursive call -> E0500.
    let bad_mut_param = r#"
sealed fn bad_mut_countdown(mut n: u64) -> u64
    requires n@ <= 10
    decreases n@
{
    if n == 0u64 {
        return 0u64;
    }
    n = n + 1u64;
    bad_mut_countdown(n)
}
"#;
    let (s, d, _) = verify(bad_mut_param);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));

    // 4. Recursive `sealed fn` with signed measure that can be negative -> E0500.
    let bad_neg_measure = r#"
sealed fn bad_signed_rec(n: i64) -> i64
    requires n@ >= -5 && n@ <= 10
    decreases n@
{
    if n == -5i64 {
        return 0i64;
    }
    bad_signed_rec(n - 1i64)
}
"#;
    let (s, d, _) = verify(bad_neg_measure);
    assert!(s.failed_vcs >= 1);
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0500")));
}

#[test]
fn live_example_generic_option_discharges() {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../examples/generic_option.sgl");
    let src = std::fs::read_to_string(&path).expect("failed to read examples/generic_option.sgl");
    let (summary, diags, sm) = verify(&src);
    assert!(
        !diags.has_errors(),
        "generic_option.sgl failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert!(summary.total_vcs >= 30);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert_eq!(summary.failed_vcs, 0);
}

#[test]
fn polymorphic_adts_swap_first_unit_id_and_concrete_option_bounds_propagation() {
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

sealed fn id<T>(x: T) -> T
    ensures result == x
{
    x
}

sealed fn unwrap_or<T>(opt: Option<T>, fallback: T) -> T
    ensures match opt {
        Option::Some(v) => result == v,
        Option::None => result == fallback,
    }
{
    match opt {
        Option::Some(v) => v,
        Option::None => fallback,
    }
}

sealed fn swap<T: Copy>(a: &mut T, b: &mut T)
    ensures *a == old(*b) && *b == old(*a)
{
    let tmp: T = *a;
    *a = *b;
    *b = tmp;
}

sealed fn first<T: Copy>(xs: &[T]) -> T
    requires xs@.len() > 0
    ensures result == xs[0]
{
    xs[0usize]
}

sealed fn set_first<A, B>(p: &mut Pair<A, B>, a: A)
    ensures p.first == a && p.second == old(p.second)
{
    p.first = a;
}

sealed fn inc_guarded(opt: Option<u64>) -> u64
    requires match opt {
        Option::Some(x) => x@ < 1000,
        Option::None => true,
    }
    ensures result@ <= 1000
{
    match opt {
        Option::Some(x) => x + 1u64,
        Option::None => 0u64,
    }
}

sealed fn caller_checks() -> u64
    ensures result@ == 42
{
    let u: () = id::<()>(());
    assert u == ();

    let mut x: u64 = 10u64;
    let mut y: u64 = 25u64;
    swap(&mut x, &mut y);
    assert x@ == 25 && y@ == 10;

    let mut p: Pair<u64, bool> = Pair { first: 1u64, second: true };
    set_first(&mut p, 7u64);
    assert p.first@ == 7 && p.second;

    let arr: [u64; 3] = [10u64, 20u64, 30u64];
    let head: u64 = first(&arr);
    assert head@ == 10;

    let r: Result<u64, u32> = Result::Ok(head);
    let from_r: u64 = match r {
        Result::Ok(v) => v,
        Result::Err(_) => 0u64,
    };
    assert from_r@ == 10;

    let g: u64 = inc_guarded(Option::Some(9u64));
    assert g@ <= 1000;

    let opt_v: u64 = unwrap_or(Option::Some(x), 0u64);
    assert opt_v@ == 25;

    // 25 + 10 + 7 = 42
    opt_v + from_r + p.first
}
"#;
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "polymorphic_adts_swap_first_unit_id_and_concrete_option_bounds_propagation failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert!(summary.total_vcs >= 20);
    assert_eq!(summary.failed_vcs, 0);

    // Concrete `Option<u64>` without overflow guard must fail with `E0500`
    // (confirming `u64` payload bounds are propagated, NOT unconstrained `Int`).
    let unguarded_overflow = r#"
#[copy]
enum Option<T> {
    None,
    Some(T),
}

sealed fn inc_unguarded(opt: Option<u64>) -> u64 {
    match opt {
        Option::Some(x) => x + 1u64,
        Option::None => 0u64,
    }
}
"#;
    let (s_bad, d_bad, _) = verify(unguarded_overflow);
    assert!(s_bad.failed_vcs >= 1);
    assert!(
        d_bad
            .iter()
            .any(|diag| diag.code.as_deref() == Some("E0500")),
        "expected E0500 for unguarded u64 overflow inside Option<u64> match, got: {:?}",
        d_bad.as_slice()
    );
}

#[test]
fn polymorphic_spec_fn_recursive_spec_theorem_axiom_and_option_seq_discharge() {
    let src = r#"
#[copy]
enum Option<T> {
    None,
    Some(T),
}

#[copy]
struct Pair<A, B> {
    first: A,
    second: B,
}

spec fn is_some<T>(o: Option<T>) -> bool {
    match o {
        Option::Some(_) => true,
        Option::None => false,
    }
}

spec fn all_eq<T>(s: seq<T>, target: T) -> prop {
    forall(k: int) 0 <= k && k < s.len() ==> s[k] == target
}

// Recursive generic `spec fn` returning `T` (exercises `(default : T_0)` + `[Inhabited T_0]`).
spec fn repeat_pick<T>(s: seq<T>, n: nat, fallback: T) -> T
    decreases n
{
    if n == 0 {
        fallback
    } else if n - 1 < s.len() {
        s[n - 1]
    } else {
        repeat_pick(s, n - 1, fallback)
    }
}

spec fn option_seq_nonempty(o: Option<seq<int>>) -> prop {
    match o {
        Option::Some(s) => s.len() > 0,
        Option::None => true,
    }
}

spec fn swap_pair<A, B>(p: Pair<A, B>) -> Pair<B, A> {
    Pair { first: p.second, second: p.first }
}

axiom ax_some_is_some<T>(x: T)
    ensures is_some(Option::Some(x));

theorem thm_pair_swap_involutive<A, B>(p: Pair<A, B>)
    ensures swap_pair(swap_pair(p)) == p
{
}

theorem thm_option_seq_and_quant<T>(s: seq<T>, x: T)
    requires s.len() >= 2
    requires all_eq(s, x)
    ensures s[0] == x && s[1] == x
    ensures forall(o: Option<u8>) match o { Option::Some(b) => b@ <= 255, Option::None => true }
{
    proof {
        ax_some_is_some(x);
    }
}

sealed fn check_poly_specs() -> u64
    ensures result@ == 7
{
    let arr: [u64; 3] = [7u64, 7u64, 7u64];
    assert all_eq(arr@, 7);
    assert repeat_pick(arr@, 2, 0) == 7;
    assert repeat_pick(arr@, 0, 5) == 5;
    assert option_seq_nonempty(Option::Some(arr@));
    assert option_seq_nonempty(Option::<seq<int>>::None);

    let p: Pair<u64, bool> = Pair { first: 7u64, second: true };
    proof {
        thm_pair_swap_involutive(p);
        ax_some_is_some(7u64);
    }
    assert is_some(Option::Some(7u64));
    arr[0usize]
}
"#;
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "polymorphic_spec_fn_recursive_spec_theorem_axiom_and_option_seq_discharge failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert!(summary.total_vcs >= 12);
    assert_eq!(summary.failed_vcs, 0);
}

#[test]
fn generic_negative_wrong_postcondition_e0500_and_raw_ptr_instantiation_e0501() {
    // 1. Wrong postcondition in generic `sealed fn` -> E0500.
    let bad_post = r#"
#[copy]
enum Option<T> {
    None,
    Some(T),
}

sealed fn buggy_unwrap_or<T>(opt: Option<T>, fallback: T) -> T
    ensures match opt {
        Option::Some(v) => result == v,
        Option::None => result == fallback,
    }
{
    match opt {
        Option::Some(_) => fallback,
        Option::None => fallback,
    }
}
"#;
    let (s1, d1, _) = verify(bad_post);
    assert!(s1.failed_vcs >= 1);
    assert!(
        d1.iter().any(|diag| diag.code.as_deref() == Some("E0500")),
        "expected E0500 for wrong generic postcondition, got: {:?}",
        d1.as_slice()
    );

    // 2. Generic enum instantiated with `*const u64` -> strict E0501 (never silently skipped).
    let raw_ptr_enum = r#"
#[copy]
enum Option<T> {
    None,
    Some(T),
}

sealed fn wrap_ptr(p: *const u64) -> Option<*const u64>
    ensures result == Option::Some(p)
{
    Option::Some(p)
}
"#;
    let (s2, d2, _) = verify(raw_ptr_enum);
    assert!(s2.failed_vcs >= 1);
    assert!(
        d2.iter().any(|diag| diag.code.as_deref() == Some("E0501")),
        "expected E0501 for Option<*const u64>, got: {:?}",
        d2.as_slice()
    );

    // 3. Generic struct instantiated with `*const u64` -> strict E0501.
    let raw_ptr_struct = r#"
#[copy]
struct BoxVal<T> {
    val: T,
}

sealed fn box_ptr(p: *const u64) -> BoxVal<*const u64>
    ensures result.val == p
{
    BoxVal { val: p }
}
"#;
    let (s3, d3, _) = verify(raw_ptr_struct);
    assert!(s3.failed_vcs >= 1);
    assert!(
        d3.iter().any(|diag| diag.code.as_deref() == Some("E0501")),
        "expected E0501 for BoxVal<*const u64>, got: {:?}",
        d3.as_slice()
    );
}

#[test]
fn lean_proves_multi_module_same_named_adts_spec_fns_axioms_and_consts() {
    let src = r#"
#[copy]
struct Foo {
    root_x: u64,
}

spec fn helper(x: int) -> int {
    x + 1
}

mod a {
    pub const OFFSET: u64 = 10u64;

    #[copy]
    pub struct Foo {
        pub val: u64,
    }

    #[copy]
    pub enum Tag<T> {
        One(T),
        Empty,
    }

    pub spec fn helper(x: int) -> int {
        x + 10
    }

    pub axiom ax_pos(x: int)
        requires x > 0
        ensures helper(x) > 10;

    pub sealed fn make_foo(v: u64) -> Foo
        requires v@ <= 100
        ensures result.val@ == helper(v@)
    {
        Foo { val: v + OFFSET }
    }
}

mod b {
    pub const OFFSET: u64 = 20u64;

    #[copy]
    pub struct Foo {
        pub first: u64,
        pub second: u64,
    }

    #[copy]
    pub enum Tag<T> {
        Val(T),
        Nothing,
    }

    pub spec fn helper(x: int) -> int {
        x + 20
    }

    pub axiom ax_pos(x: int)
        requires x > 0
        ensures helper(x) > 20;

    pub sealed fn sum_tag(t: Tag<u64>) -> u64
        ensures match t {
            Tag::Val(v) => v@ <= 1000 ==> result@ == helper(v@),
            Tag::Nothing => result@ == OFFSET@,
        }
    {
        match t {
            Tag::Val(v) => {
                if v <= 1000u64 {
                    v + OFFSET
                } else {
                    0u64
                }
            }
            Tag::Nothing => OFFSET,
        }
    }
}

theorem quant_over_mod_struct()
    ensures forall(f: a::Foo) f.val@ >= 0
{
}

pub sealed fn combine(x: u64) -> u64
    requires x@ > 0 && x@ <= 100
    ensures result@ == helper(x@) + a::helper(x@) + b::helper(x@)
{
    let rf: Foo = Foo { root_x: x + 1u64 };
    let af: a::Foo = a::make_foo(x);
    let bt: b::Tag<u64> = b::Tag::Val(x);
    let bv: u64 = match bt {
        b::Tag::Val(v) => b::sum_tag(b::Tag::Val(v)),
        b::Tag::Nothing => 0u64,
    };
    proof {
        a::ax_pos(x@);
        b::ax_pos(x@);
        assert a::helper(x@) > 10;
        assert b::helper(x@) > 20;
    }
    let direct_a: a::Foo = a::Foo { val: af.val };
    rf.root_x + direct_a.val + bv
}
"#;
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "multi-module VCGen failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert!(summary.proved_vcs >= 10);
}

#[test]
fn lean_allows_cross_module_theorems_in_any_order_and_rejects_cycles_with_e0501() {
    // 1. `mod a` is declared BEFORE `mod b`, yet `a::use_b` calls `b::base_lemma`: allowed!
    let ok_src = r#"
mod a {
    use b::base_lemma;

    pub theorem use_b(x: int)
        requires x > 0
        ensures x + 2 > 2
    {
        base_lemma(x);
    }
}

mod b {
    pub theorem base_lemma(x: int)
        requires x > 0
        ensures x + 1 > 1
    {
    }
}

pub sealed fn run(x: u64) -> u64
    requires x@ > 0 && x@ <= 100
    ensures result@ > 2
{
    proof { a::use_b(x@); }
    x + 2u64
}
"#;
    let (summary, diags, sm) = verify(ok_src);
    assert!(
        !diags.has_errors(),
        "cross-module theorem call failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert!(summary.proved_vcs >= 3);

    // 2. Cross-module theorem cycle (`a::t1` -> `b::t2` -> `a::t1`) must be rejected with E0501!
    let cycle_src = r#"
mod a {
    use b::t2;

    pub theorem t1(x: int)
        ensures x == x + 1
    {
        t2(x);
    }
}

mod b {
    use a::t1;

    pub theorem t2(x: int)
        ensures x == x + 1
    {
        t1(x);
    }
}
"#;
    let (cyc_summary, cyc_diags, _) = verify(cycle_src);
    assert!(cyc_summary.failed_vcs >= 1);
    assert!(
        cyc_diags.iter().any(|d| d.code.as_deref() == Some("E0501")),
        "expected E0501 for cross-module theorem cycle, got: {:?}",
        cyc_diags.as_slice()
    );
}

#[test]
fn const_generic_first_array_element_discharges_and_rejects_empty() {
    let ok_src = r#"
pub sealed fn first<T: Copy, const N: usize>(arr: &[T; N]) -> T
    requires N@ > 0
    ensures result == arr@[0]
{
    arr[0usize]
}

pub sealed fn use_first() -> u64
    ensures result@ == 42
{
    let xs: [u64; 3] = [42u64, 7u64, 9u64];
    first::<u64, 3>(&xs)
}
"#;
    let (summary, diags, sm) = verify(ok_src);
    assert!(
        !diags.has_errors(),
        "const-generic `first` failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert!(summary.proved_vcs >= 4);

    let bad_src = r#"
pub sealed fn first<T: Copy, const N: usize>(arr: &[T; N]) -> T
    requires N@ > 0
    ensures result == arr@[0]
{
    arr[0usize]
}

pub fn bad_call_zero(empty: &[u64; 0]) -> u64 {
    first::<u64, 0>(empty)
}
"#;
    let (bad_summary, bad_diags, _) = verify(bad_src);
    assert_eq!(bad_summary.failed_vcs, 1);
    assert!(
        bad_diags.iter().any(|d| d.code.as_deref() == Some("E0500")),
        "expected E0500 for `first::<u64, 0>`, got: {:?}",
        bad_diags.as_slice()
    );
}

#[test]
fn ring_buffer_full_methods_invariants_and_loop_push_discharge() {
    let src = r#"
pub struct RingBuffer<T: Copy, const N: usize>
    invariant N@ > 0
    invariant self.head@ < N@
    invariant self.tail@ < N@
    invariant self.len@ <= N@
    invariant (self.head@ + self.len@ < N@ && self.tail@ == self.head@ + self.len@)
        || (self.head@ + self.len@ >= N@ && self.tail@ == self.head@ + self.len@ - N@)
{
    buf: [T; N],
    head: usize,
    tail: usize,
    len: usize,
}

impl<T: Copy, const N: usize> RingBuffer<T, N> {
    pub spec fn is_empty_spec(&self) -> prop {
        self.len@ == 0
    }

    pub spec fn is_full_spec(&self) -> prop {
        self.len@ == N@
    }

    pub sealed fn new(init: T) -> Self
        requires N@ > 0
        ensures result.len@ == 0
        ensures result.head@ == 0
        ensures result.tail@ == 0
    {
        RingBuffer {
            buf: [init; N],
            head: 0usize,
            tail: 0usize,
            len: 0usize,
        }
    }

    pub sealed fn len(&self) -> usize
        ensures result@ == self.len@
    {
        self.len
    }

    pub sealed fn capacity(&self) -> usize
        ensures result@ == N@
    {
        N
    }

    pub sealed fn is_empty(&self) -> bool
        ensures result <==> self.is_empty_spec()
    {
        self.len == 0usize
    }

    pub sealed fn is_full(&self) -> bool
        ensures result <==> self.is_full_spec()
    {
        self.len == N
    }

    pub sealed fn peek(&self) -> T
        requires !self.is_empty_spec()
        ensures result == self.buf@[self.head@]
    {
        self.buf[self.head]
    }

    pub sealed fn push(&mut self, val: T)
        requires !self.is_full_spec()
        ensures self.len@ == old(self).len@ + 1
        ensures self.head@ == old(self).head@
        ensures self.buf@[old(self).tail@] == val
        ensures old(self).len@ > 0 ==> self.buf@[self.head@] == old(self).buf@[old(self).head@]
    {
        // Temporarily breaks the struct invariant across `tail` and `len` updates.
        self.buf[self.tail] = val;
        if self.tail + 1usize == N {
            self.tail = 0usize;
        } else {
            self.tail = self.tail + 1usize;
        }
        self.len = self.len + 1usize;
    }

    pub sealed fn pop(&mut self) -> T
        requires !self.is_empty_spec()
        ensures self.len@ == old(self).len@ - 1
        ensures result == old(self).buf@[old(self).head@]
    {
        let val: T = self.buf[self.head];
        // Temporarily breaks the struct invariant across `head` and `len` updates.
        if self.head + 1usize == N {
            self.head = 0usize;
        } else {
            self.head = self.head + 1usize;
        }
        self.len = self.len - 1usize;
        val
    }
}

pub sealed fn drive_ring_buffer() -> u64
    ensures result@ == 10
{
    let mut rb: RingBuffer<u64, 4> = RingBuffer::<u64, 4>::new(0u64);
    assert rb.is_empty_spec();
    let cap: usize = rb.capacity();
    assert cap@ == 4;
    let empty_now: bool = rb.is_empty();
    assert empty_now;

    let mut i: usize = 0usize;
    while i < 3usize
        invariant 0 <= i@ && i@ <= 3
        invariant rb.len@ == i@
        invariant i@ > 0 ==> rb.buf@[rb.head@]@ == 10
        decreases 3 - i@
    {
        let val: u64 = 10u64 + (i as u64);
        rb.push(val);
        i += 1usize;
    }

    let cur_len: usize = rb.len();
    assert cur_len@ == 3;
    let full_now: bool = rb.is_full();
    assert !full_now;

    let front: u64 = rb.peek();
    assert front@ == 10;
    let popped: u64 = rb.pop();
    assert popped@ == 10;
    assert rb.len@ == 2;
    popped
}
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("ring_buffer.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema failed on RingBuffer:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    let vcs = generate_vcs(&program, &sema, src, &interner, PtrWidth::W64);
    assert!(
        vcs.iter().any(|v| v.kind == VcKind::TypeInvariant),
        "expected TypeInvariant VCs to be emitted for RingBuffer"
    );
    assert!(
        vcs.iter().any(|v| v.fn_name == "RingBuffer::push"),
        "expected Vc.fn_name to use fn_display_name (`RingBuffer::push`)"
    );
    let summary = discharge_with_lean(&vcs, &mut diags).expect("lean invocation failed");
    assert!(
        !diags.has_errors(),
        "RingBuffer Lean 4 verification failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert!(summary.proved_vcs >= 25);
}

#[test]
fn struct_invariant_negative_struct_lit_exit_mid_mutation_and_zero_cap_emit_e0500() {
    // 1. StructLit violating struct invariant -> E0500 anchored at StructLit span.
    let bad_struct_lit = r#"
pub struct Bounded
    invariant self.val@ < 10
{
    val: u64,
}

pub fn make_bad() -> Bounded {
    Bounded { val: 20u64 }
}
"#;
    {
        let mut sm = SourceMap::new();
        let file = sm.add_file("bad_lit.sgl", bad_struct_lit);
        let mut interner = Interner::new();
        let (program, mut diags) = parse_source(file, bad_struct_lit, &mut interner);
        let sema = analyze_program(&program, bad_struct_lit, &interner, &mut diags);
        assert!(!diags.has_errors());
        let vcs = generate_vcs(&program, &sema, bad_struct_lit, &interner, PtrWidth::W64);
        assert!(vcs.iter().any(|v| v.kind == VcKind::TypeInvariant));
        let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
        assert!(summary.failed_vcs >= 1);
        let e500: Vec<_> = diags
            .iter()
            .filter(|d| d.code.as_deref() == Some("E0500"))
            .collect();
        assert!(!e500.is_empty());
        let lit_offset = bad_struct_lit.find("Bounded { val: 20u64 }").unwrap() as u32;
        assert!(
            e500.iter()
                .any(|d| d.primary_span.is_some_and(|s| s.start == lit_offset)),
            "expected E0500 anchored at StructLit span (offset {lit_offset}), got: {e500:?}"
        );
    }

    // 2. `&mut self` method exiting with broken invariant -> E0500.
    let bad_exit_src = r#"
pub struct RingBuffer<T: Copy, const N: usize>
    invariant N@ > 0
    invariant self.head@ < N@
    invariant self.tail@ < N@
    invariant self.len@ <= N@
    invariant (self.head@ + self.len@ < N@ && self.tail@ == self.head@ + self.len@)
        || (self.head@ + self.len@ >= N@ && self.tail@ == self.head@ + self.len@ - N@)
{
    buf: [T; N],
    head: usize,
    tail: usize,
    len: usize,
}

impl<T: Copy, const N: usize> RingBuffer<T, N> {
    pub fn broken_push(&mut self, val: T)
        requires self.len@ < N@
    {
        self.buf[self.tail] = val;
        if self.tail + 1usize == N {
            self.tail = 0usize;
        } else {
            self.tail = self.tail + 1usize;
        }
        // Bug: forgot `self.len = self.len + 1usize;`!
    }
}
"#;
    {
        let (summary, diags, _) = verify(bad_exit_src);
        assert_eq!(summary.failed_vcs, 1);
        assert!(
            diags.iter().any(|d| d.code.as_deref() == Some("E0500")),
            "expected E0500 when `&mut self` exits with broken invariant, got: {:?}",
            diags.as_slice()
        );
    }

    // 3. Calling `self.peek()` mid-mutation while `self` is temporarily broken -> E0500 at `self.peek()` span!
    let bad_mid_call_src = r#"
pub struct RingBuffer<T: Copy, const N: usize>
    invariant N@ > 0
    invariant self.head@ < N@
    invariant self.tail@ < N@
    invariant self.len@ <= N@
    invariant (self.head@ + self.len@ < N@ && self.tail@ == self.head@ + self.len@)
        || (self.head@ + self.len@ >= N@ && self.tail@ == self.head@ + self.len@ - N@)
{
    buf: [T; N],
    head: usize,
    tail: usize,
    len: usize,
}

impl<T: Copy, const N: usize> RingBuffer<T, N> {
    pub sealed fn peek(&self) -> T
        requires self.len@ > 0
        ensures result == self.buf@[self.head@]
    {
        self.buf[self.head]
    }

    pub fn buggy_push_calls_peek(&mut self, val: T) -> T
        requires self.len@ > 0 && self.len@ < N@
    {
        self.buf[self.tail] = val;
        if self.tail + 1usize == N {
            self.tail = 0usize;
        } else {
            self.tail = self.tail + 1usize;
        }
        // Bug: `self` invariant is currently broken (tail updated, len not yet incremented)!
        let x: T = self.peek();
        self.len = self.len + 1usize;
        x
    }
}
"#;
    {
        let mut sm = SourceMap::new();
        let file = sm.add_file("mid_call.sgl", bad_mid_call_src);
        let mut interner = Interner::new();
        let (program, mut diags) = parse_source(file, bad_mid_call_src, &mut interner);
        let sema = analyze_program(&program, bad_mid_call_src, &interner, &mut diags);
        assert!(!diags.has_errors());
        let vcs = generate_vcs(&program, &sema, bad_mid_call_src, &interner, PtrWidth::W64);
        let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
        assert!(summary.failed_vcs >= 1);
        let peek_offset = bad_mid_call_src.find("self.peek()").unwrap() as u32;
        assert!(
            diags.iter().any(|d| d.code.as_deref() == Some("E0500")
                && d.primary_span.is_some_and(|s| s.start == peek_offset)),
            "expected E0500 anchored at `self.peek()` (offset {peek_offset}), got: {:?}",
            diags.as_slice()
        );
    }

    // 4. `RingBuffer::<u64, 0>::new(0u64)` violating `requires N@ > 0` -> E0500 at call span.
    let bad_zero_cap_src = r#"
pub struct RingBuffer<T: Copy, const N: usize>
    invariant N@ > 0
    invariant self.len@ <= N@
{
    buf: [T; N],
    len: usize,
}

impl<T: Copy, const N: usize> RingBuffer<T, N> {
    pub sealed fn new(init: T) -> Self
        requires N@ > 0
        ensures result.len@ == 0
    {
        RingBuffer {
            buf: [init; N],
            len: 0usize,
        }
    }
}

pub fn make_zero_cap() -> RingBuffer<u64, 0> {
    RingBuffer::<u64, 0>::new(0u64)
}
"#;
    {
        let mut sm = SourceMap::new();
        let file = sm.add_file("zero_cap.sgl", bad_zero_cap_src);
        let mut interner = Interner::new();
        let (program, mut diags) = parse_source(file, bad_zero_cap_src, &mut interner);
        let sema = analyze_program(&program, bad_zero_cap_src, &interner, &mut diags);
        assert!(!diags.has_errors());
        let vcs = generate_vcs(&program, &sema, bad_zero_cap_src, &interner, PtrWidth::W64);
        let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
        assert_eq!(summary.failed_vcs, 1);
        let call_offset = bad_zero_cap_src
            .find("RingBuffer::<u64, 0>::new(0u64)")
            .unwrap() as u32;
        assert!(
            diags.iter().any(|d| d.code.as_deref() == Some("E0500")
                && d.primary_span.is_some_and(|s| s.start == call_offset)),
            "expected E0500 anchored at `RingBuffer::<u64, 0>::new(0u64)` (offset {call_offset}), got: {:?}",
            diags.as_slice()
        );
    }
}

#[test]
fn loop_break_with_broken_invariant_rejected_and_submodule_inv_discharges() {
    // 1. `break` out of a loop while a modified struct's invariant is broken must emit E0500 at `break`.
    let bad_break_src = r#"
pub struct Pair
    invariant self.a@ == self.b@
{
    a: u64,
    b: u64,
}

pub fn bad_break() -> Pair {
    let mut p: Pair = Pair { a: 0u64, b: 0u64 };
    let mut i: usize = 0usize;
    while i < 2usize
        invariant 0 <= i@ && i@ <= 2
        decreases 2 - i@
    {
        p.a = 1u64;
        if i == 0usize {
            break;
        }
        p.b = 1u64;
        i += 1usize;
    }
    p
}
"#;
    {
        let mut sm = SourceMap::new();
        let file = sm.add_file("bad_break.sgl", bad_break_src);
        let mut interner = Interner::new();
        let (program, mut diags) = parse_source(file, bad_break_src, &mut interner);
        let sema = analyze_program(&program, bad_break_src, &interner, &mut diags);
        assert!(!diags.has_errors());
        let vcs = generate_vcs(&program, &sema, bad_break_src, &interner, PtrWidth::W64);
        let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
        assert!(summary.failed_vcs >= 1);
        let break_offset = bad_break_src.find("break;").unwrap() as u32;
        assert!(
            diags.iter().any(|d| d.code.as_deref() == Some("E0500")
                && d.primary_span.is_some_and(|s| s.start == break_offset)),
            "expected E0500 anchored at `break;` (offset {break_offset}), got: {:?}",
            diags.as_slice()
        );
    }

    // 2. Submodule struct invariant + inherent `spec fn` + const-generic theorem discharge cleanly.
    let submod_src = r#"
mod containers {
    pub struct FixedVec<T: Copy, const N: usize>
        invariant N@ > 0
        invariant self.len@ <= N@
    {
        data: [T; N],
        pub len: usize,
    }

    impl<T: Copy, const N: usize> FixedVec<T, N> {
        pub spec fn remaining(&self) -> int {
            N@ - self.len@
        }

        pub sealed fn new(init: T) -> Self
            requires N@ > 0
            ensures result.remaining() == N@
        {
            FixedVec {
                data: [init; N],
                len: 0usize,
            }
        }
    }

    pub theorem remaining_nonneg<T: Copy, const N: usize>(v: FixedVec<T, N>)
        ensures v.remaining() >= 0
    {
    }
}

pub sealed fn use_submod() -> usize
    ensures result@ == 0
{
    let fv: containers::FixedVec<u64, 8> = containers::FixedVec::<u64, 8>::new(0u64);
    proof {
        containers::remaining_nonneg::<u64, 8>(fv);
        assert fv.remaining() == 8;
    }
    fv.len
}
"#;
    let (summary, diags, sm) = verify(submod_src);
    assert!(
        !diags.has_errors(),
        "submodule struct invariant + inherent spec fn + const theorem failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert!(summary.proved_vcs >= 5);

    // 3. Struct with untranslatable representation invariant must emit strict E0501 (never silently skipped).
    let untranslatable_inv_src = r#"
pub struct RawBacked
    invariant self.len@ > 0
{
    ptr: *const u8,
    len: usize,
}

pub fn check_raw(r: &RawBacked) -> usize {
    r.len
}
"#;
    let (u_summary, u_diags, _) = verify(untranslatable_inv_src);
    assert!(u_summary.failed_vcs >= 1);
    assert!(
        u_diags.iter().any(|d| d.code.as_deref() == Some("E0501")),
        "expected E0501 for untranslatable struct invariant, got: {:?}",
        u_diags.as_slice()
    );
}

// ============================================================================
// Stage 6 Phase 6B Wave 2A: Traits with Verified Mathematical Laws
// ============================================================================

#[test]
fn traits_eq_ord_u64_i64_no_int_collision_and_packet_key_poly_binary_search_insertion_sort() {
    let src = r#"
#[copy]
pub enum Ordering {
    Less,
    Equal,
    Greater,
}

pub trait Eq {
    spec fn eq(a: Self, b: Self) -> prop;

    sealed fn is_eq(&self, other: &Self) -> bool
        ensures result == true <==> Self::eq(*self, *other);

    theorem law_refl(a: Self)
        ensures Self::eq(a, a);

    theorem law_sym(a: Self, b: Self)
        requires Self::eq(a, b)
        ensures Self::eq(b, a);

    theorem law_trans(a: Self, b: Self, c: Self)
        requires Self::eq(a, b)
        requires Self::eq(b, c)
        ensures Self::eq(a, c);
}

pub trait Ord {
    spec fn le(a: Self, b: Self) -> prop;

    sealed fn cmp(&self, other: &Self) -> Ordering
        ensures result == Ordering::Less ==> (Self::le(*self, *other) && *self != *other)
        ensures result == Ordering::Equal ==> *self == *other
        ensures result == Ordering::Greater ==> (Self::le(*other, *self) && *self != *other);

    theorem law_refl(a: Self)
        ensures Self::le(a, a);

    theorem law_antisym(a: Self, b: Self)
        requires Self::le(a, b)
        requires Self::le(b, a)
        ensures a == b;

    theorem law_trans(a: Self, b: Self, c: Self)
        requires Self::le(a, b)
        requires Self::le(b, c)
        ensures Self::le(a, c);

    theorem law_total(a: Self, b: Self)
        ensures Self::le(a, b) || Self::le(b, a);
}

impl Eq for u64 {
    spec fn eq(a: Self, b: Self) -> prop {
        a@ == b@
    }

    sealed fn is_eq(&self, other: &Self) -> bool {
        *self == *other
    }
}

// Standard ascending ordering for `u64` (`a <= b`).
impl Ord for u64 {
    spec fn le(a: Self, b: Self) -> prop {
        a@ <= b@
    }

    sealed fn cmp(&self, other: &Self) -> Ordering {
        if *self < *other {
            Ordering::Less
        } else if *self > *other {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

// Distinct DESCENDING ordering for `i64` (`b <= a`) — proves ZERO `Int`-erasure
// dictionary collision between `impl Ord for u64` and `impl Ord for i64`!
impl Ord for i64 {
    spec fn le(a: Self, b: Self) -> prop {
        b@ <= a@
    }

    sealed fn cmp(&self, rhs: &Self) -> Ordering {
        if *self > *rhs {
            Ordering::Less
        } else if *self < *rhs {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

#[copy]
pub struct PacketKey {
    pub dst: u64,
    pub src: u64,
}

impl Ord for PacketKey {
    spec fn le(a: Self, b: Self) -> prop {
        a.dst@ < b.dst@ || (a.dst@ == b.dst@ && a.src@ <= b.src@)
    }

    sealed fn cmp(&self, other: &Self) -> Ordering {
        if self.dst < other.dst {
            Ordering::Less
        } else if self.dst > other.dst {
            Ordering::Greater
        } else if self.src < other.src {
            Ordering::Less
        } else if self.src > other.src {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

pub spec fn is_sorted<T: Ord>(s: seq<T>) -> prop {
    forall(i: int, j: int) 0 <= i && i <= j && j < s.len() ==> T::le(s[i], s[j])
}

pub spec fn is_sorted_prefix<T: Ord>(s: seq<T>, n: int) -> prop {
    forall(i: int, j: int) 0 <= i && i <= j && j < n ==> T::le(s[i], s[j])
}

// Polymorphic binary search verified ONCE against `trait Ord` laws!
pub sealed fn binary_search<'a, T: Ord + Copy>(xs: &'a [T], target: T) -> (usize, bool)
    requires is_sorted(xs@)
    ensures result.1 == true ==> (result.0@ < xs@.len() && xs@[result.0@] == target)
    ensures result.1 == false ==> (forall(k: int) 0 <= k && k < xs@.len() ==> xs@[k] != target)
{
    let mut lo: usize = 0usize;
    let mut hi: usize = xs.len();
    while lo < hi
        invariant 0 <= lo@ && lo@ <= hi@ && hi@ <= xs@.len()
        invariant forall(k: int) 0 <= k && k < lo@ ==> xs@[k] != target
        invariant forall(k: int) hi@ <= k && k < xs@.len() ==> xs@[k] != target
        decreases hi@ - lo@
    {
        let mid: usize = lo + (hi - lo) / 2usize;
        match xs[mid].cmp(&target) {
            Ordering::Less => {
                lo = mid + 1usize;
            }
            Ordering::Equal => {
                return (mid, true);
            }
            Ordering::Greater => {
                hi = mid;
            }
        }
    }
    (lo, false)
}

// Polymorphic insertion sort verified ONCE against `trait Ord` laws!
pub sealed fn insertion_sort<'a, T: Ord + Copy>(xs: &'a mut [T])
    ensures xs@.len() == old(xs@).len()
    ensures is_sorted(xs@)
{
    let n: usize = xs.len();
    let mut i: usize = 1usize;
    while i < n
        invariant n@ == xs@.len()
        invariant 1 <= i@ && (n@ == 0 || i@ <= n@)
        invariant is_sorted_prefix(xs@, if n@ == 0 { 0 } else { i@ })
        decreases if n@ >= i@ { n@ - i@ } else { 0 }
    {
        let key: T = xs[i];
        let mut j: usize = i;
        let mut done: bool = false;
        while j > 0usize && !done
            invariant n@ == xs@.len()
            invariant 1 <= i@ && i@ < n@
            invariant 0 <= j@ && j@ <= i@
            invariant forall(a: int, b: int) 0 <= a && a <= b && b <= i@ && a != j@ && b != j@ ==> T::le(xs@[a], xs@[b])
            invariant forall(k: int) j@ < k && k <= i@ ==> T::le(key, xs@[k])
            invariant done == true ==> (j@ > 0 && T::le(xs@[j@ - 1], key))
            decreases if done { 0 } else { j@ + 1 }
        {
            let prev: usize = j - 1usize;
            let pv: T = xs[prev];
            match key.cmp(&pv) {
                Ordering::Less => {
                    xs[j] = pv;
                    j = prev;
                }
                Ordering::Equal => {
                    done = true;
                }
                Ordering::Greater => {
                    done = true;
                }
            }
        }
        xs[j] = key;
        i = i + 1usize;
    }
}

pub sealed fn call_poly_at_u64_i64_and_packet_key<'a>(
    us: &'a mut [u64],
    is: &'a mut [i64],
    keys: &'a mut [PacketKey],
    k_u: u64,
    k_i: i64,
    k_p: PacketKey,
) -> (bool, bool, bool)
    ensures forall(i: int, j: int) 0 <= i && i <= j && j < us@.len() ==> us@[i] <= us@[j]
    ensures forall(i: int, j: int) 0 <= i && i <= j && j < is@.len() ==> is@[j] <= is@[i]
    ensures is_sorted(keys@)
{
    insertion_sort(&mut *us);
    insertion_sort(&mut *is);
    insertion_sort(&mut *keys);
    let r_u = binary_search(&*us, k_u);
    let r_i = binary_search(&*is, k_i);
    let r_p = binary_search(&*keys, k_p);
    let eq_check = k_u.is_eq(&k_u);
    proof {
        assert eq_check == true;
        assert Ord::le::<u64>(1u64, 5u64);
        assert Ord::le::<i64>(5i64, 1i64);
    }
    (r_u.1, r_i.1, r_p.1)
}
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("traits_poly.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    let vcs = generate_vcs(&program, &sema, src, &interner, PtrWidth::W64);
    let rendered = vcgen::render_lean_module(&vcs);
    // Zero axioms & zero global `instance :` declarations (strict soundness!).
    assert!(
        !rendered.source.contains("axiom "),
        "trait law verification must use ZERO axioms:\n{}",
        rendered.source
    );
    assert!(
        !rendered.source.contains("\ninstance :"),
        "must never emit global `instance :` to avoid Int-erasure collisions:\n{}",
        rendered.source
    );
    assert!(
        vcs.iter().any(|vc| vc.kind == VcKind::TraitLaw),
        "expected VcKind::TraitLaw VCs to be generated"
    );

    let summary = discharge_with_lean(&vcs, &mut diags).expect("lean invocation failed");
    assert!(
        !diags.has_errors(),
        "Lean 4 verification failed:\n{}\n--- LEAN ---\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice()),
        rendered.source
    );
    assert_eq!(summary.failed_vcs, 0);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert!(summary.total_vcs >= 25);
}

#[test]
fn traits_generic_impl_wrapper_and_explicit_law_proof_block_zero_axioms() {
    let src = r#"
#[copy]
pub enum Ordering {
    Less,
    Equal,
    Greater,
}

pub trait Ord {
    spec fn le(a: Self, b: Self) -> prop;

    sealed fn cmp(&self, other: &Self) -> Ordering
        ensures result == Ordering::Less ==> (Self::le(*self, *other) && *self != *other)
        ensures result == Ordering::Equal ==> *self == *other
        ensures result == Ordering::Greater ==> (Self::le(*other, *self) && *self != *other);

    theorem law_refl(a: Self)
        ensures Self::le(a, a);

    theorem law_antisym(a: Self, b: Self)
        requires Self::le(a, b)
        requires Self::le(b, a)
        ensures a == b;

    theorem law_trans(a: Self, b: Self, c: Self)
        requires Self::le(a, b)
        requires Self::le(b, c)
        ensures Self::le(a, c);

    theorem law_total(a: Self, b: Self)
        ensures Self::le(a, b) || Self::le(b, a);
}

#[copy]
pub struct Wrapper<T: Ord + Copy> {
    pub inner: T,
}

impl Ord for u64 {
    spec fn le(a: Self, b: Self) -> prop {
        a@ <= b@
    }

    sealed fn cmp(&self, other: &Self) -> Ordering {
        if *self < *other {
            Ordering::Less
        } else if *self > *other {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }

    theorem law_trans(x: Self, y: Self, z: Self)
        requires Self::le(x, y)
        requires Self::le(y, z)
        ensures Self::le(x, z)
    {
        assert x@ <= y@;
        assert y@ <= z@;
    }
}

impl<T: Ord + Copy> Ord for Wrapper<T> {
    spec fn le(a: Self, b: Self) -> prop {
        T::le(a.inner, b.inner)
    }

    sealed fn cmp(&self, other: &Self) -> Ordering {
        self.inner.cmp(&other.inner)
    }

    theorem law_refl(a: Self)
        ensures Self::le(a, a)
    {
        assert T::le(a.inner, a.inner);
    }
}

pub sealed fn min_val<T: Ord + Copy>(a: T, b: T) -> T
    ensures T::le(result, a) && T::le(result, b)
{
    match a.cmp(&b) {
        Ordering::Less => a,
        Ordering::Equal => a,
        Ordering::Greater => b,
    }
}

pub sealed fn use_nested_wrapper(
    w1: Wrapper<Wrapper<u64>>,
    w2: Wrapper<Wrapper<u64>>,
) -> Wrapper<Wrapper<u64>>
    ensures Ord::le(result, w1) && Ord::le(result, w2)
{
    min_val(w1, w2)
}
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("traits_wrapper.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    let vcs = generate_vcs(&program, &sema, src, &interner, PtrWidth::W64);
    let rendered = vcgen::render_lean_module(&vcs);
    assert!(
        !rendered.source.contains("axiom "),
        "generic Wrapper<T> impl + explicit law proof must use ZERO axioms:\n{}",
        rendered.source
    );

    let summary = discharge_with_lean(&vcs, &mut diags).expect("lean invocation failed");
    assert!(
        !diags.has_errors(),
        "Lean 4 verification failed:\n{}\n--- LEAN ---\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice()),
        rendered.source
    );
    assert_eq!(summary.failed_vcs, 0);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert!(summary.total_vcs >= 12);
}

#[test]
fn traits_negative_bad_antisym_and_bad_cmp_emit_e0500_without_cascading() {
    // 1. Buggy `impl Ord for BadKey` ignoring `tag` violates ONLY `law_antisym` ->
    //    exactly 1 `VcKind::TraitLaw` failure (`E0500`) with ZERO cascading errors!
    let bad_antisym_src = r#"
#[copy]
pub enum Ordering {
    Less,
    Equal,
    Greater,
}

pub trait Ord {
    spec fn le(a: Self, b: Self) -> prop;

    sealed fn cmp(&self, other: &Self) -> Ordering
        ensures result == Ordering::Less ==> (Self::le(*self, *other) && *self != *other)
        ensures result == Ordering::Equal ==> *self == *other
        ensures result == Ordering::Greater ==> (Self::le(*other, *self) && *self != *other);

    theorem law_refl(a: Self)
        ensures Self::le(a, a);

    theorem law_antisym(a: Self, b: Self)
        requires Self::le(a, b)
        requires Self::le(b, a)
        ensures a == b;

    theorem law_trans(a: Self, b: Self, c: Self)
        requires Self::le(a, b)
        requires Self::le(b, c)
        ensures Self::le(a, c);

    theorem law_total(a: Self, b: Self)
        ensures Self::le(a, b) || Self::le(b, a);
}

#[copy]
pub struct BadKey {
    pub key: u64,
    pub tag: u64,
}

impl Ord for BadKey {
    // Bug: compares only `key` and ignores `tag`, violating antisymmetry!
    spec fn le(a: Self, b: Self) -> prop {
        a.key@ <= b.key@
    }

    sealed fn cmp(&self, other: &Self) -> Ordering {
        if self.key < other.key {
            Ordering::Less
        } else if self.key > other.key {
            Ordering::Greater
        } else if self.tag < other.tag {
            Ordering::Less
        } else if self.tag > other.tag {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}
"#;
    let mut sm1 = SourceMap::new();
    let file1 = sm1.add_file("bad_antisym.sgl", bad_antisym_src);
    let mut interner1 = Interner::new();
    let (prog1, mut diags1) = parse_source(file1, bad_antisym_src, &mut interner1);
    let sema1 = analyze_program(&prog1, bad_antisym_src, &interner1, &mut diags1);
    assert!(!diags1.has_errors());
    let vcs1 = generate_vcs(&prog1, &sema1, bad_antisym_src, &interner1, PtrWidth::W64);
    let summary1 = discharge_with_lean(&vcs1, &mut diags1).expect("lean invocation failed");
    assert_eq!(
        summary1.failed_vcs,
        1,
        "expected exactly 1 failing VC (law_antisym) with zero cascading errors, got:\n{}",
        DiagnosticRenderer::new(&sm1, ColorMode::Never).render_all(diags1.as_slice())
    );
    assert_eq!(diags1.as_slice().len(), 1);
    assert_eq!(diags1.as_slice()[0].code.as_deref(), Some("E0500"));
    assert!(
        diags1.as_slice()[0].message.contains("law_antisym"),
        "expected failure message to identify `law_antisym`, got: {}",
        diags1.as_slice()[0].message
    );

    // 2. Buggy `impl Ord for BadU64` whose `cmp` violates inherited trichotomy `ensures` -> E0500!
    let bad_cmp_src = r#"
#[copy]
pub enum Ordering {
    Less,
    Equal,
    Greater,
}

pub trait Ord {
    spec fn le(a: Self, b: Self) -> prop;

    sealed fn cmp(&self, other: &Self) -> Ordering
        ensures result == Ordering::Less ==> (Self::le(*self, *other) && *self != *other)
        ensures result == Ordering::Equal ==> *self == *other
        ensures result == Ordering::Greater ==> (Self::le(*other, *self) && *self != *other);

    theorem law_refl(a: Self)
        ensures Self::le(a, a);

    theorem law_antisym(a: Self, b: Self)
        requires Self::le(a, b)
        requires Self::le(b, a)
        ensures a == b;

    theorem law_trans(a: Self, b: Self, c: Self)
        requires Self::le(a, b)
        requires Self::le(b, c)
        ensures Self::le(a, c);

    theorem law_total(a: Self, b: Self)
        ensures Self::le(a, b) || Self::le(b, a);
}

#[copy]
pub struct BadU64 {
    pub val: u64,
}

impl Ord for BadU64 {
    spec fn le(a: Self, b: Self) -> prop {
        a.val@ <= b.val@
    }

    // Bug: returns `Ordering::Less` even when `self.val == other.val`!
    sealed fn cmp(&self, other: &Self) -> Ordering {
        if self.val <= other.val {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }
}
"#;
    let (summary2, diags2, sm2) = verify(bad_cmp_src);
    assert!(
        summary2.failed_vcs >= 1,
        "expected BadU64::cmp to fail inherited trichotomy postcondition"
    );
    assert!(
        diags2.iter().any(|d| d.code.as_deref() == Some("E0500")),
        "expected E0500 for BadU64::cmp, got:\n{}",
        DiagnosticRenderer::new(&sm2, ColorMode::Never).render_all(diags2.as_slice())
    );
    assert!(
        diags2.iter().all(|d| !d.message.contains("trait law")),
        "all 4 Ord laws on BadU64 are valid and must pass:\n{}",
        DiagnosticRenderer::new(&sm2, ColorMode::Never).render_all(diags2.as_slice())
    );
}

#[test]
fn traits_zero_law_struct_invariant_wf_mut_method_and_second_type_param() {
    let src = r#"
pub trait ZeroLawScore {
    spec fn score(a: Self) -> int;

    sealed fn get_score(&self) -> u64
        ensures result@ == Self::score(*self);
}

pub trait BoundedOrd {
    spec fn le(a: Self, b: Self) -> prop;

    sealed fn cmp_le(&self, other: &Self) -> bool
        ensures result == true <==> Self::le(*self, *other);

    // Law relies on `wf` carrying the struct's representation invariant (`val <= 100`)!
    theorem law_refl_and_bounded(a: Self)
        ensures Self::le(a, a);
}

pub trait Counter {
    spec fn val(a: Self) -> int;

    sealed fn bump(&mut self)
        requires Self::val(*self) < 100
        ensures Self::val(*self) == Self::val(old(*self)) + 1;
}

#[copy]
pub struct BoundedScore
    invariant self.val@ <= 100
{
    pub val: u64,
}

impl ZeroLawScore for BoundedScore {
    spec fn score(a: Self) -> int {
        a.val@
    }

    sealed fn get_score(&self) -> u64 {
        self.val
    }
}

impl BoundedOrd for BoundedScore {
    spec fn le(a: Self, b: Self) -> prop {
        a.val@ <= b.val@ && a.val@ <= 100 && b.val@ <= 100
    }

    sealed fn cmp_le(&self, other: &Self) -> bool {
        self.val <= other.val
    }
}

impl Counter for BoundedScore {
    spec fn val(a: Self) -> int {
        a.val@
    }

    sealed fn bump(&mut self) {
        self.val = self.val + 1u64;
    }
}

pub sealed fn inner_le<T: BoundedOrd + Copy>(x: T, y: T) -> bool
    ensures result == true <==> T::le(x, y)
{
    x.cmp_le(&y)
}

// `B` is at type-param index 1 while `inner_le`'s `T` is at index 0!
pub sealed fn outer_second_param<A: Copy, B: BoundedOrd + Copy>(_a: A, x: B, y: B) -> bool
    ensures result == true <==> B::le(x, y)
{
    inner_le(x, y)
}

pub sealed fn bump_in_loop<C: Counter>(c: &mut C, steps: u64)
    requires C::val(*c) + steps@ <= 100
    ensures C::val(*c) == C::val(old(*c)) + steps@
{
    let mut k: u64 = 0u64;
    while k < steps
        invariant 0 <= k@ && k@ <= steps@
        invariant C::val(*c) == C::val(old(*c)) + k@
        decreases steps@ - k@
    {
        c.bump();
        k = k + 1u64;
    }
}

pub sealed fn driver() -> (u64, bool)
    ensures result.0@ == 15
    ensures result.1 == true
{
    let mut b = BoundedScore { val: 10u64 };
    bump_in_loop(&mut b, 5u64);
    let ok = outer_second_param(0u64, b, b);
    (b.get_score(), ok)
}
"#;
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "edge-case trait test failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert!(summary.total_vcs >= 10);
}

#[test]
fn extern_c_write_ffi_proves_requires_propagates_ensures_and_rejects_bad_contracts() {
    // 1. Valid `extern "C" fn write(...)` call with `b"TLV OK\n"` proves `requires` and propagates `ensures`.
    let ok_src = r#"
extern "C" {
    fn write(fd: i32, buf: *const u8, count: usize) -> isize
        requires fd@ >= 0
        requires count@ <= 1024
        ensures result@ >= -1 && result@ <= count@;
}

pub sealed fn emit_banner() -> isize
    ensures result@ >= -1 && result@ <= 7
{
    let msg = b"TLV OK\n";
    unsafe {
        write(1i32, msg.as_ptr(), msg.len())
    }
}
"#;
    let (summary, diags, sm) = verify(ok_src);
    assert!(
        !diags.has_errors(),
        "valid extern C write failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert!(summary.total_vcs >= 3);

    // 2. Violated `requires` on `extern "C"` call fails with E0500.
    let bad_req_val_src = r#"
extern "C" {
    fn write(fd: i32, buf: *const u8, count: usize) -> isize
        requires fd@ >= 0
        requires count@ <= 1024
        ensures result@ >= -1 && result@ <= count@;
}

fn bad_fd() -> isize {
    let msg = b"TLV OK\n";
    unsafe {
        write(-1i32, msg.as_ptr(), msg.len())
    }
}
"#;
    let (bad_summary, bad_diags, _) = verify(bad_req_val_src);
    assert!(bad_summary.failed_vcs >= 1);
    assert!(
        bad_diags.iter().any(|d| d.code.as_deref() == Some("E0500")),
        "expected E0500 for violated extern requires, got: {:?}",
        bad_diags.as_slice()
    );

    // 3. Untranslatable `requires` mentioning `buf@` on `*const u8` fails strictly with E0501.
    let bad_req_ptr_src = r#"
extern "C" {
    fn write_checked_ptr(fd: i32, buf: *const u8, count: usize) -> isize
        requires buf@ != 0;
}

fn call_ptr_req() -> isize {
    let msg = b"TLV OK\n";
    unsafe {
        write_checked_ptr(1i32, msg.as_ptr(), msg.len())
    }
}
"#;
    let (u_req_summary, u_req_diags, _) = verify(bad_req_ptr_src);
    assert!(u_req_summary.failed_vcs >= 1);
    assert!(
        u_req_diags
            .iter()
            .any(|d| d.code.as_deref() == Some("E0501")),
        "expected E0501 for untranslatable extern requires mentioning raw ptr, got: {:?}",
        u_req_diags.as_slice()
    );

    // 4. Untranslatable `ensures` mentioning `buf@` on `*const u8` fails strictly with E0501 (never skipped).
    let bad_ens_ptr_src = r#"
extern "C" {
    fn write_bad_ens(fd: i32, buf: *const u8, count: usize) -> isize
        requires fd@ >= 0
        ensures result@ == buf@;
}

fn call_ptr_ens() -> isize {
    let msg = b"TLV OK\n";
    unsafe {
        write_bad_ens(1i32, msg.as_ptr(), msg.len())
    }
}
"#;
    let (u_ens_summary, u_ens_diags, _) = verify(bad_ens_ptr_src);
    assert!(u_ens_summary.failed_vcs >= 1);
    assert!(
        u_ens_diags
            .iter()
            .any(|d| d.code.as_deref() == Some("E0501")),
        "expected E0501 for untranslatable extern ensures mentioning raw ptr, got: {:?}",
        u_ens_diags.as_slice()
    );
}

#[test]
fn byte_literals_byte_strings_and_const_byte_strings_discharge() {
    let src = r#"
const HEADER: &[u8; 4] = b"SIG\x01";

spec fn starts_with_a(s: seq<int>) -> prop {
    s.len() > 0 && s[0] == b'A'@
}

pub sealed fn check_bytes() -> u8
    ensures result@ == 65
    ensures b"ABC"@[0] == 65 && b"ABC"@.len() == 3
    ensures b""@.len() == 0
    ensures HEADER@[0] == b'S'@ && HEADER@[3] == 1 && HEADER@.len() == 4
{
    let msg = b"ABC";
    assert msg@[0] == 65 && msg@[1] == 66 && msg@[2] == 67;
    assert msg@.len() == 3;
    assert starts_with_a(msg@);
    let h0: u8 = HEADER[0usize];
    let h3: u8 = HEADER[3usize];
    assert h0@ == 83 && h3@ == 1;
    let first: u8 = msg[0usize];
    let wide: u16 = (first as u16) + 10u16;
    assert wide@ == 75;
    first
}
"#;
    let (summary, diags, sm) = verify(src);
    assert!(
        !diags.has_errors(),
        "byte literals and byte strings test failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert!(summary.total_vcs >= 8);
}

#[test]
fn runtime_sub_slicing_proves_bounds_elements_u8_range_and_rejects_oob_and_spec_subslice() {
    // 1. Valid runtime sub-slicing `&buf[lo..hi]`, open bounds, inclusive bounds, struct field, and `u8` element bounds.
    let ok_src = r#"
#[copy]
struct Frame<'a> {
    payload: &'a [u8],
}

pub sealed fn parse_payload<'a>(buf: &'a [u8], lo: usize, hi: usize) -> u16
    requires lo@ <= hi@ && hi@ <= buf@.len()
    requires hi@ - lo@ >= 2
    ensures result@ == buf@[lo@] + buf@[lo@ + 1]
{
    let sub: &'a [u8] = &buf[lo..hi];
    assert sub@.len() == hi@ - lo@;
    assert sub@[0] == buf@[lo@];
    assert sub@[1] == buf@[lo@ + 1];
    let frame = Frame { payload: sub };
    let b0: u8 = frame.payload[0usize];
    let b1: u8 = frame.payload[1usize];
    assert 0 <= frame.payload@[0] && frame.payload@[0] <= 255;
    (b0 as u16) + (b1 as u16)
}

pub sealed fn open_and_inclusive_subslices<'a>(buf: &'a [u8]) -> u8
    requires buf@.len() == 4
    ensures result@ == buf@[1]
{
    let prefix: &'a [u8] = &buf[..2usize];
    let suffix: &'a [u8] = &buf[2usize..];
    let full: &'a [u8] = &buf[..];
    let incl: &'a [u8] = &buf[1usize..=2usize];
    assert prefix@.len() == 2 && suffix@.len() == 2 && full@.len() == 4;
    assert incl@.len() == 2 && incl@[0] == buf@[1] && incl@[1] == buf@[2];
    incl[0usize]
}

sealed fn zero_two<'a>(dst: &'a mut [u8])
    requires dst@.len() == 2
{
    dst[0usize] = 0u8;
    dst[1usize] = 0u8;
}

pub sealed fn mut_subslice_call<'a>(buf: &'a mut [u8])
    requires buf@.len() == 4
    ensures buf@.len() == 4
{
    zero_two(&mut buf[1usize..3usize]);
}
"#;
    let (summary, diags, sm) = verify(ok_src);
    assert!(
        !diags.has_errors(),
        "valid runtime sub-slicing failed:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert_eq!(summary.failed_vcs, 0);
    assert_eq!(summary.proved_vcs, summary.total_vcs);
    assert!(summary.total_vcs >= 15);

    // 2. Out-of-bounds `&buf[0usize..10usize]` fails with E0500.
    let oob_src = r#"
fn oob_subslice() -> u8 {
    let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let bad: &[u8] = &buf[0usize..10usize];
    bad[0usize]
}
"#;
    let (oob_summary, oob_diags, _) = verify(oob_src);
    assert!(oob_summary.failed_vcs >= 1);
    assert!(
        oob_diags.iter().any(|d| d.code.as_deref() == Some("E0500")),
        "expected E0500 for OOB runtime sub-slice, got: {:?}",
        oob_diags.as_slice()
    );

    // 3. Inverted range `&buf[3usize..1usize]` fails with E0500.
    let inv_src = r#"
fn inverted_subslice() {
    let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let _bad: &[u8] = &buf[3usize..1usize];
}
"#;
    let (inv_summary, inv_diags, _) = verify(inv_src);
    assert!(inv_summary.failed_vcs >= 1);
    assert!(
        inv_diags.iter().any(|d| d.code.as_deref() == Some("E0500")),
        "expected E0500 for inverted runtime sub-slice, got: {:?}",
        inv_diags.as_slice()
    );

    // 4. Spec-mode `xs@[0..1]` MUST continue returning E0501.
    let spec_subslice_src = r#"
sealed fn spec_subslice<'a>(xs: &'a [u8]) -> u8
    requires xs@.len() >= 2
    ensures xs@[0..1].len() == 1
{
    xs[0usize]
}
"#;
    let (spec_summary, spec_diags, _) = verify(spec_subslice_src);
    assert!(spec_summary.failed_vcs >= 1);
    assert!(
        spec_diags
            .iter()
            .any(|d| d.code.as_deref() == Some("E0501")),
        "expected E0501 for spec-mode xs@[0..1], got: {:?}",
        spec_diags.as_slice()
    );
}

#[test]
fn unsafe_raw_pointer_soundness_havocs_mut_vars_and_allows_safe_deref_and_ptr_cast() {
    // 1. Direct write through `*mut u8` MUST havoc `arr` so `assert arr@[0] == 0` fails with E0500!
    let direct_write_src = r#"
fn bad_raw_write() {
    let mut arr: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let p: *mut u8 = arr.as_mut_ptr();
    unsafe {
        *p = 99u8;
    }
    assert arr@[0] == 0;
}
"#;
    let (dw_summary, dw_diags, _) = verify(direct_write_src);
    assert_eq!(dw_summary.failed_vcs, 1);
    assert!(
        dw_diags.iter().any(|d| d.code.as_deref() == Some("E0500")),
        "expected E0500 after raw *mut write, got: {:?}",
        dw_diags.as_slice()
    );

    // 2. Write through `*(p.add(i))` inside a `while` loop MUST havoc `arr` after the loop (E0500)!
    let loop_write_src = r#"
fn bad_loop_raw_write() {
    let mut arr: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let p: *mut u8 = arr.as_mut_ptr();
    let mut i: usize = 0usize;
    while i < 4usize
        invariant i@ <= 4
        decreases 4 - i@
    {
        unsafe {
            *(p.add(i)) = 99u8;
        }
        i += 1usize;
    }
    assert arr@[0] == 0;
}
"#;
    let (lw_summary, lw_diags, _) = verify(loop_write_src);
    assert!(lw_summary.failed_vcs >= 1);
    assert!(
        lw_diags.iter().any(|d| d.code.as_deref() == Some("E0500")),
        "expected E0500 after loop raw *mut write, got: {:?}",
        lw_diags.as_slice()
    );

    // 3. Passing `*mut u8` to an `extern "C"` call MUST havoc `arr` (E0500)!
    let extern_mut_src = r#"
extern "C" {
    fn fill_buf(dst: *mut u8, n: usize)
        requires n@ <= 4;
}

fn bad_extern_mut_ptr() {
    let mut arr: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let p: *mut u8 = arr.as_mut_ptr();
    unsafe {
        fill_buf(p, 4usize);
    }
    assert arr@[0] == 0;
}
"#;
    let (em_summary, em_diags, _) = verify(extern_mut_src);
    assert_eq!(em_summary.failed_vcs, 1);
    assert!(
        em_diags.iter().any(|d| d.code.as_deref() == Some("E0500")),
        "expected E0500 after extern *mut call, got: {:?}",
        em_diags.as_slice()
    );

    // 4. Positive raw pointer operations: `*const u8` deref gets `u8` bounds, `ptr.add(offset)`
    //    checks offset VCs, `p as usize` / `p as isize` produce bounded integers without E0501,
    //    and `arr@.len() == 4` survives raw `*mut` write.
    let ok_unsafe_src = r#"
pub sealed fn safe_raw_ops() -> u16
    ensures result@ <= 256
{
    let mut arr: [u8; 4] = [10u8, 20u8, 30u8, 40u8];
    let p_mut: *mut u8 = arr.as_mut_ptr();
    let p_const: *const u8 = arr.as_ptr();
    let addr_u: usize = p_const as usize;
    let addr_i: isize = p_mut as isize;
    assert addr_u@ >= 0;
    assert addr_i@ >= -9223372036854775808;
    unsafe {
        *p_mut = 77u8;
        let q: *const u8 = p_const.add(1usize);
        let loaded: u8 = *q;
        assert arr@.len() == 4;
        (loaded as u16) + 1u16
    }
}
"#;
    let (ok_summary, ok_diags, ok_sm) = verify(ok_unsafe_src);
    assert!(
        !ok_diags.has_errors(),
        "valid unsafe raw pointer ops failed:\n{}",
        DiagnosticRenderer::new(&ok_sm, ColorMode::Never).render_all(ok_diags.as_slice())
    );
    assert_eq!(ok_summary.failed_vcs, 0);
    assert_eq!(ok_summary.proved_vcs, ok_summary.total_vcs);
    assert!(ok_summary.total_vcs >= 4);
}

fn verify_with_options(
    src: &str,
    opts: &VerifyOptions,
) -> (DischargeReport, DiagnosticBag, SourceMap) {
    let mut sm = SourceMap::new();
    let file = sm.add_file("test.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, &sm, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema failed before vcgen:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    let vcs = generate_vcs(&program, &sema, &sm, &interner, PtrWidth::W64);
    let report = discharge_with_lean_options(&vcs, Some(&sm), opts, &mut diags)
        .expect("lean invocation failed");
    (report, diags, sm)
}

#[test]
fn incremental_vc_disk_cache_cold_warm_partial_invalidation_no_cache_and_never_caches_failures() {
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    static CACHE_TEST_SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = CACHE_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let cache_dir: PathBuf = std::env::temp_dir().join(format!(
        "sigillum_vcgen_cache_test_{}_{seq}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&cache_dir);

    let base_src = r#"
pub sealed fn f1(x: u64) -> u64
    requires x@ <= 100
    ensures result@ == x@ + 1
{
    x + 1u64
}

pub sealed fn f2(y: u64) -> u64
    requires y@ <= 200
    ensures result@ == y@ + 2
{
    y + 2u64
}

pub sealed fn f3(z: u64) -> u64
    requires z@ <= 300
    ensures result@ == z@ + 3
{
    z + 3u64
}
"#;

    let cached_opts = VerifyOptions {
        jobs: 2,
        use_cache: true,
        cache_dir: Some(cache_dir.clone()),
        dump_lean: false,
        timings: true,
    };

    // 1. Cold run: 0 units cached, all proved.
    let (cold, cold_diags, cold_sm) = verify_with_options(base_src, &cached_opts);
    assert!(
        !cold_diags.has_errors(),
        "cold run failed:\n{}",
        DiagnosticRenderer::new(&cold_sm, ColorMode::Never).render_all(cold_diags.as_slice())
    );
    assert_eq!(cold.summary.failed_vcs, 0);
    assert_eq!(cold.total_units, 3);
    assert_eq!(cold.cached_units, 0);
    assert!(cold.units.iter().all(|u| u.status == UnitStatus::Proved));

    // 2. Warm run: all 3 units cached.
    let (warm, warm_diags, _) = verify_with_options(base_src, &cached_opts);
    assert!(!warm_diags.has_errors());
    assert_eq!(warm.summary, cold.summary);
    assert_eq!(warm.total_units, 3);
    assert_eq!(warm.cached_units, warm.total_units);
    assert!(warm.units.iter().all(|u| u.status == UnitStatus::Cached));

    // 3. Edit ONLY `f1` adding a new VC -> ONLY `f1` is Proved; sibling `f2` and `f3` stay Cached!
    let edited_src = r#"
pub sealed fn f1(x: u64) -> u64
    requires x@ <= 100
    ensures result@ == x@ + 1
{
    assert x@ <= 100;
    x + 1u64
}

pub sealed fn f2(y: u64) -> u64
    requires y@ <= 200
    ensures result@ == y@ + 2
{
    y + 2u64
}

pub sealed fn f3(z: u64) -> u64
    requires z@ <= 300
    ensures result@ == z@ + 3
{
    z + 3u64
}
"#;
    let (edited, edited_diags, edited_sm) = verify_with_options(edited_src, &cached_opts);
    assert!(
        !edited_diags.has_errors(),
        "edited run failed:\n{}",
        DiagnosticRenderer::new(&edited_sm, ColorMode::Never).render_all(edited_diags.as_slice())
    );
    assert_eq!(edited.summary.failed_vcs, 0);
    assert_eq!(edited.total_units, 3);
    assert_eq!(edited.cached_units, 2);
    let f1_unit = edited.units.iter().find(|u| u.name == "f1").unwrap();
    let f2_unit = edited.units.iter().find(|u| u.name == "f2").unwrap();
    let f3_unit = edited.units.iter().find(|u| u.name == "f3").unwrap();
    assert_eq!(f1_unit.status, UnitStatus::Proved);
    assert_eq!(f2_unit.status, UnitStatus::Cached);
    assert_eq!(f3_unit.status, UnitStatus::Cached);

    // 4. `--no-cache` (`use_cache: false`) -> 0 units cached.
    let no_cache_opts = VerifyOptions {
        jobs: 2,
        use_cache: false,
        cache_dir: Some(cache_dir.clone()),
        dump_lean: false,
        timings: true,
    };
    let (no_cache, no_cache_diags, _) = verify_with_options(edited_src, &no_cache_opts);
    assert!(!no_cache_diags.has_errors());
    assert_eq!(no_cache.cached_units, 0);
    assert!(
        no_cache
            .units
            .iter()
            .all(|u| u.status == UnitStatus::Proved)
    );

    // 5. Failing program must NEVER be cached across repeated runs.
    let failing_src = r#"
pub fn bad_overflow(a: u64, b: u64) -> u64 {
    a + b
}
"#;
    let (fail1, fail1_diags, _) = verify_with_options(failing_src, &cached_opts);
    assert!(fail1.summary.failed_vcs >= 1);
    assert!(fail1_diags.has_errors());
    assert_eq!(fail1.cached_units, 0);
    assert_eq!(fail1.units[0].status, UnitStatus::Failed);

    let (fail2, fail2_diags, _) = verify_with_options(failing_src, &cached_opts);
    assert_eq!(fail2.summary, fail1.summary);
    assert!(fail2_diags.has_errors());
    assert_eq!(fail2.cached_units, 0);
    assert_eq!(fail2.units[0].status, UnitStatus::Failed);

    let _ = std::fs::remove_dir_all(&cache_dir);
}

#[test]
fn parallel_vs_sequential_discharge_is_equivalent_with_traits_and_post_decls() {
    let passing_src = r#"
pub trait PreOrd {
    spec fn le(a: Self, b: Self) -> prop;

    theorem law_refl(a: Self)
        ensures Self::le(a, a);

    theorem law_trans(a: Self, b: Self, c: Self)
        requires Self::le(a, b)
        requires Self::le(b, c)
        ensures Self::le(a, c);
}

impl PreOrd for u64 {
    spec fn le(a: Self, b: Self) -> prop {
        a@ <= b@
    }
}

pub sealed fn uses_trait(a: u64, b: u64) -> u64
    requires PreOrd::le(a, b)
    requires b@ <= 50
    ensures result@ == a@ + 1
{
    a + 1u64
}

pub sealed fn independent_a(x: u64) -> u64
    requires x@ <= 10
    ensures result@ == x@ + 5
{
    x + 5u64
}

pub sealed fn independent_b(y: u64) -> u64
    requires y@ <= 20
    ensures result@ == y@ + 7
{
    y + 7u64
}
"#;

    let seq_opts = VerifyOptions {
        jobs: 1,
        use_cache: false,
        cache_dir: None,
        dump_lean: false,
        timings: false,
    };
    let par_opts = VerifyOptions {
        jobs: 4,
        use_cache: false,
        cache_dir: None,
        dump_lean: false,
        timings: false,
    };

    let (seq_pass, seq_pass_diags, seq_sm) = verify_with_options(passing_src, &seq_opts);
    let (par_pass, par_pass_diags, _) = verify_with_options(passing_src, &par_opts);
    assert!(
        !seq_pass_diags.has_errors(),
        "passing trait program failed:\n{}",
        DiagnosticRenderer::new(&seq_sm, ColorMode::Never).render_all(seq_pass_diags.as_slice())
    );
    assert_eq!(seq_pass.summary, par_pass.summary);
    assert_eq!(seq_pass_diags, par_pass_diags);
    assert_eq!(seq_pass.total_units, 4);
    assert_eq!(par_pass.total_units, 4);

    // Failing multi-function program with a failing trait law AND failing sibling function.
    // Must produce identical diagnostics in identical order with zero duplicate/cascading trait law errors.
    let failing_src = r#"
pub trait BadPreOrd {
    spec fn le(a: Self, b: Self) -> prop;

    theorem law_refl(a: Self)
        ensures Self::le(a, a);
}

impl BadPreOrd for u64 {
    spec fn le(a: Self, b: Self) -> prop {
        a@ < b@
    }
}

pub sealed fn uses_bad_trait_ok(a: u64, b: u64) -> u64
    requires BadPreOrd::le(a, b)
    requires b@ <= 50
    ensures result@ <= 50
{
    a
}

pub sealed fn failing_sibling_1(a: u64, b: u64) -> u64 {
    a + b
}

pub sealed fn failing_sibling_2(x: u64) -> u64
    ensures result@ == x@ + 1
{
    x
}
"#;

    let (seq_fail, seq_fail_diags, _) = verify_with_options(failing_src, &seq_opts);
    let (par_fail, par_fail_diags, _) = verify_with_options(failing_src, &par_opts);

    assert_eq!(seq_fail.summary, par_fail.summary);
    assert_eq!(seq_fail_diags, par_fail_diags);
    // Exactly 1 trait law error (no cascading duplicates from `uses_bad_trait_ok`) + 2 sibling errors.
    assert_eq!(seq_fail.summary.failed_vcs, 3);
    assert_eq!(seq_fail_diags.error_count(), 3);
    assert_eq!(
        seq_fail_diags
            .iter()
            .filter(|d| d.message.contains("trait law"))
            .count(),
        1,
        "expected exactly one trait law diagnostic without cascading duplicates, got: {:?}",
        seq_fail_diags.as_slice()
    );
}

#[test]
fn enriched_e0500_diagnostics_include_obligation_snippet_hint_and_lean_goal() {
    let opts = VerifyOptions {
        jobs: 2,
        use_cache: false,
        cache_dir: None,
        dump_lean: false,
        timings: false,
    };

    let cases: &[(&str, &str, &str)] = &[
        (
            "Postcondition",
            "failed obligation (postcondition):",
            r#"
pub sealed fn bad_post(x: u64) -> u64
    ensures result@ == x@ + 1
{
    x
}
"#,
        ),
        (
            "ArithOverflow",
            "failed obligation (arithmetic overflow):",
            r#"
pub fn bad_arith(a: u64, b: u64) -> u64 {
    a + b
}
"#,
        ),
        (
            "SliceBounds",
            "failed obligation (slice bounds):",
            r#"
pub fn bad_index<'a>(xs: &'a [u64], i: usize) -> u64 {
    xs[i]
}
"#,
        ),
        (
            "LoopInvariantPreserve",
            "failed obligation (loop invariant preservation):",
            r#"
pub fn bad_loop(n: usize)
    requires n@ <= 10
{
    let mut i: usize = 0usize;
    while i < n
        invariant i@ == 0
        decreases n@ - i@
    {
        i += 1usize;
    }
}
"#,
        ),
        (
            "TypeInvariant",
            "failed obligation (type invariant):",
            r#"
pub struct Small
    invariant self.val@ < 10
{
    val: u64,
}

pub fn make_bad_small() -> Small {
    Small { val: 42u64 }
}
"#,
        ),
        (
            "TraitLaw",
            "failed obligation (trait law):",
            r#"
pub trait Refl {
    spec fn rel(a: Self, b: Self) -> prop;
    theorem law_refl(a: Self)
        ensures Self::rel(a, a);
}

impl Refl for u64 {
    spec fn rel(a: Self, b: Self) -> prop {
        a@ < b@
    }
}
"#,
        ),
    ];

    for &(case_name, expected_cat, src) in cases {
        let (report, diags, _) = verify_with_options(src, &opts);
        assert!(
            report.summary.failed_vcs >= 1,
            "{case_name}: expected at least 1 failed VC"
        );
        let e0500 = diags
            .iter()
            .find(|d| {
                d.code.as_deref() == Some("E0500")
                    && d.notes.iter().any(|n| n.starts_with(expected_cat))
            })
            .unwrap_or_else(|| {
                panic!(
                    "{case_name}: expected E0500 with `{expected_cat}`, got: {:?}",
                    diags.as_slice()
                )
            });

        assert!(
            e0500.message.starts_with("verification condition failed:"),
            "{case_name}: unexpected E0500 message: {}",
            e0500.message
        );
        let ob_idx = e0500
            .notes
            .iter()
            .position(|n| n.starts_with(expected_cat))
            .expect("obligation note");
        let hint_idx = e0500
            .notes
            .iter()
            .position(|n| n.starts_with("hint: "))
            .expect("hint note");
        let goal_idx = e0500
            .notes
            .iter()
            .position(|n| n.starts_with("unproved Lean 4 goal: "))
            .expect("lean goal note");
        assert!(
            ob_idx < hint_idx && hint_idx < goal_idx && goal_idx == e0500.notes.len() - 1,
            "{case_name}: expected notes order [failed obligation, hint, unproved Lean 4 goal], got: {:?}",
            e0500.notes
        );
    }
}
