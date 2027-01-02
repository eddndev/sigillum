use diagnostics::{ColorMode, DiagnosticBag, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use parser::parse_source;
use sema::{PtrWidth, analyze_program};
use vcgen::{DischargeSummary, VcKind, discharge_with_lean, generate_vcs};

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
    // 1. Untranslatable `assert` using sequence element indexing (`xs@[0]`).
    let bad_assert = r#"
fn unsupp_assert<'a>(xs: &'a [u64])
    requires xs@.len() > 0
{
    assert xs@[0] == 0;
}
"#;
    let (s, d, _) = verify(bad_assert);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.has_errors());
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));

    // 2. Untranslatable `ensures` using an uninterpreted `spec fn`.
    let bad_ensures = r#"
spec fn opaque_pred(x: int) -> prop {
    x == 0
}

sealed fn unsupp_ensures(x: u64) -> u64
    ensures opaque_pred(result@)
{
    x
}
"#;
    let (s, d, _) = verify(bad_ensures);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.has_errors());
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));

    // 3. Untranslatable callee `requires` at call site must emit E0501, never skip!
    let bad_call_req = r#"
spec fn opaque_pred(x: int) -> prop {
    x == 0
}

sealed fn needs_opaque(x: u64) -> u64
    requires opaque_pred(x@)
{
    x
}

fn caller_of_opaque() -> u64 {
    needs_opaque(1u64)
}
"#;
    let (s, d, _) = verify(bad_call_req);
    assert_eq!(s.failed_vcs, 1);
    assert!(d.has_errors());
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));

    // 4. Untranslatable loop invariant must emit E0501.
    let bad_inv = r#"
fn unsupp_inv<'a>(buf: &'a mut [u8], n: usize)
    requires n@ <= buf@.len()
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
"#;
    let (s, d, _) = verify(bad_inv);
    assert!(s.failed_vcs >= 2);
    assert!(d.has_errors());
    assert!(d.iter().any(|diag| diag.code.as_deref() == Some("E0501")));
}
