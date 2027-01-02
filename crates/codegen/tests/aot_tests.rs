use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use codegen::{AotOptions, compile_aot, compile_aot_with_options, emit_llvm_ir, host_target_spec};
use diagnostics::{ColorMode, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use mir::{DEFAULT_STEP_BUDGET, MirValue, erase_and_lower, eval_fn, eval_fn_with_io};
use parser::parse_source;
use sema::{PtrWidth, analyze_program};
use vcgen::{discharge_with_lean, generate_vcs};

static BIN_COUNTER: AtomicU64 = AtomicU64::new(0);

fn assert_mir_matches_aot(src: &str, opt_level: u8) -> (MirValue, String) {
    let mut sm = SourceMap::new();
    let file = sm.add_file("diff.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema errors:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );

    let mir_prog = erase_and_lower(&program, &sema, src, &interner, PtrWidth::W64);
    let oracle_val = eval_fn(&mir_prog, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");

    let seq = BIN_COUNTER.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("sigillum_diff_bin_{}_{seq}", std::process::id()));
    let ll = compile_aot(&mir_prog, &out_bin, opt_level).expect("clang AOT failed");

    let status = Command::new(&out_bin)
        .status()
        .expect("failed to execute native ELF binary");
    let _ = std::fs::remove_file(&out_bin);

    let expected_exit = match oracle_val {
        MirValue::Void => 0,
        MirValue::Bool(b) => i32::from(b),
        MirValue::Int(n) => n.rem_euclid(256) as i32,
        MirValue::Ptr(_)
        | MirValue::Slice { .. }
        | MirValue::Array(_)
        | MirValue::Tuple(_)
        | MirValue::Struct(_, _)
        | MirValue::Enum { .. } => 0,
    };
    assert_eq!(
        status.code(),
        Some(expected_exit),
        "MIR oracle `{oracle_val:?}` (exit {expected_exit}) disagreed with Clang -O{opt_level} binary exit {:?}\nLLVM IR:\n{ll}",
        status.code()
    );

    (oracle_val, ll)
}

#[test]
fn full_pipeline_lean_verified_mir_oracle_matches_clang_aot_native_binary() {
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

sealed fn sum_to(n: u64) -> u64
    requires n@ <= 100
{
    let mut i: u64 = 0u64;
    let mut acc: u64 = 0u64;
    while i < n
        invariant 0 <= i@ && i@ <= n@
        invariant 0 <= acc@ && acc@ <= i@ * 100
        decreases n@ - i@
    {
        i = i + 1u64;
        acc = acc + i;
    }
    acc
}

pub sealed fn main() -> u64 {
    let mut total: u64 = 10u64;
    saturating_accum(&mut total, 15u64, 100u64); // 25
    saturating_accum(&mut total, 90u64, 42u64);  // clamped to 42
    let bonus: u64 = sum_to(5u64);               // 1+2+3+4+5 = 15
    total.wrapping_add(bonus)                    // 42 + 15 = 57
}
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("pipeline.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema errors:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );

    // 1. Live Lean 4 VC discharge!
    let vcs = generate_vcs(&program, &sema, src, &interner, PtrWidth::W64);
    let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
    assert!(
        !diags.has_errors(),
        "VC errors:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    assert!(summary.proved_vcs > 0);

    // 2. Proof erasure -> MIR + MIR reference interpreter oracle!
    let mir_prog = erase_and_lower(&program, &sema, src, &interner, PtrWidth::W64);
    let oracle_val = eval_fn(&mir_prog, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(oracle_val, MirValue::Int(57));

    // 3. Emit LLVM IR (with `nuw` flags!) & compile native ELF binary via Clang -O2!
    let seq = BIN_COUNTER.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("sigillum_test_bin_{}_{seq}", std::process::id()));
    let ll = compile_aot(&mir_prog, &out_bin, 2).expect("clang AOT failed");
    assert!(
        ll.contains("add nuw i64"),
        "expected verified `add nuw i64` in LLVM IR:\n{ll}"
    );
    assert!(
        ll.contains("sub nuw i64"),
        "expected verified `sub nuw i64` in LLVM IR:\n{ll}"
    );

    // 4. Execute the real native binary and assert differential parity with MIR oracle!
    let status = Command::new(&out_bin)
        .status()
        .expect("failed to run native binary");
    let _ = std::fs::remove_file(&out_bin);
    assert_eq!(status.code(), Some(57));
}

#[test]
fn differential_verified_nuw_nsw_and_wrapping_modular_wrap() {
    let src = r#"
fn checked_u8(a: u8, b: u8) -> u8 {
    a + b
}

fn checked_i64(a: i64, b: i64) -> i64 {
    a + b
}

fn wrap_u8_add(a: u8, b: u8) -> u8 {
    a.wrapping_add(b)
}

fn wrap_u8_sub(a: u8, b: u8) -> u8 {
    a.wrapping_sub(b)
}

fn wrap_u8_mul(a: u8, b: u8) -> u8 {
    a.wrapping_mul(b)
}

pub fn main() -> u8 {
    let wrapped_zero: u8 = wrap_u8_add(255u8, 1u8);  // 0
    let wrapped_max: u8 = wrap_u8_sub(0u8, 1u8);     // 255
    let wrapped_mul: u8 = wrap_u8_mul(16u8, 16u8);   // 0
    let nuw_part: u8 = checked_u8(20u8, 13u8);       // 33
    let nsw_part: i64 = checked_i64(50i64, -10i64);  // 40
    let check_max: u8 = if wrapped_max == 255u8 { 1u8 } else { 0u8 };
    wrapped_zero + wrapped_mul + nuw_part + (nsw_part as u8) + check_max
}
"#;

    let (oracle, ll) = assert_mir_matches_aot(src, 2);
    assert_eq!(oracle, MirValue::Int(74));

    // Verified ops must emit `nuw`/`nsw`, while `wrapping_*` must omit them!
    assert!(ll.contains("add nuw i8"), "missing `add nuw i8`:\n{ll}");
    assert!(ll.contains("add nsw i64"), "missing `add nsw i64`:\n{ll}");
    assert!(ll.contains("= add i8 "), "missing wrapping `add i8`:\n{ll}");
    assert!(ll.contains("= sub i8 "), "missing wrapping `sub i8`:\n{ll}");
    assert!(ll.contains("= mul i8 "), "missing wrapping `mul i8`:\n{ll}");
}

#[test]
fn differential_signed_arithmetic_negation_sdiv_srem_ashr_and_comparisons() {
    let src = r#"
fn compute_signed(x: i64, y: i64, shift: u32) -> i64 {
    let neg_x: i64 = -x;               // 45
    let diff: i64 = neg_x - y;         // 45 - (-15) = 60
    let quot: i64 = -35i64 / 6i64;     // -5
    let rem: i64 = -35i64 % 6i64;      // -5
    let shifted: i64 = -32i64 >> shift; // -8
    let cmp_bonus: i64 = if x < y && 0 > x && y < 0i64 { 10i64 } else { 0i64 };
    diff + quot + rem + shifted + cmp_bonus
}

pub fn main() -> i64 {
    // 60 + (-5) + (-5) + (-8) + 10 = 52
    compute_signed(-45i64, -15i64, 2u32)
}
"#;

    let (oracle, ll) = assert_mir_matches_aot(src, 2);
    assert_eq!(oracle, MirValue::Int(52));

    assert!(ll.contains("sub nsw i64"), "missing `sub nsw i64`:\n{ll}");
    assert!(ll.contains("sdiv i64"), "missing `sdiv i64`:\n{ll}");
    assert!(ll.contains("srem i64"), "missing `srem i64`:\n{ll}");
    assert!(ll.contains("ashr i64"), "missing `ashr i64`:\n{ll}");
    assert!(ll.contains("icmp slt i64"), "missing `icmp slt i64`:\n{ll}");
}

#[test]
fn differential_short_circuit_and_or() {
    let src = r#"
fn tick(counter: &mut u64, ret: bool) -> bool {
    *counter += 1u64;
    ret
}

fn guarded_eval(zero: u64) -> u64 {
    let mut ticks: u64 = 0u64;
    // RHS division by zero MUST NOT execute on either MIR or Clang -O2 native binary!
    let a: bool = (zero != 0u64) && (100u64 / zero == 1u64);
    let b: bool = (zero == 0u64) || (100u64 / zero == 1u64);

    let c: bool = false && tick(&mut ticks, true);
    let d: bool = true || tick(&mut ticks, false);
    let e: bool = true && tick(&mut ticks, true);
    let f: bool = false || tick(&mut ticks, true);
    let g: bool = true && tick(&mut ticks, false);

    let mut res: u64 = ticks * 10u64;
    if !a && b && !c && d && e && f && !g {
        res += 9u64;
    }
    res
}

pub fn main() -> u64 {
    guarded_eval(0u64)
}
"#;

    let (oracle, _ll) = assert_mir_matches_aot(src, 2);
    // ticks = 3 (e, f, g) => 30 + 9 = 39
    assert_eq!(oracle, MirValue::Int(39));
}

#[test]
fn differential_loops_break_continue_and_nested_if_else_if() {
    let src = r#"
fn bucket(x: u64) -> u64 {
    if x < 3u64 {
        return 1u64;
    } else if x < 6u64 {
        return 2u64;
    } else if x < 9u64 {
        return 3u64;
    } else {
        return 4u64;
    }
}

fn search_loop() -> u64 {
    let mut k: u64 = 1u64;
    loop {
        if k * k > 50u64 {
            return k;
        }
        k += 1u64;
    }
    0u64
}

pub fn main() -> u64 {
    let mut i: u64 = 0u64;
    let mut total: u64 = 0u64;
    while i < 20u64 {
        i += 1u64;
        if i % 3u64 == 0u64 {
            continue;
        }
        if i > 10u64 {
            break;
        }
        total += bucket(i);
    }
    // i visited (non-multiples of 3 up to 10):
    // 1->1, 2->1, 4->2, 5->2, 7->3, 8->3, 10->4 => total = 16
    // search_loop: 8 (8*8=64 > 50)
    // result = 24
    total + search_loop()
}
"#;

    let (oracle, ll) = assert_mir_matches_aot(src, 2);
    assert_eq!(oracle, MirValue::Int(24));
    assert!(
        ll.contains("unreachable"),
        "expected `unreachable` terminator for no-break `loop`:\n{ll}"
    );
}

#[test]
fn differential_multiple_mut_pointers_across_calls() {
    let src = r#"
fn swap_and_step(a: &mut u64, b: &mut u64) {
    let tmp: u64 = *a;
    *a = *b;
    *b = tmp;
    *a += 3u64;
    *b *= 2u64;
}

fn pipeline(x: &mut u64, y: &mut u64, z: &mut u64) {
    swap_and_step(&mut *x, &mut *y);
    swap_and_step(&mut *y, &mut *z);
    *z -= 1u64;
}

pub fn main() -> u64 {
    let mut a: u64 = 4u64;
    let mut b: u64 = 7u64;
    let mut c: u64 = 5u64;
    pipeline(&mut a, &mut b, &mut c);
    // After swap_and_step(a=4, b=7): a = 7+3 = 10, b = 4*2 = 8
    // After swap_and_step(b=8, c=5): b = 5+3 = 8, c = 8*2 = 16
    // After c -= 1: c = 15
    // a + b + c = 10 + 8 + 15 = 33
    a + b + c
}
"#;

    let (oracle, _ll) = assert_mir_matches_aot(src, 2);
    assert_eq!(oracle, MirValue::Int(33));
}

#[test]
fn differential_integer_casts_and_shifts_across_widths() {
    let src = r#"
fn mix_casts(s8: i8, u8v: u8, sh: u32) -> u64 {
    let sext_val: i64 = s8 as i64;          // -2
    let zext_val: i64 = u8v as i64;         // 240
    let trunc_u16: u16 = 0x0105u64 as u16;  // 261
    let trunc_u8: u8 = trunc_u16 as u8;     // 5
    let lshr_u8: u8 = u8v >> sh;            // 240 >> 3 = 30
    let shl_u64: u64 = (trunc_u8 as u64) << sh; // 5 << 3 = 40
    let b_ext: u64 = (sext_val == -2i64 && zext_val == 240i64) as u64; // 1
    (lshr_u8 as u64) + shl_u64 + b_ext
}

pub fn main() -> u64 {
    // 30 + 40 + 1 = 71
    mix_casts(-2i8, 240u8, 3u32)
}
"#;

    let (oracle, ll) = assert_mir_matches_aot(src, 2);
    assert_eq!(oracle, MirValue::Int(71));

    assert!(ll.contains("sext i8"), "missing `sext i8`:\n{ll}");
    assert!(ll.contains("zext i8"), "missing `zext i8`:\n{ll}");
    assert!(ll.contains("zext i1"), "missing `zext i1`:\n{ll}");
    assert!(ll.contains("lshr i8"), "missing `lshr i8`:\n{ll}");
    assert!(ll.contains("shl i64"), "missing `shl i64`:\n{ll}");
}

#[test]
fn differential_lean_verified_zero_prefix_native_elf() {
    let example_src = include_str!("../../../examples/zero_prefix.sgl");

    // 1. Live Lean 4 VC discharge on the unmodified `examples/zero_prefix.sgl`.
    {
        let mut sm = SourceMap::new();
        let file = sm.add_file("zero_prefix.sgl", example_src);
        let mut interner = Interner::new();
        let (program, mut diags) = parse_source(file, example_src, &mut interner);
        let sema = analyze_program(&program, example_src, &interner, &mut diags);
        assert!(
            !diags.has_errors(),
            "sema errors:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        let vcs = generate_vcs(&program, &sema, example_src, &interner, PtrWidth::W64);
        let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
        assert!(
            !diags.has_errors(),
            "VC errors:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        assert!(summary.proved_vcs > 0);
    }

    // 2. Append a `main()` driver calling `zero_prefix` on both full array coercion and sub-slice.
    let full_src = format!(
        "{example_src}\n\
pub fn main() -> u64 {{
    let mut buf: [u8; 8] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8];
    zero_prefix(&mut buf, 5usize);
    // Remaining bytes: [0, 0, 0, 0, 0, 6, 7, 8] => sum = 21
    let mut sum1: u64 = 0u64;
    let mut i: usize = 0usize;
    while i < buf.len() {{
        sum1 += buf[i] as u64;
        i += 1usize;
    }}
    zero_prefix(&mut buf[5usize..8usize], 2usize);
    // Remaining bytes: [0, 0, 0, 0, 0, 0, 0, 8] => sum = 8
    let mut sum2: u64 = 0u64;
    let mut j: usize = 0usize;
    while j < buf.len() {{
        sum2 += buf[j] as u64;
        j += 1usize;
    }}
    sum1 + sum2
}}
"
    );

    let (oracle, ll) = assert_mir_matches_aot(&full_src, 2);
    assert_eq!(oracle, MirValue::Int(29));
    assert!(
        ll.contains("getelementptr inbounds i8"),
        "expected bounds-check-free `getelementptr inbounds i8` in LLVM IR:\n{ll}"
    );
    assert!(
        ll.contains("{ ptr, i64 }"),
        "expected slice fat pointer `{{ ptr, i64 }}` in LLVM IR:\n{ll}"
    );
}

#[test]
fn differential_binary_search_example_native_elf() {
    let example_src = include_str!("../../../examples/binary_search.sgl");
    let full_src = format!(
        "{example_src}\n\
pub fn main() -> u64 {{
    let arr: [u64; 6] = [10u64, 20u64, 30u64, 40u64, 50u64, 60u64];

    // Full-slice hits & misses
    let h0: (usize, bool) = binary_search(&arr, 10u64); // (0, true)
    let h3: (usize, bool) = binary_search(&arr, 40u64); // (3, true)
    let h5: (usize, bool) = binary_search(&arr, 60u64); // (5, true)
    let m_low: (usize, bool) = binary_search(&arr, 5u64);  // (0, false)
    let m_mid: (usize, bool) = binary_search(&arr, 35u64); // (3, false)
    let m_hi: (usize, bool) = binary_search(&arr, 99u64);  // (6, false)

    // Sub-slice `&arr[1usize..5usize]` == [20, 30, 40, 50]
    let sub: &[u64] = &arr[1usize..5usize];
    let sh: (usize, bool) = binary_search(sub, 40u64);  // (2, true)
    let sm: (usize, bool) = binary_search(sub, 10u64);  // (0, false)
    let sm2: (usize, bool) = binary_search(sub, 55u64); // (4, false)

    let mut score: u64 = 0u64;
    if h0.1 && h0.0 == 0usize {{ score += 1u64; }}
    if h3.1 && h3.0 == 3usize {{ score += 2u64; }}
    if h5.1 && h5.0 == 5usize {{ score += 4u64; }}
    if !m_low.1 && m_low.0 == 0usize {{ score += 8u64; }}
    if !m_mid.1 && m_mid.0 == 3usize {{ score += 16u64; }}
    if !m_hi.1 && m_hi.0 == 6usize {{ score += 32u64; }}
    if sh.1 && sh.0 == 2usize {{ score += 64u64; }}
    if !sm.1 && sm.0 == 0usize {{ score += 10u64; }}
    if !sm2.1 && sm2.0 == 4usize {{ score += 20u64; }}
    score
}}
"
    );

    let (oracle, ll) = assert_mir_matches_aot(&full_src, 2);
    // 1 + 2 + 4 + 8 + 16 + 32 + 64 + 10 + 20 = 157
    assert_eq!(oracle, MirValue::Int(157));
    assert!(
        ll.contains("{ ptr, i64 }"),
        "expected slice fat pointer `{{ ptr, i64 }}` in LLVM IR:\n{ll}"
    );
    assert!(
        ll.contains("{ i64, i1 }"),
        "expected return tuple `{{ i64, i1 }}` in LLVM IR:\n{ll}"
    );
    assert!(
        ll.contains("getelementptr inbounds i64"),
        "expected bounds-check-free `getelementptr inbounds i64` in LLVM IR:\n{ll}"
    );
}

#[test]
fn differential_repr_c_structs_tuples_nested_aggregates_and_subslices() {
    let src = r#"
#[copy]
struct Padded {
    a: u8,
    b: u64,
    c: u16,
}

#[copy]
struct Point {
    x: i32,
    y: i32,
}

#[copy]
struct Container {
    lanes: [u32; 4],
    pts: [Point; 3],
    tag: (u8, bool),
}

fn bump_padded(p: &mut Padded) {
    p.a += 4u8;
    p.b += 10u64;
    p.c += 2u16;
}

fn sum_lanes(xs: &[u32]) -> u64 {
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    while i < xs.len() {
        acc += xs[i] as u64;
        i += 1usize;
    }
    acc
}

fn translate_points(pts: &mut [Point], dx: i32, dy: i32) {
    let mut i: usize = 0usize;
    while i < pts.len() {
        pts[i].x += dx;
        pts[i].y += dy;
        i += 1usize;
    }
}

pub fn main() -> u64 {
    // Out-of-order struct literal on padded repr(C) struct.
    let mut pad: Padded = Padded {
        c: 3u16,
        a: 1u8,
        b: 20u64,
    };
    let mut scratch: [u8; 8] = [0u8; 8];
    scratch[3usize] = 4u8;
    bump_padded(&mut pad); // a=5, b=30, c=5 => sum = 40

    let mut box_val: Container = Container {
        lanes: [2u32, 4u32, 6u32, 8u32],
        pts: [
            Point { x: 1i32, y: 2i32 },
            Point { x: 3i32, y: 4i32 },
            Point { x: 5i32, y: 6i32 },
        ],
        tag: (7u8, false),
    };

    // Mutate sub-slice of `[Point; 3]` in place and mutate nested tuple field.
    translate_points(&mut box_val.pts[1usize..3usize], 2i32, 3i32);
    // pts = [(1, 2), (5, 7), (7, 9)]
    box_val.tag.0 += 3u8; // 10
    box_val.tag.1 = true;

    let lane_mid: u64 = sum_lanes(&box_val.lanes[1usize..3usize]); // 4 + 6 = 10
    let pts_sum: u64 = (box_val.pts[0usize].x
        + box_val.pts[1usize].x
        + box_val.pts[1usize].y
        + box_val.pts[2usize].x
        + box_val.pts[2usize].y) as u64; // 1 + 5 + 7 + 7 + 9 = 29
    let pad_sum: u64 = (pad.a as u64) + pad.b + (pad.c as u64); // 40
    let tag_sum: u64 = (box_val.tag.0 as u64) + (if box_val.tag.1 { 1u64 } else { 0u64 }); // 11
    let scratch_sum: u64 = (scratch[0usize] as u64) + (scratch[3usize] as u64); // 0 + 4 = 4

    // 40 + 10 + 29 + 11 + 4 = 94
    pad_sum + lane_mid + pts_sum + tag_sum + scratch_sum
}
"#;

    let (oracle_o0, ll_o0) = assert_mir_matches_aot(src, 0);
    let (oracle_o2, ll_o2) = assert_mir_matches_aot(src, 2);
    assert_eq!(oracle_o0, MirValue::Int(94));
    assert_eq!(oracle_o2, MirValue::Int(94));

    for ll in [&ll_o0, &ll_o2] {
        assert!(
            ll.contains("zeroinitializer"),
            "expected `zeroinitializer` fast path for `[0u8; 8]`:\n{ll}"
        );
        assert!(
            ll.contains("%struct.Padded = type { i8, i64, i16 }"),
            "missing repr(C) `%struct.Padded` declaration:\n{ll}"
        );
        assert!(
            ll.contains("%struct.Point = type { i32, i32 }"),
            "missing `%struct.Point` declaration:\n{ll}"
        );
        assert!(
            ll.contains("%struct.Container = type { [4 x i32], [3 x %struct.Point], { i8, i1 } }"),
            "missing nested `%struct.Container` declaration:\n{ll}"
        );
        assert!(
            ll.contains("getelementptr inbounds %struct.Point"),
            "missing `getelementptr inbounds %struct.Point`:\n{ll}"
        );
        assert!(
            ll.contains("getelementptr inbounds i32"),
            "missing `getelementptr inbounds i32`:\n{ll}"
        );
    }
}

#[test]
fn differential_binary_search_with_search_result_enum_o0_and_o2() {
    let src = r#"
#[copy]
pub enum SearchResult {
    Found(usize),
    NotFound(usize),
}

pub fn binary_search<'a>(xs: &'a [u64], key: u64) -> SearchResult {
    let mut lo: usize = 0usize;
    let mut hi: usize = xs.len();

    while lo < hi {
        let mid: usize = lo + (hi - lo) / 2usize;
        let v: u64 = xs[mid];
        if v < key {
            lo = mid + 1usize;
        } else if key < v {
            hi = mid;
        } else {
            return SearchResult::Found(mid);
        }
    }

    SearchResult::NotFound(lo)
}

fn score_result(r: SearchResult) -> u64 {
    match r {
        SearchResult::Found(idx) => 10u64 + (idx as u64),
        SearchResult::NotFound(pos) => pos as u64,
    }
}

pub fn main() -> u64 {
    let arr: [u64; 6] = [10u64, 20u64, 30u64, 40u64, 50u64, 60u64];
    let s1 = score_result(binary_search(&arr, 10u64)); // 10 + 0 = 10
    let s2 = score_result(binary_search(&arr, 40u64)); // 10 + 3 = 13
    let s3 = score_result(binary_search(&arr, 60u64)); // 10 + 5 = 15
    let s4 = score_result(binary_search(&arr, 5u64));  // 0
    let s5 = score_result(binary_search(&arr, 35u64)); // 3
    let s6 = score_result(binary_search(&arr, 99u64)); // 6
    let sub: &[u64] = &arr[1usize..5usize];
    let s7 = score_result(binary_search(sub, 50u64));  // 10 + 3 = 13
    let s8 = score_result(binary_search(sub, 25u64));  // 1
    // 10 + 13 + 15 + 0 + 3 + 6 + 13 + 1 = 61
    s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8
}
"#;

    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(61));
    assert_eq!(o2, MirValue::Int(61));
    for ll in [&ll0, &ll2] {
        assert!(
            ll.contains("%enum.SearchResult = type { i32, [1 x i64] }"),
            "missing aligned SearchResult enum type:\n{ll}"
        );
        assert!(
            ll.contains("store %enum.SearchResult zeroinitializer"),
            "missing padding-scrubbing zeroinitializer store:\n{ll}"
        );
    }
}

#[test]
fn differential_unit_enums_and_multi_field_padded_variants_o0_and_o2() {
    let src = r#"
#[copy]
enum Dir {
    North,
    East,
    South,
    West,
}

#[copy]
enum SmallAlign4 {
    Empty,
    BytePair(u8, u8),
    Half(u16),
}

#[copy]
enum WidePadded {
    None,
    Mixed(u8, u64, u16),
    Pair(i32, i64),
}

fn dir_weight(d: Dir) -> u64 {
    let eq_e: u64 = if d == Dir::East { 10u64 } else { 0u64 };
    let ne_w: u64 = if d != Dir::West { 1u64 } else { 0u64 };
    let code: u64 = match d {
        Dir::North => 1u64,
        Dir::East => 2u64,
        Dir::South => 3u64,
        Dir::West => 4u64,
    };
    code + eq_e + ne_w
}

fn eval_small(s: SmallAlign4) -> u64 {
    match s {
        SmallAlign4::Empty => 1u64,
        SmallAlign4::BytePair(a, b) => (a as u64) + (b as u64),
        SmallAlign4::Half(h) => h as u64,
    }
}

fn eval_wide(w: WidePadded) -> u64 {
    match w {
        WidePadded::None => 2u64,
        WidePadded::Mixed(a, b, c) => (a as u64) + b + (c as u64),
        WidePadded::Pair(x, y) => (x + (y as i32)) as u64,
    }
}

pub fn main() -> u64 {
    // dir_weight: North(1+0+1=2) + East(2+10+1=13) + South(3+0+1=4) + West(4+0+0=4) = 23
    let d_sum = dir_weight(Dir::North) + dir_weight(Dir::East)
        + dir_weight(Dir::South) + dir_weight(Dir::West);
    // small: 1 + (3+7=10) + 12 = 23
    let s_sum = eval_small(SmallAlign4::Empty)
        + eval_small(SmallAlign4::BytePair(3u8, 7u8))
        + eval_small(SmallAlign4::Half(12u16));
    // wide: 2 + (5+20+10=35) + (15 + (-3) = 12) = 49
    let w_sum = eval_wide(WidePadded::None)
        + eval_wide(WidePadded::Mixed(5u8, 20u64, 10u16))
        + eval_wide(WidePadded::Pair(15i32, -3i64));
    // 23 + 23 + 49 = 95
    d_sum + s_sum + w_sum
}
"#;

    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(95));
    assert_eq!(o2, MirValue::Int(95));
    for ll in [&ll0, &ll2] {
        assert!(
            ll.contains("%enum.Dir = type { i32 }"),
            "missing unit enum type:\n{ll}"
        );
        assert!(
            ll.contains("%enum.SmallAlign4 = type { i32, [1 x i32] }"),
            "missing align-4 enum type:\n{ll}"
        );
        assert!(
            ll.contains("%enum.WidePadded = type { i32, [3 x i64] }"),
            "missing align-8 padded enum type:\n{ll}"
        );
    }
}

#[test]
fn differential_nested_tuple_enum_neg_int_patterns_and_enums_in_structs_arrays_loops() {
    let src = r#"
#[copy]
enum Op {
    Add(i64),
    Sub(i64),
    Reset,
}

#[copy]
struct Step {
    op: Op,
    active: bool,
}

fn apply(acc: i64, step: Step, bias: i64) -> i64 {
    match (step.op, step.active, bias) {
        (Op::Reset, true, -1) => { 0i64 }
        (Op::Add(v), true, -2) => { acc + v - 2i64 }
        (Op::Add(v), true, _) => acc + v,
        (Op::Sub(v), true, _) => acc - v,
        (_, false, _) => acc,
        (Op::Reset, true, _) => 1i64,
    }
}

pub fn main() -> u64 {
    let steps: [Step; 5] = [
        Step { op: Op::Add(20i64), active: true },
        Step { op: Op::Sub(5i64), active: true },
        Step { op: Op::Add(100i64), active: false },
        Step { op: Op::Reset, active: true },
        Step { op: Op::Add(40i64), active: true },
    ];
    let biases: [i64; 5] = [0i64, 0i64, 0i64, -1i64, -2i64];

    let mut acc: i64 = 10i64;
    let mut i: usize = 0usize;
    while i < 5usize {
        acc = apply(acc, steps[i], biases[i]);
        i += 1usize;
    }
    // Step 0: 10 + 20 = 30
    // Step 1: 30 - 5 = 25
    // Step 2: inactive => 25
    // Step 3: Reset, true, -1 => 0
    // Step 4: Add(40), true, -2 => 0 + 40 - 2 = 38
    // Also exercise loop-allocated enums (must not leak stack at -O0)
    let mut j: u64 = 0u64;
    let mut loop_sum: u64 = 0u64;
    while j < 50u64 {
        let e: Op = if j % 2u64 == 0u64 { Op::Add(1i64) } else { Op::Reset };
        loop_sum += match e {
            Op::Add(x) => x as u64,
            Op::Sub(_) => 0u64,
            Op::Reset => 0u64,
        };
        j += 1u64;
    }
    // 38 + 25 = 63
    (acc as u64) + loop_sum
}
"#;

    let (o0, _ll0) = assert_mir_matches_aot(src, 0);
    let (o2, _ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(63));
    assert_eq!(o2, MirValue::Int(63));
}

#[test]
fn differential_enum_with_struct_payloads_align4_align8_zst_and_mut_struct_o0_and_o2() {
    let src = r#"
#[copy]
struct Empty {}

#[copy]
struct Small4 {
    x: u32,
    y: u8,
}

#[copy]
struct Wide8 {
    tag: u8,
    val: u64,
    flag: bool,
}

type SmallAlias = Small4;

#[copy]
enum ZstOnly {
    UnitEmpty(Empty),
    Nothing,
}

#[copy]
enum Align4Payload {
    Small(Small4),
    None,
}

#[copy]
enum Shape {
    Zst(Empty),
    S4(Small4),
    W8(Wide8),
}

#[copy]
struct Container {
    shape: Shape,
    bonus: u32,
}

fn bump_small(s: &mut Small4, dx: u32, dy: u8) {
    s.x = s.x + dx;
    (*s).y = (*s).y + dy;
}

fn set_container(c: &mut Container, sh: Shape, add_bonus: u32) {
    (*c).shape = sh;
    c.bonus = c.bonus + add_bonus;
}

fn score_zst(z: ZstOnly) -> u64 {
    match z {
        ZstOnly::UnitEmpty(e) => {
            let _z: Empty = e;
            7u64
        }
        ZstOnly::Nothing => 3u64,
    }
}

fn score_align4(a: Align4Payload) -> u64 {
    match a {
        Align4Payload::Small(s) => (s.x as u64) + (s.y as u64),
        Align4Payload::None => 1u64,
    }
}

fn score_shape(sh: Shape) -> u64 {
    match sh {
        Shape::Zst(e) => {
            let _z: Empty = e;
            5u64
        }
        Shape::S4(s) => (s.x as u64) + (s.y as u64),
        Shape::W8(w) => {
            let f: u64 = if w.flag { 1u64 } else { 0u64 };
            (w.tag as u64) + w.val + f
        }
    }
}

fn loop_large_repeat() -> u64 {
    let mut acc: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < 4u64 {
        let buf: [u64; 70] = [3u64; 70];
        acc += buf[0usize] + buf[69usize];
        i += 1u64;
    }
    acc
}

pub fn main() -> u64 {
    let mut s: Small4 = SmallAlias { x: 10u32, y: 2u8 };
    bump_small(&mut s, 9u32, 4u8); // x=19, y=6

    let z1 = score_zst(ZstOnly::UnitEmpty(Empty {})); // 7
    let z2 = score_zst(ZstOnly::Nothing);             // 3
    let a1 = score_align4(Align4Payload::Small(s));   // 25
    let a2 = score_align4(Align4Payload::None);       // 1

    let mut c = Container {
        shape: Shape::Zst(Empty {}),
        bonus: 10u32,
    };
    let c0 = score_shape(c.shape) + (c.bonus as u64); // 5 + 10 = 15

    set_container(&mut c, Shape::S4(s), 2u32);
    let c1 = score_shape(c.shape) + (c.bonus as u64); // 25 + 12 = 37

    let w = Wide8 {
        tag: 4u8,
        val: 100u64,
        flag: true,
    };
    set_container(&mut c, Shape::W8(w), 8u32);
    let c2 = score_shape(c.shape) + (c.bonus as u64); // 105 + 20 = 125

    // loop_large_repeat: 4 * (3 + 3) = 24
    let r = loop_large_repeat();
    // 7 + 3 + 25 + 1 + 15 + 37 + 125 + 24 = 237
    z1 + z2 + a1 + a2 + c0 + c1 + c2 + r
}
"#;

    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(237));
    assert_eq!(o2, MirValue::Int(237));
    for ll in [&ll0, &ll2] {
        assert!(
            ll.contains("%enum.ZstOnly = type { i32 }"),
            "missing ZST-only enum type:\n{ll}"
        );
        assert!(
            ll.contains("%enum.Align4Payload = type { i32, [2 x i32] }"),
            "missing align-4 struct payload enum type:\n{ll}"
        );
        assert!(
            ll.contains("%enum.Shape = type { i32, [3 x i64] }"),
            "missing align-8 padded struct payload enum type:\n{ll}"
        );
        // Verify C2: `loop_large_repeat` places its `[70 x i64]` alloca in `bb0:` (entry), before `bb1:`.
        let fn_start = ll
            .find("define i64 @sig_loop_large_repeat()")
            .expect("missing sig_loop_large_repeat in LLVM IR");
        let fn_slice = &ll[fn_start..];
        let fn_end = fn_slice
            .find("\n}\n")
            .expect("missing closing brace of sig_loop_large_repeat");
        let fn_body = &fn_slice[..fn_end];
        let entry_end = fn_body
            .find("bb1:")
            .expect("missing bb1 in sig_loop_large_repeat");
        let entry_block = &fn_body[..entry_end];
        let rest_blocks = &fn_body[entry_end..];
        assert!(
            entry_block.contains("alloca [70 x i64]"),
            "expected ArrayRepeat alloca in entry block:\n{entry_block}"
        );
        assert!(
            !rest_blocks.contains("alloca "),
            "unexpected dynamic alloca outside entry block:\n{rest_blocks}"
        );
    }
}

#[test]
fn differential_lean_verified_bounded_stack_example_o0_and_o2() {
    let example_src = include_str!("../../../examples/bounded_stack.sgl");

    // 1. Live Lean 4 VC discharge on unmodified `examples/bounded_stack.sgl`.
    {
        let mut sm = SourceMap::new();
        let file = sm.add_file("bounded_stack.sgl", example_src);
        let mut interner = Interner::new();
        let (program, mut diags) = parse_source(file, example_src, &mut interner);
        let sema = analyze_program(&program, example_src, &interner, &mut diags);
        assert!(
            !diags.has_errors(),
            "sema errors:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        let vcs = generate_vcs(&program, &sema, example_src, &interner, PtrWidth::W64);
        let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
        assert!(
            !diags.has_errors(),
            "Lean VC discharge failed:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        assert!(summary.total_vcs >= 50);
        assert_eq!(summary.proved_vcs, summary.total_vcs);
        assert_eq!(summary.failed_vcs, 0);
    }

    // 2. Differential check: MIR oracle == Clang `-O0` == Clang `-O2` == 84.
    let (o0, ll0) = assert_mir_matches_aot(example_src, 0);
    let (o2, ll2) = assert_mir_matches_aot(example_src, 2);
    assert_eq!(o0, MirValue::Int(84));
    assert_eq!(o2, MirValue::Int(84));
    for ll in [&ll0, &ll2] {
        assert!(
            ll.contains("%struct.BoundedStack"),
            "missing %struct.BoundedStack in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("%enum.PopResult"),
            "missing %enum.PopResult in LLVM IR:\n{ll}"
        );
        assert!(
            !ll.contains("stack_inv"),
            "spec fn `stack_inv` leaked into LLVM IR:\n{ll}"
        );
    }
}

#[test]
fn differential_recursive_fact_fib_and_mutual_even_odd_o0_and_o2() {
    let src = r#"
sealed fn fact(n: u64) -> u64
    requires n@ <= 10
    decreases n@
{
    if n == 0u64 { 1u64 } else { n * fact(n - 1u64) }
}

sealed fn fib(n: u64) -> u64
    requires n@ <= 15
    decreases n@
{
    if n <= 1u64 { n } else { fib(n - 1u64) + fib(n - 2u64) }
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

pub sealed fn main() -> u64 {
    let f5: u64 = fact(5u64); // 120
    let b7: u64 = fib(7u64);  // 13
    let e: u64 = if is_even(10u64) && is_odd(9u64) && !is_even(7u64) { 4u64 } else { 0u64 };
    f5 + b7 + e // 137
}
"#;

    let (o0, _) = assert_mir_matches_aot(src, 0);
    let (o2, _) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(137));
    assert_eq!(o2, MirValue::Int(137));
}

#[test]
fn differential_lean_verified_recursive_sum_example_o0_and_o2() {
    let example_src = include_str!("../../../examples/recursive_sum.sgl");

    // 1. Live Lean 4 VC discharge on unmodified `examples/recursive_sum.sgl`.
    {
        let mut sm = SourceMap::new();
        let file = sm.add_file("recursive_sum.sgl", example_src);
        let mut interner = Interner::new();
        let (program, mut diags) = parse_source(file, example_src, &mut interner);
        let sema = analyze_program(&program, example_src, &interner, &mut diags);
        assert!(
            !diags.has_errors(),
            "sema errors:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        let vcs = generate_vcs(&program, &sema, example_src, &interner, PtrWidth::W64);
        let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
        assert!(
            !diags.has_errors(),
            "Lean VC discharge failed:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        assert!(summary.total_vcs >= 35);
        assert_eq!(summary.proved_vcs, summary.total_vcs);
        assert_eq!(summary.failed_vcs, 0);
    }

    // 2. Differential check: MIR oracle == Clang `-O0` == Clang `-O2` == 95.
    let (o0, ll0) = assert_mir_matches_aot(example_src, 0);
    let (o2, ll2) = assert_mir_matches_aot(example_src, 2);
    assert_eq!(o0, MirValue::Int(95));
    assert_eq!(o2, MirValue::Int(95));
    for ll in [&ll0, &ll2] {
        assert!(
            !ll.contains("seq_sum"),
            "recursive `spec fn seq_sum` leaked into LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("@sig_sum_prefix_rec"),
            "missing `@sig_sum_prefix_rec` in LLVM IR:\n{ll}"
        );
    }
}

#[test]
fn differential_generic_structs_enums_nested_slices_tuples_arrays_and_recursion_o0_and_o2() {
    let src = r#"
#[copy]
struct Pair<A, B> {
    first: A,
    second: B,
}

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

fn unused_dead_generic<T>(x: T) -> T {
    x
}

fn unwrap_or<T>(opt: Option<T>, default: T) -> T {
    match opt {
        Option::Some(v) => v,
        Option::None => default,
    }
}

fn first_or<'a, T: Copy>(xs: &'a [T], default: T) -> T {
    if xs.len() > 0usize {
        xs[0usize]
    } else {
        default
    }
}

fn countdown<T>(n: u64, val: T) -> T {
    if n == 0u64 {
        val
    } else {
        countdown(n - 1u64, val)
    }
}

fn ping<A, B>(n: u64, a: A, b: B) -> A {
    if n == 0u64 {
        a
    } else {
        pong(n - 1u64, b, a)
    }
}

fn pong<X, Y>(n: u64, x: X, y: Y) -> Y {
    if n == 0u64 {
        y
    } else {
        ping(n - 1u64, y, x)
    }
}

pub fn main() -> u64 {
    // Nested generic enum + struct + bidirectional inference.
    let p: Pair<u64, u32> = Pair { first: 14u64, second: 6u32 };
    let op: Option<Pair<u64, u32>> = Option::Some(p);
    let got_p = unwrap_or(op, Pair { first: 0u64, second: 0u32 });
    let s1: u64 = got_p.first + (got_p.second as u64); // 20

    // Mid-path turbofish + pattern turbofish + bidirectional Option::None.
    let o_none = Option::<u64>::None;
    let o_some = Option::<u64>::Some(15u64);
    let s2: u64 = unwrap_or(o_none, 5u64) + match o_some {
        Option::<u64>::Some(x) => x,
        Option::<u64>::None => 0u64,
    }; // 5 + 15 = 20

    // Result<usize, u32>
    let r: Result<usize, u32> = Result::Ok(8usize);
    let s3: u64 = match r {
        Result::Ok(n) => n as u64,
        Result::Err(e) => e as u64,
    }; // 8

    // Generic over arrays, tuples, and slices.
    let arr: [u64; 4] = [3u64, 4u64, 5u64, 6u64];
    let oa: Option<[u64; 4]> = Option::Some(arr);
    let s4: u64 = match oa {
        Option::Some(a) => a[0usize] + a[3usize],
        Option::None => 0u64,
    }; // 9

    let ot: Option<(u64, bool)> = Option::Some((11u64, true));
    let s5: u64 = match ot {
        Option::Some((x, b)) => if b { x } else { 0u64 },
        Option::None => 0u64,
    }; // 11

    let sl: &[u64] = &arr[1usize..4usize];
    let os: Option<&[u64]> = Option::Some(sl);
    let s6: u64 = match os {
        Option::Some(s) => first_or(s, 0u64),
        Option::None => 0u64,
    }; // 4

    // Generic self-recursion + mutual recursion with swapped type params.
    let s7: u64 = countdown(4u64, 10u64); // 10
    let s8: u64 = ping(4u64, 12u64, 1u32) + (pong(3u64, 9u64, 6u32) as u64); // 12 + 6 = 18

    // 20 + 20 + 8 + 9 + 11 + 4 + 10 + 18 = 100
    s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8
}
"#;
    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(100));
    assert_eq!(o2, MirValue::Int(100));
    for ll in [&ll0, &ll2] {
        assert!(
            !ll.contains("unused_dead_generic"),
            "unreferenced generic function leaked into LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("%struct.Pair__u64__u32"),
            "missing mangled Pair__u64__u32:\n{ll}"
        );
        assert!(
            ll.contains("%enum.Option__Pair__u64__u32"),
            "missing mangled Option__Pair__u64__u32:\n{ll}"
        );
        assert!(
            ll.contains("@sig_unwrap_or__u64"),
            "missing mangled @sig_unwrap_or__u64:\n{ll}"
        );
    }
}

#[test]
fn differential_generic_zst_unit_type_args_and_ref_unit_o0_and_o2() {
    let src = r#"
#[copy]
struct BoxVal<T> {
    val: T,
}

#[copy]
struct Pair<A, B> {
    a: A,
    b: B,
}

#[copy]
enum Option<T> {
    None,
    Some(T),
}

fn id<T>(x: T) -> T {
    x
}

fn deref_unit_and_score<T: Copy>(r: &T) -> u64 {
    let _v: T = *r;
    13u64
}

fn take_ref_score<T>(r: &T) -> u64 {
    let _ = r;
    7u64
}

pub fn main() -> u64 {
    let u: () = id(());
    let b: BoxVal<()> = BoxVal { val: u };
    let p: Pair<(), u64> = Pair { a: b.val, b: 25u64 };
    let o1: Option<()> = Option::Some(());
    let o2: Option<()> = Option::None;

    let s1: u64 = match o1 {
        Option::Some(()) => 10u64,
        Option::None => 0u64,
    };
    let s2: u64 = match o2 {
        Option::Some(()) => 1u64,
        Option::None => 5u64,
    };
    // Exercises `Rvalue::AddrOf` on `MirTy::Void` local (`&u`) and rvalue spill (`&()`).
    let s3: u64 = deref_unit_and_score(&u);
    let s4: u64 = take_ref_score(&());

    // 25 + 10 + 5 + 13 + 7 = 60
    p.b + s1 + s2 + s3 + s4
}
"#;
    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(60));
    assert_eq!(o2, MirValue::Int(60));
    for ll in [&ll0, &ll2] {
        assert!(
            ll.contains("%enum.Option__unit = type { i32 }"),
            "missing ZST Option__unit enum type:\n{ll}"
        );
        assert!(
            ll.contains("alloca i8"),
            "expected ZST `alloca i8` for `&()` / `&u` in LLVM IR:\n{ll}"
        );
    }
}

#[test]
fn differential_lean_verified_generic_option_example_o0_and_o2() {
    let example_src = include_str!("../../../examples/generic_option.sgl");

    // 1. Live Lean 4 VC discharge on unmodified `examples/generic_option.sgl`.
    {
        let mut sm = SourceMap::new();
        let file = sm.add_file("generic_option.sgl", example_src);
        let mut interner = Interner::new();
        let (program, mut diags) = parse_source(file, example_src, &mut interner);
        let sema = analyze_program(&program, example_src, &interner, &mut diags);
        assert!(
            !diags.has_errors(),
            "sema errors:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        let vcs = generate_vcs(&program, &sema, example_src, &interner, PtrWidth::W64);
        let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
        assert!(
            !diags.has_errors(),
            "Lean VC discharge failed:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        assert!(summary.total_vcs >= 30);
        assert_eq!(summary.proved_vcs, summary.total_vcs);
        assert_eq!(summary.failed_vcs, 0);
    }

    // 2. Differential check: MIR oracle == Clang `-O0` == Clang `-O2` == 88.
    let (o0, ll0) = assert_mir_matches_aot(example_src, 0);
    let (o2, ll2) = assert_mir_matches_aot(example_src, 2);
    assert_eq!(o0, MirValue::Int(88));
    assert_eq!(o2, MirValue::Int(88));
    for ll in [&ll0, &ll2] {
        assert!(
            !ll.contains("is_some") && !ll.contains("is_ok"),
            "erased `spec fn` leaked into LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("%enum.Option__u64"),
            "missing mangled `%enum.Option__u64` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("%enum.Result__u64__u32"),
            "missing mangled `%enum.Result__u64__u32` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("%struct.Pair__u64__u32"),
            "missing mangled `%struct.Pair__u64__u32` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("@sig_unwrap_or__u64"),
            "missing mangled `@sig_unwrap_or__u64` in LLVM IR:\n{ll}"
        );
    }
}

#[test]
fn differential_multi_module_collision_free_and_sub_main_isolation_o0_and_o2() {
    let src = r#"
mod a {
    pub const BONUS: u64 = 12u64;

    #[copy]
    pub struct Foo {
        pub val: u64,
    }

    #[copy]
    pub enum Opt<T> {
        Some(T),
        None,
    }

    pub spec fn is_some<T>(o: Opt<T>) -> bool {
        match o {
            Opt::Some(_) => true,
            Opt::None => false,
        }
    }

    pub sealed fn unwrap_or<T>(o: Opt<T>, fallback: T) -> T
        ensures match o {
            Opt::Some(v) => result == v,
            Opt::None => result == fallback,
        }
    {
        match o {
            Opt::Some(v) => v,
            Opt::None => fallback,
        }
    }
}

mod b {
    pub const BONUS: u64 = 20u64;

    #[copy]
    pub struct Foo {
        pub left: u64,
        pub right: u64,
    }

    // Must become `b__main` and never hijack the root executable entry point `main`.
    pub sealed fn main() -> u64
        ensures result@ == 200
    {
        200u64
    }
}

pub sealed fn main() -> u64
    ensures result@ == 63
{
    let fa: a::Foo = a::Foo { val: a::BONUS };
    let fb: b::Foo = b::Foo { left: b::BONUS, right: 11u64 };
    let o1: a::Opt<u64> = a::Opt::Some(15u64);
    let o2: a::Opt<u64> = a::Opt::None;
    assert a::is_some(o1);
    assert !a::is_some(o2);
    let v1: u64 = a::unwrap_or(o1, 0u64);
    let v2: u64 = a::unwrap_or(o2, 5u64);
    // 12 + 20 + 11 + 15 + 5 = 63
    fa.val + fb.left + fb.right + v1 + v2
}
"#;

    // 1. Live Lean 4 VC discharge.
    {
        let mut sm = SourceMap::new();
        let file = sm.add_file("multi_mod_diff.sgl", src);
        let mut interner = Interner::new();
        let (program, mut diags) = parse_source(file, src, &mut interner);
        let sema = analyze_program(&program, src, &interner, &mut diags);
        assert!(
            !diags.has_errors(),
            "sema errors:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        let vcs = generate_vcs(&program, &sema, src, &interner, PtrWidth::W64);
        let summary = discharge_with_lean(&vcs, &mut diags).expect("lean failed");
        assert!(
            !diags.has_errors(),
            "Lean VC discharge failed:\n{}",
            DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
        );
        assert_eq!(summary.failed_vcs, 0);
        assert!(summary.proved_vcs >= 6);
    }

    // 2. Differential MIR == Clang -O0 == Clang -O2 == 63.
    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(63));
    assert_eq!(o2, MirValue::Int(63));
    for ll in [&ll0, &ll2] {
        assert!(
            ll.contains("%struct.a__Foo"),
            "missing %struct.a__Foo:\n{ll}"
        );
        assert!(
            ll.contains("%struct.b__Foo"),
            "missing %struct.b__Foo:\n{ll}"
        );
        assert!(
            ll.contains("%enum.a__Opt__u64"),
            "missing %enum.a__Opt__u64:\n{ll}"
        );
        assert!(
            ll.contains("@sig_b__main"),
            "missing @sig_b__main (sub::main isolation):\n{ll}"
        );
        assert!(ll.contains("@sig_main"), "missing root @sig_main:\n{ll}");
        assert!(
            !ll.contains("is_some"),
            "erased spec fn leaked into LLVM IR:\n{ll}"
        );
    }
}

#[test]
fn differential_const_generic_ring_buffer_and_inherent_methods_o0_and_o2() {
    let src = r#"
struct RingBuffer<T: Copy, const N: usize>
    invariant self.len@ <= N@
    invariant self.head@ < N@
    invariant self.tail@ < N@
    invariant N@ > 0
{
    buf: [T; N],
    head: usize,
    tail: usize,
    len: usize,
}

impl<T: Copy, const N: usize> RingBuffer<T, N> {
    pub spec fn spec_len(&self) -> int {
        self.len@
    }

    pub spec fn spec_is_empty(&self) -> prop {
        self.len@ == 0
    }

    pub fn new(zero: T) -> Self {
        Self {
            buf: [zero; N],
            head: 0usize,
            tail: 0usize,
            len: 0usize,
        }
    }

    pub fn make_default(zero: T) -> Self {
        Self::new(zero)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn capacity(&self) -> usize {
        N
    }

    pub fn as_slice(&self) -> &[T] {
        &self.buf
    }

    pub fn push(&mut self, val: T) -> bool {
        if self.len() == N {
            return false;
        }
        self.buf[self.tail] = val;
        self.tail = (self.tail + 1usize) % N;
        self.len += 1usize;
        true
    }

    pub fn push_pair(&mut self, a: T, b: T) -> usize {
        let _ = self.push(a);
        let _ = self.push(b);
        self.len()
    }

    pub fn pop(&mut self, fallback: T) -> T {
        if self.len == 0usize {
            return fallback;
        }
        let v: T = self.buf[self.head];
        self.head = (self.head + 1usize) % N;
        self.len -= 1usize;
        v
    }
}

#[copy]
struct Point {
    x: u64,
    y: u64,
}

impl Point {
    pub fn sum(self) -> u64 {
        self.x + self.y
    }

    pub fn bump_x(&mut self, dx: u64) {
        self.x += dx;
    }

    pub fn get_y(&self) -> u64 {
        self.y
    }
}

fn push_via_mut_ref(rb: &mut RingBuffer<u64, 4>, a: u64, b: u64) -> usize {
    rb.push_pair(a, b)
}

fn sum_point_ref(p: &Point) -> u64 {
    // Auto-deref Copy `&Point` -> by-value `self`, plus `&self` reborrow.
    p.sum() + p.get_y()
}

pub fn main() -> u64 {
    // 1. RingBuffer<u64, 4> with wrap-around push/pop and `&mut Self` reborrows.
    let mut rb4: RingBuffer<u64, 4> = RingBuffer::make_default(0u64);
    proof {
        assert rb4.spec_is_empty();
        assert rb4.spec_len() == 0;
    }
    let _ = rb4.push(10u64);
    let _ = push_via_mut_ref(&mut rb4, 20u64, 30u64);
    let _ = rb4.push(40u64);
    let full_push: bool = rb4.push(99u64); // false
    let a: u64 = rb4.pop(0u64);            // 10
    let b: u64 = rb4.pop(0u64);            // 20
    let _ = rb4.push(50u64);               // wrap tail to 0 -> 1
    let _ = rb4.push(60u64);               // tail -> 2
    let c: u64 = rb4.pop(0u64);            // 30
    let d: u64 = rb4.pop(0u64);            // 40
    let e: u64 = rb4.pop(0u64);            // 50 (head wraps 0 -> 1)
    let raw_slice: &[u64] = rb4.as_slice();
    let slen: usize = raw_slice.len();     // 4
    let rem_len: usize = rb4.len();        // 1

    // 2. Second instantiation RingBuffer<u32, 2> with wrap-around.
    let mut rb2: RingBuffer<u32, 2> = RingBuffer::new(0u32);
    let _ = rb2.push(3u32);
    let _ = rb2.push(4u32);
    let x1: u32 = rb2.pop(0u32);           // 3
    let _ = rb2.push(5u32);                // wrap
    let x2: u32 = rb2.pop(0u32);           // 4
    let x3: u32 = rb2.pop(0u32);           // 5
    let cap2: usize = rb2.capacity();      // 2

    // 3. Auto-mut-ref, auto-ref, and auto-deref Copy methods on Point.
    let mut pt: Point = Point { x: 2u64, y: 6u64 };
    pt.bump_x(3u64);                       // x = 5, y = 6
    let pt_score: u64 = sum_point_ref(&pt); // (5 + 6) + 6 = 17

    let full_ok: u64 = if !full_push { 1u64 } else { 0u64 };
    // (10+20+30+40+50)=150 + 4 + 1 + (3+4+5)=12 + 2 + 17 + 1 = 187
    a + b + c + d + e + (slen as u64) + (rem_len as u64)
        + (x1 as u64) + (x2 as u64) + (x3 as u64) + (cap2 as u64) + pt_score + full_ok
}
"#;

    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(187));
    assert_eq!(o2, MirValue::Int(187));

    for ll in [&ll0, &ll2] {
        assert!(
            ll.contains("%struct.RingBuffer__u64__4 = type { [4 x i64], i64, i64, i64 }"),
            "missing `%struct.RingBuffer__u64__4` layout in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("%struct.RingBuffer__u32__2 = type { [2 x i32], i64, i64, i64 }"),
            "missing `%struct.RingBuffer__u32__2` layout in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("@sig_RingBuffer__new__u64__4"),
            "missing `@sig_RingBuffer__new__u64__4` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("@sig_RingBuffer__push__u64__4"),
            "missing `@sig_RingBuffer__push__u64__4` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("@sig_RingBuffer__pop__u64__4"),
            "missing `@sig_RingBuffer__pop__u64__4` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("@sig_RingBuffer__new__u32__2"),
            "missing `@sig_RingBuffer__new__u32__2` in LLVM IR:\n{ll}"
        );
        assert!(
            !ll.contains("spec_len") && !ll.contains("spec_is_empty"),
            "erased inherent `spec fn` leaked into LLVM IR:\n{ll}"
        );
    }
}

#[test]
fn differential_const_generic_arrays_slice_unsizing_and_nested_mangling_o0_and_o2() {
    let src = r#"
#[copy]
struct Fixed<const N: usize, T: Copy> {
    data: [T; N],
}

impl<const N: usize, T: Copy> Fixed<N, T> {
    pub fn filled(v: T) -> Self {
        Self { data: [v; N] }
    }

    pub fn tag<U: Copy>(&self, extra: U) -> (usize, U) {
        (N, extra)
    }

    pub fn first_copy(self) -> T {
        self.data[0usize]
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

fn sum_slice(xs: &[u64]) -> u64 {
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    while i < xs.len() {
        acc += xs[i];
        i += 1usize;
    }
    acc
}

fn sum_const_array<const N: usize>(arr: &[u64; N]) -> u64 {
    let s: &[u64] = arr;
    sum_slice(s) + (arr.len() as u64) + (N as u64)
}

pub fn main() -> u64 {
    let fx: Fixed<3, u64> = Fixed::filled(6u64);
    let rfx: &Fixed<3, u64> = &fx;
    let tagged: (usize, u32) = rfx.tag::<u32>(9u32);
    let first: u64 = rfx.first_copy();

    let wrapped: Maybe<Fixed<3, u64>> = Maybe::some(fx);
    let unwrapped: Fixed<3, u64> = (&wrapped).unwrap_or(Fixed::filled(0u64));
    let empty: Maybe<u64> = Maybe::<u64>::none();
    let fallback: u64 = empty.unwrap_or(5u64);

    // sum_const_array([6, 6, 6]) = 18 + 3 + 3 = 24
    let arr_sum: u64 = sum_const_array(&unwrapped.data);
    // 3 + 9 + 6 + 5 + 24 = 47
    (tagged.0 as u64) + (tagged.1 as u64) + first + fallback + arr_sum
}
"#;

    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(47));
    assert_eq!(o2, MirValue::Int(47));

    for ll in [&ll0, &ll2] {
        assert!(
            ll.contains("%struct.Fixed__3__u64 = type { [3 x i64] }"),
            "missing `%struct.Fixed__3__u64` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("%enum.Maybe__Fixed__3__u64"),
            "missing `%enum.Maybe__Fixed__3__u64` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("@sig_Fixed__tag__3__u64__u32"),
            "missing `@sig_Fixed__tag__3__u64__u32` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("@sig_sum_const_array__3"),
            "missing `@sig_sum_const_array__3` in LLVM IR:\n{ll}"
        );
    }
}

#[test]
fn differential_trait_monomorphized_sort_and_binary_search_o0_and_o2() {
    let src = r#"
mod core {
    pub mod ord {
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

        impl Ord for i64 {
            spec fn le(a: Self, b: Self) -> prop {
                a@ <= b@
            }

            sealed fn cmp(&self, other: &Self) -> i32 {
                if *self < *other { -1i32 } else if *self > *other { 1i32 } else { 0i32 }
            }
        }

        // Unused concrete trait impl: must NOT appear in MIR or LLVM IR.
        impl Ord for u16 {
            spec fn le(a: Self, b: Self) -> prop {
                a@ <= b@
            }

            sealed fn cmp(&self, other: &Self) -> i32 {
                if *self < *other { -1i32 } else if *self > *other { 1i32 } else { 0i32 }
            }
        }
    }
}

use core::ord::Ord;

#[copy]
enum Option<T> {
    None,
    Some(T),
}

#[copy]
struct PacketKey {
    priority: u64,
    seq_no: u64,
}

impl Ord for PacketKey {
    spec fn le(a: Self, b: Self) -> prop {
        a.priority@ < b.priority@ || (a.priority@ == b.priority@ && a.seq_no@ <= b.seq_no@)
    }

    sealed fn cmp(&self, other: &Self) -> i32 {
        if self.priority < other.priority {
            -1i32
        } else if self.priority > other.priority {
            1i32
        } else {
            self.seq_no.cmp(&other.seq_no)
        }
    }
}

#[copy]
struct Wrapper<T: Ord + Copy> {
    inner: T,
}

impl<T: Ord + Copy> Ord for Wrapper<T> {
    spec fn le(a: Self, b: Self) -> prop {
        T::le(a.inner, b.inner)
    }

    sealed fn cmp(&self, other: &Self) -> i32 {
        self.inner.cmp(&other.inner)
    }
}

sealed fn insertion_sort<T: Ord + Copy>(xs: &mut [T]) {
    let n: usize = xs.len();
    let mut i: usize = 1usize;
    while i < n
        decreases n@ - i@
    {
        let key: T = xs[i];
        let mut j: usize = i;
        while j > 0usize
            decreases j@
        {
            let prev: T = xs[j - 1usize];
            if prev.cmp(&key) > 0i32 {
                xs[j] = prev;
                j = j - 1usize;
            } else {
                break;
            }
        }
        xs[j] = key;
        i = i + 1usize;
    }
}

sealed fn binary_search<T: Ord + Copy>(xs: &[T], target: &T) -> Option<usize> {
    let mut lo: usize = 0usize;
    let mut hi: usize = xs.len();
    while lo < hi
        decreases hi@ - lo@
    {
        let mid: usize = lo + (hi - lo) / 2usize;
        let c: i32 = xs[mid].cmp(target);
        if c == 0i32 {
            return Option::Some(mid);
        } else if c < 0i32 {
            lo = mid + 1usize;
        } else {
            hi = mid;
        }
    }
    Option::None
}

fn unwrap_idx(o: Option<usize>, fallback: u64) -> u64 {
    match o {
        Option::Some(idx) => idx as u64,
        Option::None => fallback,
    }
}

pub fn main() -> u64 {
    // 1. u64 sort + search
    let mut us: [u64; 5] = [44u64, 11u64, 55u64, 22u64, 33u64];
    insertion_sort(&mut us);
    // sorted: [11, 22, 33, 44, 55]
    let u1: u64 = unwrap_idx(binary_search(&us, &44u64), 70u64); // 3
    let u2: u64 = unwrap_idx(binary_search(&us, &99u64), 10u64); // 10

    // 2. i64 sort + search with negative numbers
    let mut is: [i64; 6] = [-40i64, 15i64, -100i64, 0i64, -1i64, 25i64];
    insertion_sort(&mut is);
    // sorted: [-100, -40, -1, 0, 15, 25]
    let i1: u64 = unwrap_idx(binary_search(&is, &-100i64), 70u64); // 0
    let i2: u64 = unwrap_idx(binary_search(&is, &-1i64), 70u64);   // 2
    let i3: u64 = unwrap_idx(binary_search(&is, &0i64), 70u64);    // 3
    let i4: u64 = unwrap_idx(binary_search(&is, &-5i64), 20u64);   // 20
    let i_min_ok: u64 = if is[0usize] == -100i64 && is[5usize] == 25i64 { 5u64 } else { 0u64 };

    // 3. Custom struct PacketKey sort + search
    let mut pkts: [PacketKey; 4] = [
        PacketKey { priority: 3u64, seq_no: 2u64 },
        PacketKey { priority: 1u64, seq_no: 8u64 },
        PacketKey { priority: 3u64, seq_no: 1u64 },
        PacketKey { priority: 1u64, seq_no: 4u64 },
    ];
    insertion_sort(&mut pkts);
    // sorted: (1,4), (1,8), (3,1), (3,2)
    let pk1: PacketKey = PacketKey { priority: 3u64, seq_no: 1u64 };
    let pk2: PacketKey = PacketKey { priority: 2u64, seq_no: 1u64 };
    let p1: u64 = unwrap_idx(binary_search(&pkts, &pk1), 70u64); // 2
    let p2: u64 = unwrap_idx(binary_search(&pkts, &pk2), 30u64); // 30

    // 4. Generic `impl<T: Ord + Copy> Ord for Wrapper<T>` (and nested `Wrapper<Wrapper<u64>>`)
    let mut ws: [Wrapper<u64>; 4] = [
        Wrapper { inner: 80u64 },
        Wrapper { inner: 10u64 },
        Wrapper { inner: 60u64 },
        Wrapper { inner: 30u64 },
    ];
    insertion_sort(&mut ws);
    // sorted: 10, 30, 60, 80
    let wt: Wrapper<u64> = Wrapper { inner: 60u64 };
    let w1: u64 = unwrap_idx(binary_search(&ws, &wt), 70u64); // 2

    let mut nws: [Wrapper<Wrapper<u64>>; 3] = [
        Wrapper { inner: Wrapper { inner: 9u64 } },
        Wrapper { inner: Wrapper { inner: 2u64 } },
        Wrapper { inner: Wrapper { inner: 5u64 } },
    ];
    insertion_sort(&mut nws);
    let nwt: Wrapper<Wrapper<u64>> = Wrapper { inner: Wrapper { inner: 5u64 } };
    let w2: u64 = unwrap_idx(binary_search(&nws, &nwt), 70u64); // 1

    // 3 + 10 + 0 + 2 + 3 + 20 + 5 + 2 + 30 + 2 + 1 = 78
    u1 + u2 + i1 + i2 + i3 + i4 + i_min_ok + p1 + p2 + w1 + w2
}
"#;

    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(78));
    assert_eq!(o2, MirValue::Int(78));

    for ll in [&ll0, &ll2] {
        for direct_call in [
            "call i32 @sig_core__ord__impl0__Ord__u64__cmp(",
            "call i32 @sig_core__ord__impl1__Ord__i64__cmp(",
            "call i32 @sig_impl3__Ord__PacketKey__cmp(",
            "call i32 @sig_impl4__Ord__Wrapper__u64__cmp(",
            "call i32 @sig_impl4__Ord__Wrapper__Wrapper__u64__cmp(",
        ] {
            assert!(
                ll.contains(direct_call),
                "missing direct monomorphized LLVM call `{direct_call}`:\n{ll}"
            );
        }
        // Zero vtables / zero indirect calls.
        assert!(
            !ll.contains("vtable") && !ll.contains("call i32 %"),
            "unexpected vtable or indirect call in LLVM IR:\n{ll}"
        );
        // Erased trait spec fns & laws and unused `impl Ord for u16` must be absent.
        assert!(
            !ll.contains("__le(") && !ll.contains("law_") && !ll.contains("u16"),
            "erased spec/law or unused u16 impl leaked into LLVM IR:\n{ll}"
        );
    }
}

#[test]
fn differential_trait_all_four_call_syntaxes_and_receiver_modes_o0_and_o2() {
    let src = r#"
trait Ord {
    spec fn le(a: Self, b: Self) -> prop;
    fn cmp(&self, other: &Self) -> i32;
    fn is_lt(&self, other: &Self) -> bool;
    fn into_val(self) -> i64;
    fn inc(&mut self);
}

impl Ord for i64 {
    spec fn le(a: Self, b: Self) -> prop {
        a@ <= b@
    }

    fn cmp(&self, other: &Self) -> i32 {
        if *self < *other { -1i32 } else if *self > *other { 1i32 } else { 0i32 }
    }

    fn is_lt(&self, other: &Self) -> bool {
        Self::cmp(self, other) < 0i32
    }

    fn into_val(self) -> i64 {
        self
    }

    fn inc(&mut self) {
        *self = *self + 3i64;
    }
}

#[copy]
struct Boxed {
    n: i64,
}

impl Ord for Boxed {
    spec fn le(a: Self, b: Self) -> prop {
        a.n@ <= b.n@
    }

    fn cmp(&self, other: &Self) -> i32 {
        self.n.cmp(&other.n)
    }

    fn is_lt(&self, other: &Self) -> bool {
        Self::cmp(self, other) < 0i32
    }

    fn into_val(self) -> i64 {
        self.n
    }

    fn inc(&mut self) {
        self.n = self.n + 5i64;
    }
}

#[copy]
struct Dual {
    n: i64,
}

// Inherent `cmp` coexists collision-free with `impl Ord for Dual`.
impl Dual {
    pub fn cmp(&self, _other: &Self) -> i32 {
        7i32
    }
}

impl Ord for Dual {
    spec fn le(a: Self, b: Self) -> prop {
        a.n@ <= b.n@
    }

    fn cmp(&self, other: &Self) -> i32 {
        self.n.cmp(&other.n)
    }

    fn is_lt(&self, other: &Self) -> bool {
        Ord::cmp(self, other) < 0i32
    }

    fn into_val(self) -> i64 {
        self.n
    }

    fn inc(&mut self) {
        self.n = self.n + 1i64;
    }
}

fn check_four<T: Ord + Copy>(mut a: T, b: T) -> i64 {
    let c1: i32 = a.cmp(&b);
    let c2: i32 = Ord::cmp(&a, &b);
    let c3: i32 = T::cmp(&a, &b);
    let lt: bool = a.is_lt(&b);
    let ref_res: (i32, i64) = {
        let ra: &T = &a;
        (ra.cmp(&b), ra.into_val())
    };
    let c_ref: i32 = ref_res.0;
    let before: i64 = ref_res.1;
    a.inc();
    let after: i64 = a.into_val();
    let ok: i64 = if c1 == c2 && c2 == c3 && c1 == c_ref && lt { 20i64 } else { 0i64 };
    ok + (after - before)
}

pub fn main() -> u64 {
    // 20 + 3 = 23
    let r1: i64 = check_four(-50i64, -10i64);
    // 20 + 5 = 25
    let r2: i64 = check_four(Boxed { n: -4i64 }, Boxed { n: 2i64 });
    // Inherent `Dual::cmp` returns 7 without colliding with `impl2__Ord__Dual__cmp`
    let d1: Dual = Dual { n: 1i64 };
    let d2: Dual = Dual { n: 2i64 };
    let inh: i64 = d1.cmp(&d2) as i64;
    let tr: i64 = if Ord::cmp(&d1, &d2) == -1i32 { 1i64 } else { 0i64 };
    // 23 + 25 + 7 + 1 = 56
    (r1 + r2 + inh + tr) as u64
}
"#;

    let (o0, ll0) = assert_mir_matches_aot(src, 0);
    let (o2, ll2) = assert_mir_matches_aot(src, 2);
    assert_eq!(o0, MirValue::Int(56));
    assert_eq!(o2, MirValue::Int(56));

    for ll in [&ll0, &ll2] {
        assert!(
            ll.contains("call i32 @sig_impl0__Ord__i64__cmp("),
            "missing direct call to `@sig_impl0__Ord__i64__cmp`:\n{ll}"
        );
        assert!(
            ll.contains("call i32 @sig_impl1__Ord__Boxed__cmp("),
            "missing direct call to `@sig_impl1__Ord__Boxed__cmp`:\n{ll}"
        );
        assert!(
            ll.contains("call i32 @sig_impl2__Ord__Dual__cmp("),
            "missing direct call to `@sig_impl2__Ord__Dual__cmp`:\n{ll}"
        );
        assert!(
            ll.contains("call i32 @sig_Dual__cmp("),
            "missing direct call to inherent `@sig_Dual__cmp`:\n{ll}"
        );
    }
}

#[test]
fn differential_ffi_write_byte_literals_raw_pointers_and_casts_o0_and_o2() {
    let src = r#"
extern "C" {
    fn write(fd: i32, buf: *const u8, count: usize) -> isize;
    fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32;
    fn strlen(s: *const u8) -> usize;
}

pub fn main() -> u64 {
    let banner: &[u8] = b"TLV OK\n";
    let mut scratch: [u8; 5] = [b'X', b'1', b'2', b'3', b'\n'];
    let p_mut: *mut u8 = scratch.as_mut_ptr();
    let p_const: *const u8 = scratch.as_ptr();

    let mut exit_code: u64 = 0u64;
    unsafe {
        // Mutate via raw pointer base `*p = v` and offset `*p.add(i) = v`.
        *p_mut = b'A';
        *p_mut.add(3usize) = b'9';

        // Exercise `ptrtoint` + `inttoptr` roundtrip and raw pointer equality.
        let addr: usize = p_const as usize;
        let p_rt: *const u8 = addr as *const u8;
        let b0: u8 = *p_rt;
        let b3: u8 = *p_rt.add(3usize);

        let w1: isize = write(1i32, banner.as_ptr(), banner.len());
        let sub: &[u8] = &scratch[0usize..=4usize];
        let w2: isize = write(1i32, sub.as_ptr(), sub.len());

        let eq_ok: bool = p_rt == p_const && p_const != (0usize as *const u8);
        let cmp_res: i32 = memcmp(sub.as_ptr(), b"A129\n".as_ptr(), 5usize);
        let slen: usize = strlen(b"sigillum\0".as_ptr());

        if w1 == 7isize && w2 == 5isize && b0 == b'A' && b3 == b'9' && eq_ok && cmp_res == 0i32 && slen == 8usize {
            exit_code = 73u64;
        }
    }
    exit_code
}
"#;

    let mut sm = SourceMap::new();
    let file = sm.add_file("ffi_diff.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema errors:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );

    let mir_prog = erase_and_lower(&program, &sema, src, &interner, PtrWidth::W64);
    let (oracle_val, oracle_stdout) = eval_fn_with_io(&mir_prog, "main", &[], DEFAULT_STEP_BUDGET)
        .expect("MIR eval_fn_with_io failed");
    assert_eq!(oracle_val, MirValue::Int(73));
    assert_eq!(oracle_stdout, b"TLV OK\nA129\n");

    for opt_level in [0u8, 2u8] {
        let seq = BIN_COUNTER.fetch_add(1, Ordering::Relaxed);
        let out_bin = std::env::temp_dir().join(format!(
            "sigillum_ffi_diff_{}_{seq}_O{opt_level}",
            std::process::id()
        ));
        let ll = compile_aot(&mir_prog, &out_bin, opt_level).expect("clang AOT failed");

        assert!(
            ll.contains("@__sgl_bytes_0"),
            "missing `@__sgl_bytes_0` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("declare i64 @write(i32, ptr, i64)"),
            "missing unprefixed `declare i64 @write(i32, ptr, i64)` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("call i64 @write("),
            "missing unprefixed `call i64 @write(` in LLVM IR:\n{ll}"
        );
        assert!(
            !ll.contains("@sig_write"),
            "extern C function `write` must never be prefixed with `@sig_`:\n{ll}"
        );
        assert!(
            ll.contains("ptrtoint ptr "),
            "missing `ptrtoint` in LLVM IR:\n{ll}"
        );
        assert!(
            ll.contains("inttoptr i64 "),
            "missing `inttoptr` in LLVM IR:\n{ll}"
        );

        let output = Command::new(&out_bin)
            .output()
            .expect("failed to execute native FFI binary");
        let _ = std::fs::remove_file(&out_bin);

        assert_eq!(
            output.status.code(),
            Some(73),
            "Clang -O{opt_level} exit code disagreed with MIR oracle"
        );
        assert_eq!(
            output.stdout, oracle_stdout,
            "Clang -O{opt_level} stdout disagreed with MIR oracle"
        );
    }
}

#[test]
fn real_c_interop_sigillum_calls_linked_c_object_file() {
    let seq = BIN_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let tmp = std::env::temp_dir();
    let helper_c = tmp.join(format!("sigillum_c_helper_{pid}_{seq}.c"));
    let helper_o = tmp.join(format!("sigillum_c_helper_{pid}_{seq}.o"));
    let out_bin = tmp.join(format!("sigillum_c_interop_bin_{pid}_{seq}"));

    std::fs::write(
        &helper_c,
        r#"
#include <stddef.h>
#include <stdint.h>

uint64_t c_weighted_sum(const uint8_t *ptr, size_t len) {
    uint64_t acc = 0;
    for (size_t i = 0; i < len; ++i) {
        acc += (uint64_t)ptr[i] * (uint64_t)(i + 1);
    }
    return acc;
}
"#,
    )
    .expect("write C helper");

    let cc = Command::new("clang")
        .args(["-O2", "-c"])
        .arg(&helper_c)
        .arg("-o")
        .arg(&helper_o)
        .output()
        .expect("invoke clang -c on helper.c");
    assert!(
        cc.status.success(),
        "clang -c failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );

    let sgl_src = r#"
extern "C" {
    fn c_weighted_sum(ptr: *const u8, len: usize) -> u64;
}

pub fn main() -> u64 {
    // 10*1 + 20*2 + 30*3 = 10 + 40 + 90 = 140
    let data: [u8; 3] = [10u8, 20u8, 30u8];
    unsafe { c_weighted_sum(data.as_ptr(), 3usize) }
}
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("call_c.sgl", sgl_src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, sgl_src, &mut interner);
    let sema = analyze_program(&program, sgl_src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema errors:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    let mir_prog = erase_and_lower(&program, &sema, sgl_src, &interner, PtrWidth::W64);

    let opts = AotOptions {
        opt_level: 2,
        emit_obj: false,
        link_args: vec![helper_o.to_string_lossy().into_owned()],
    };
    let ll = compile_aot_with_options(&mir_prog, &out_bin, &opts)
        .expect("compile_aot_with_options linking C object failed");
    assert!(
        ll.contains("declare i64 @c_weighted_sum(ptr, i64)"),
        "missing C helper declare:\n{ll}"
    );

    let status = Command::new(&out_bin)
        .status()
        .expect("failed to run linked binary");

    let _ = std::fs::remove_file(&helper_c);
    let _ = std::fs::remove_file(&helper_o);
    let _ = std::fs::remove_file(&out_bin);

    assert_eq!(status.code(), Some(140));
}

#[test]
fn real_c_interop_c_main_links_sigillum_emit_obj_library() {
    let seq = BIN_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let tmp = std::env::temp_dir();
    let sgl_obj = tmp.join(format!("sigillum_lib_{pid}_{seq}.o"));
    let main_c = tmp.join(format!("sigillum_c_caller_{pid}_{seq}.c"));
    let out_bin = tmp.join(format!("sigillum_c_caller_bin_{pid}_{seq}"));

    // Library Sigillum module with NO `fn main`!
    let sgl_src = r#"
pub sealed fn verify_and_combine(a: u64, b: u64) -> u64
    requires a@ <= 100
    requires b@ <= 100
    ensures result@ == a@ * 2 + b@
{
    a + a + b
}
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("lib_mod.sgl", sgl_src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, sgl_src, &mut interner);
    let sema = analyze_program(&program, sgl_src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema errors:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    let mir_prog = erase_and_lower(&program, &sema, sgl_src, &interner, PtrWidth::W64);

    let opts = AotOptions {
        opt_level: 2,
        emit_obj: true,
        link_args: Vec::new(),
    };
    let ll = compile_aot_with_options(&mir_prog, &sgl_obj, &opts)
        .expect("compile_aot_with_options emit_obj failed");
    assert!(
        ll.contains("define i64 @sig_verify_and_combine(i64 %arg_0, i64 %arg_1)"),
        "expected `@sig_verify_and_combine` in library IR:\n{ll}"
    );
    assert!(
        !ll.contains("define i32 @main()"),
        "library module without `main` must not emit `@main`:\n{ll}"
    );

    std::fs::write(
        &main_c,
        r#"
#include <stdint.h>

extern uint64_t sig_verify_and_combine(uint64_t a, uint64_t b);

int main(void) {
    // 25 * 2 + 17 = 67
    return (int)sig_verify_and_combine(25, 17);
}
"#,
    )
    .expect("write C main");

    let link = Command::new("clang")
        .arg("-O2")
        .arg(&main_c)
        .arg(&sgl_obj)
        .arg("-o")
        .arg(&out_bin)
        .output()
        .expect("invoke clang to link C main + Sigillum .o");
    assert!(
        link.status.success(),
        "linking C main with Sigillum .o failed:\n{}",
        String::from_utf8_lossy(&link.stderr)
    );

    let status = Command::new(&out_bin)
        .status()
        .expect("failed to execute C-linked binary");

    let _ = std::fs::remove_file(&sgl_obj);
    let _ = std::fs::remove_file(&main_c);
    let _ = std::fs::remove_file(&out_bin);

    assert_eq!(status.code(), Some(67));
}

#[test]
fn target_header_natural_align_and_zero_clang_warnings_without_suppression() {
    let src = r#"
fn accumulate(acc: &mut u64, src: &u64) -> u64 {
    let before: u64 = *src;
    *acc = *acc + before;
    let after: u64 = *src;
    *acc + after
}

pub fn main() -> u64 {
    let x: u64 = 12u64;
    let mut acc: u64 = 30u64;
    accumulate(&mut acc, &x)
}
"#;
    let mut sm = SourceMap::new();
    let file = sm.add_file("target_header.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "sema errors:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );

    let mir_prog = erase_and_lower(&program, &sema, src, &interner, PtrWidth::W64);
    let oracle_val = eval_fn(&mir_prog, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(oracle_val, MirValue::Int(54));

    let ll = emit_llvm_ir(&mir_prog);
    let host = host_target_spec();
    assert!(
        ll.contains(&format!("target datalayout = \"{}\"", host.datalayout)),
        "missing host target datalayout in emitted IR:\n{ll}"
    );
    assert!(
        ll.contains(&format!("target triple = \"{}\"", host.triple)),
        "missing host target triple in emitted IR:\n{ll}"
    );
    // Natural `align 8` for `i64` and `ptr` in emitted unoptimized IR.
    assert!(
        ll.contains("load i64, ptr") && ll.contains(", align 8"),
        "expected explicit natural `align 8` on i64 load in emitted IR:\n{ll}"
    );
    assert!(
        ll.contains("store i64 ") && ll.contains(", align 8"),
        "expected explicit natural `align 8` on i64 store in emitted IR:\n{ll}"
    );
    assert!(
        ll.contains("load ptr, ptr") && ll.contains(", align 8"),
        "expected explicit natural `align 8` on ptr load in emitted IR:\n{ll}"
    );

    let seq = BIN_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let tmp = std::env::temp_dir();
    let ll_path = tmp.join(format!("sigillum_zero_warn_{pid}_{seq}.ll"));
    let bin_path = tmp.join(format!("sigillum_zero_warn_{pid}_{seq}.bin"));
    let opt_ll_path = tmp.join(format!("sigillum_zero_warn_opt_{pid}_{seq}.ll"));
    std::fs::write(&ll_path, &ll).expect("write .ll");

    // 1. Compile native binary with `-Werror` and NO `-Wno-override-module`: stderr MUST be empty!
    let compile_out = Command::new("clang")
        .args(["-Werror", "-O2"])
        .arg(&ll_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("invoke clang -Werror -O2");
    assert!(
        compile_out.status.success(),
        "clang -Werror -O2 failed:\n{}",
        String::from_utf8_lossy(&compile_out.stderr)
    );
    assert!(
        compile_out.stderr.is_empty(),
        "expected ZERO warnings on clang stderr without `-Wno-override-module`, got:\n{}",
        String::from_utf8_lossy(&compile_out.stderr)
    );

    // 2. Check optimized IR from `clang -Werror -S -emit-llvm -O2`: zero warnings and `align 8` loads/stores!
    let opt_out = Command::new("clang")
        .args(["-Werror", "-S", "-emit-llvm", "-O2"])
        .arg(&ll_path)
        .arg("-o")
        .arg(&opt_ll_path)
        .output()
        .expect("invoke clang -S -emit-llvm -O2");
    assert!(
        opt_out.status.success(),
        "clang -S -emit-llvm -O2 failed:\n{}",
        String::from_utf8_lossy(&opt_out.stderr)
    );
    assert!(
        opt_out.stderr.is_empty(),
        "expected ZERO warnings on clang -S -emit-llvm -O2 stderr, got:\n{}",
        String::from_utf8_lossy(&opt_out.stderr)
    );
    let opt_ll = std::fs::read_to_string(&opt_ll_path).expect("read optimized .ll");
    let accum_fn_start = opt_ll
        .find("@sig_accumulate(")
        .expect("missing @sig_accumulate in optimized IR");
    let accum_fn_body = &opt_ll[accum_fn_start..];
    let accum_fn_end = accum_fn_body
        .find("\n}\n")
        .map(|i| i + 3)
        .unwrap_or(accum_fn_body.len());
    let accum_ir = &accum_fn_body[..accum_fn_end];
    assert!(
        accum_ir.contains("load i64, ptr") && accum_ir.contains(", align 8"),
        "expected `align 8` on optimized i64 load in @sig_accumulate:\n{accum_ir}"
    );
    assert!(
        accum_ir.contains("store i64 ") && accum_ir.contains(", align 8"),
        "expected `align 8` on optimized i64 store in @sig_accumulate:\n{accum_ir}"
    );
    // With `noalias readonly` on `src: &u64` and `noalias` on `acc: &mut u64`,
    // LLVM -O2 eliminates the redundant second load of `*src` across `*acc = ...`
    // (leaving at most 2 `load i64` instructions total: one for `*src` and one for `*acc`).
    let i64_load_count = accum_ir.matches("load i64, ptr").count();
    assert_eq!(
        i64_load_count, 2,
        "expected LLVM -O2 to eliminate redundant load of `noalias readonly` `*src`:\n{accum_ir}"
    );

    // 3. Execute the compiled native binary and confirm parity with MIR oracle.
    let status = Command::new(&bin_path)
        .status()
        .expect("execute compiled binary");

    let _ = std::fs::remove_file(&ll_path);
    let _ = std::fs::remove_file(&bin_path);
    let _ = std::fs::remove_file(&opt_ll_path);

    assert_eq!(status.code(), Some(54));
}

#[test]
fn reference_aliasing_attributes_and_raw_pointer_exclusion() {
    let src = r#"
struct Empty {}

struct Pair {
    a: u64,
    b: u32,
}

extern "C" {
    fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32;
}

fn read_shared(x: &u64, p: &Pair) -> u64 {
    *x + p.a + (p.b as u64)
}

fn write_mut(dst: &mut u64, src: &u64) {
    *dst = *dst + *src;
}

fn touch_zst(u: &(), mu: &mut (), e: &Empty) -> u64 {
    let _ = u;
    let _ = mu;
    let _ = e;
    7u64
}

fn generic_ref<T>(x: &T) -> u64 {
    let _ = x;
    1u64
}

fn raw_ptrs(a: *const u8, b: *mut u8) -> u8 {
    unsafe {
        let v: u8 = *a;
        *b = v;
        let _c: i32 = memcmp(a, b as *const u8, 1usize);
        v
    }
}

pub fn main() -> u64 {
    let mut total: u64 = 10u64;
    let addend: u64 = 5u64;
    write_mut(&mut total, &addend); // 15
    let pair: Pair = Pair { a: 20u64, b: 3u32 };
    let sum: u64 = read_shared(&total, &pair); // 15 + 20 + 3 = 38
    let mut unit_val: () = ();
    let empty_val: Empty = Empty {};
    let z: u64 = touch_zst(&(), &mut unit_val, &empty_val); // 7
    let g1: u64 = generic_ref(&total); // 1
    let g2: u64 = generic_ref(&()); // 1
    let mut bytes: [u8; 2] = [4u8, 0u8];
    let p_const: *const u8 = bytes.as_ptr();
    let p_mut: *mut u8 = bytes.as_mut_ptr();
    let r: u8 = unsafe { raw_ptrs(p_const, p_mut.add(1usize)) }; // 4
    sum + z + g1 + g2 + (r as u64) // 38 + 7 + 1 + 1 + 4 = 51
}
"#;
    let (oracle, ll) = assert_mir_matches_aot(src, 2);
    assert_eq!(oracle, MirValue::Int(51));

    // Shared `&u64` (8 bytes) and `&Pair` (16 bytes repr(C)) -> `noalias readonly nonnull dereferenceable(N)`.
    assert!(
        ll.contains(
            "define i64 @sig_read_shared(\
             ptr noalias readonly nonnull dereferenceable(8) %arg_0, \
             ptr noalias readonly nonnull dereferenceable(16) %arg_1)"
        ),
        "unexpected @sig_read_shared signature:\n{ll}"
    );

    // Mutable `&mut u64` -> `noalias nonnull dereferenceable(8)` (no `readonly`), `&u64` -> `noalias readonly nonnull dereferenceable(8)`.
    assert!(
        ll.contains(
            "define void @sig_write_mut(\
             ptr noalias nonnull dereferenceable(8) %arg_0, \
             ptr noalias readonly nonnull dereferenceable(8) %arg_1)"
        ),
        "unexpected @sig_write_mut signature:\n{ll}"
    );

    // ZST refs `&()`, `&mut ()`, `&Empty` MUST omit `dereferenceable(0)`!
    assert!(
        ll.contains(
            "define i64 @sig_touch_zst(\
             ptr noalias readonly nonnull %arg_0, \
             ptr noalias nonnull %arg_1, \
             ptr noalias readonly nonnull %arg_2)"
        ),
        "unexpected @sig_touch_zst signature:\n{ll}"
    );
    assert!(
        !ll.contains("dereferenceable(0)"),
        "IR must never contain dereferenceable(0):\n{ll}"
    );

    // Monomorphized generic `&T`: `T = u64` gets `dereferenceable(8)`, `T = ()` omits `dereferenceable`.
    assert!(
        ll.contains(
            "define i64 @sig_generic_ref__u64(ptr noalias readonly nonnull dereferenceable(8) %arg_0)"
        ),
        "unexpected @sig_generic_ref__u64 signature:\n{ll}"
    );
    assert!(
        ll.contains("define i64 @sig_generic_ref__unit(ptr noalias readonly nonnull %arg_0)"),
        "unexpected @sig_generic_ref__unit signature:\n{ll}"
    );

    // Raw pointers `*const u8` / `*mut u8` MUST NOT carry aliasing attributes.
    assert!(
        ll.contains("define i8 @sig_raw_ptrs(ptr %arg_0, ptr %arg_1)"),
        "raw pointers must not have aliasing attributes:\n{ll}"
    );

    // `extern "C"` declaration MUST NOT carry aliasing attributes.
    assert!(
        ll.contains("declare i32 @memcmp(ptr, ptr, i64)"),
        "extern C declaration must not have aliasing attributes:\n{ll}"
    );
}
