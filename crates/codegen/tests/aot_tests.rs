use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use codegen::compile_aot;
use diagnostics::{ColorMode, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use mir::{DEFAULT_STEP_BUDGET, MirValue, erase_and_lower, eval_fn};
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
        | MirValue::Struct(_, _) => 0,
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
