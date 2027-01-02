use diagnostics::{ColorMode, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use mir::{
    DEFAULT_STEP_BUDGET, MAX_CALL_DEPTH, MirBinOp, MirProgram, MirStmt, MirValue, Rvalue,
    Terminator, erase_and_lower, eval_fn, eval_fn_with_io,
};
use parser::parse_source;
use sema::{PtrWidth, analyze_program};

fn lower_src(src: &str) -> MirProgram {
    let mut sm = SourceMap::new();
    let file = sm.add_file("test.sgl", src);
    let mut interner = Interner::new();
    let (program, mut diags) = parse_source(file, src, &mut interner);
    let sema = analyze_program(&program, src, &interner, &mut diags);
    assert!(
        !diags.has_errors(),
        "unexpected sema errors:\n{}",
        DiagnosticRenderer::new(&sm, ColorMode::Never).render_all(diags.as_slice())
    );
    erase_and_lower(&program, &sema, src, &interner, PtrWidth::W64)
}

#[test]
fn proof_erasure_strips_spec_theorems_axioms_ghosts_and_proof_blocks() {
    let src = r#"
spec fn double_math(x: int) -> int {
    x + x
}

theorem lemma_double(x: int)
    ensures double_math(x) == x + x
{
}

axiom ax_nonneg(x: nat)
    ensures x >= 0;

sealed fn double_exec(x: u64, ghost expected: int) -> u64
    requires x@ <= 1000
    requires expected == double_math(x@)
    ensures result@ == expected
{
    ghost let ghost_copy: int = x@;
    assert ghost_copy == x@;
    assume expected == ghost_copy + ghost_copy;
    proof {
        let proof_tmp: int = double_math(x@);
        lemma_double(x@);
        assert proof_tmp == expected;
    }
    let mut i: u64 = 0u64;
    let mut acc: u64 = 0u64;
    while i < x
        invariant 0 <= i@ && i@ <= x@
        invariant acc@ == i@ + i@
        decreases x@ - i@
    {
        i += 1u64;
        acc += 2u64;
    }
    acc
}

pub sealed fn main() -> u64 {
    double_exec(7u64, 14)
}
"#;

    let mir = lower_src(src);

    // Only executable functions survive proof erasure.
    let fn_names: Vec<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(fn_names, vec!["double_exec", "main"]);

    // Ghost parameter `expected` must be erased from signature and locals.
    let double_fn = &mir.functions[0];
    assert_eq!(double_fn.params.len(), 1);
    for local in &double_fn.locals {
        assert_ne!(local.name, "expected", "ghost parameter leaked into MIR");
        assert_ne!(local.name, "ghost_copy", "ghost let local leaked into MIR");
        assert_ne!(local.name, "proof_tmp", "proof block local leaked into MIR");
    }

    // Call site must pass only the 1 runtime argument (ghost arg erased).
    let main_fn = &mir.functions[1];
    let mut found_call = false;
    for bb in &main_fn.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign(_, Rvalue::Call { callee, args, .. }) = stmt
                && callee == "double_exec"
            {
                assert_eq!(args.len(), 1, "ghost call arg must be erased");
                found_call = true;
            }
        }
    }
    assert!(found_call, "expected call to double_exec in main");

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(14));
}

#[test]
fn interpreter_step_budget_catches_infinite_loops() {
    let cases = [
        "fn main() -> u64 { loop {} 0u64 }",
        "fn main() -> u64 { while true {} 0u64 }",
        "fn main() -> u64 { let mut x: u64 = 0u64; loop { x = x.wrapping_add(1u64); } 0u64 }",
    ];

    for src in cases {
        let mir = lower_src(src);
        let err = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET)
            .expect_err("infinite loop must trigger step budget error");
        assert!(
            err.contains("step budget exceeded"),
            "unexpected error for `{src}`: {err}"
        );
    }
}

#[test]
fn short_circuit_and_or_skip_rhs_and_match_truth_table() {
    let src = r#"
fn bump(p: &mut u64) -> bool {
    *p += 1u64;
    true
}

fn eval_and_or(zero: u64) -> u64 {
    let mut calls: u64 = 0u64;
    let a: bool = false && (10u64 / zero == 1u64);
    let b: bool = true || (10u64 / zero == 1u64);
    let c: bool = false && bump(&mut calls);
    let d: bool = true || bump(&mut calls);
    let e: bool = true && bump(&mut calls);
    let f: bool = false || bump(&mut calls);

    let mut score: u64 = calls * 10u64;
    if !a && b && !c && d && e && f {
        score += 7u64;
    }
    score
}

fn main() -> u64 {
    eval_and_or(0u64)
}
"#;

    let mir = lower_src(src);
    // `bump` must only be called twice (`e` and `f`), never for `c` or `d`, and never divide by 0.
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(27));
}

#[test]
fn nested_if_else_if_else_diverging_and_dead_code_after_return() {
    let src = r#"
fn classify(mut x: i64) -> i64 {
    if x < 0i64 {
        return -1i64;
        x = 99i64;
    } else if x == 0i64 {
        return 0i64;
    } else if x < 10i64 {
        return 1i64;
    } else {
        return 2i64;
    }
}

fn partial_diverge(x: i64) -> i64 {
    let v: i64 = if x == 0i64 {
        return 100i64;
    } else if x == 1i64 {
        20i64
    } else {
        30i64
    };
    v + 5i64
}

fn main() -> i64 {
    classify(-5i64) + classify(0i64) + classify(4i64) + classify(42i64)
        + partial_diverge(0i64) + partial_diverge(1i64) + partial_diverge(2i64)
}
"#;

    let mir = lower_src(src);
    // Confirm `classify` has no bogus `Return(None)` terminator in any block.
    let classify = mir
        .functions
        .iter()
        .find(|f| f.name == "classify")
        .expect("missing classify");
    for bb in &classify.blocks {
        assert_ne!(
            bb.term,
            Terminator::Return(None),
            "non-void `classify` must never emit `Return(None)`"
        );
    }

    // (-1) + 0 + 1 + 2 + 100 + 25 + 35 = 162
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(162));
}

#[test]
fn loops_with_break_continue_and_return_without_break() {
    let src = r#"
fn sum_odd_until(limit: u64) -> u64 {
    let mut i: u64 = 0u64;
    let mut acc: u64 = 0u64;
    while i < 100u64 {
        i += 1u64;
        if i % 2u64 == 0u64 {
            continue;
        }
        if i > limit {
            break;
        }
        acc += i;
    }
    acc
}

fn find_first_div7(start: u64) -> u64 {
    let mut x: u64 = start;
    loop {
        if x % 7u64 == 0u64 {
            return x;
        }
        x += 1u64;
    }
    0u64
}

fn loop_with_break() -> u64 {
    let mut n: u64 = 0u64;
    loop {
        n += 3u64;
        if n >= 12u64 {
            break;
        }
    }
    n
}

fn main() -> u64 {
    // odd numbers <= 9: 1 + 3 + 5 + 7 + 9 = 25
    // first multiple of 7 >= 10: 14
    // loop_with_break: 12
    sum_odd_until(9u64) + find_first_div7(10u64) + loop_with_break()
}
"#;

    let mir = lower_src(src);
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(51));
}

#[test]
fn signed_unsigned_arithmetic_shifts_and_casts() {
    let src = r#"
fn signed_ops() -> i64 {
    let a: i64 = -20i64;
    let neg_a: i64 = -a;           // 20
    let q: i64 = -17i64 / 5i64;    // -3
    let r: i64 = -17i64 % 5i64;    // -2
    let sh: u32 = 2u32;
    let ashr: i64 = -16i64 >> sh;  // -4
    let cmp_unsuffixed: i64 = if 0 < a { 100i64 } else { 1i64 }; // 1 (must be signed!)
    neg_a + q + r + ashr + cmp_unsuffixed
}

fn casts_and_unsigned_shifts() -> u64 {
    let s8: i8 = -1i8;
    let s8_to_i64: i64 = s8 as i64;         // -1 (sext)
    let s8_to_u8: u8 = s8 as u8;            // 255
    let u8_to_i64: i64 = s8_to_u8 as i64;   // 255 (zext)
    let sh4: u32 = 4u32;
    let lshr: u8 = s8_to_u8 >> sh4;         // 15 (logical shift right)
    let trunc: u8 = 0x1234u64 as u8;        // 0x34 = 52
    let b1: u64 = true as u64;              // 1
    let b0: u64 = false as u64;             // 0

    let check_sext: u64 = if s8_to_i64 == -1i64 && u8_to_i64 == 255i64 { 10u64 } else { 0u64 };
    check_sext + (lshr as u64) + (trunc as u64) + b1 + b0
}

fn main() -> i64 {
    // signed_ops: 20 + (-3) + (-2) + (-4) + 1 = 12
    // casts_and_unsigned_shifts: 10 + 15 + 52 + 1 + 0 = 78
    signed_ops() + (casts_and_unsigned_shifts() as i64)
}
"#;

    let mir = lower_src(src);
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(90));
}

#[test]
fn mut_pointers_compound_assign_and_reborrow() {
    let src = r#"
fn add_scaled(target: &mut u64, delta: u64) {
    *target += delta;
    *target *= 2u64;
}

fn forward_mut(p: &mut u64, d: u64) {
    add_scaled(&mut *p, d);
    *p -= 1u64;
}

fn main() -> u64 {
    let mut a: u64 = 5u64;
    let mut b: u64 = 2u64;
    forward_mut(&mut a, 3u64);  // (5 + 3) * 2 - 1 = 15
    forward_mut(&mut b, 4u64);  // (2 + 4) * 2 - 1 = 11
    a + b                       // 26
}
"#;

    let mir = lower_src(src);
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(26));
}

#[test]
fn wrapping_intrinsics_modular_wrap_and_no_wrap_flags() {
    let src = r#"
fn main() -> u64 {
    let w_add: u8 = 255u8.wrapping_add(1u8);    // 0
    let w_sub: u8 = 0u8.wrapping_sub(1u8);      // 255
    let w_mul: u8 = 16u8.wrapping_mul(16u8);    // 0
    let w_sadd: i8 = 127i8.wrapping_add(1i8);   // -128
    let verified: u64 = 10u64 + 20u64;          // 30 (`no_wrap = true`)

    let ok_sadd: u64 = if w_sadd == -128i8 { 1u64 } else { 0u64 };
    (w_add as u64) + (w_sub as u64) + (w_mul as u64) + ok_sadd + verified
}
"#;

    let mir = lower_src(src);

    let mut saw_wrapping_add = false;
    let mut saw_wrapping_sub = false;
    let mut saw_wrapping_mul = false;
    let mut saw_verified_add = false;

    for bb in &mir.functions[0].blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign(_, Rvalue::Binary { op, no_wrap, .. }) = stmt {
                match (op, no_wrap) {
                    (MirBinOp::Add, false) => saw_wrapping_add = true,
                    (MirBinOp::Sub, false) => saw_wrapping_sub = true,
                    (MirBinOp::Mul, false) => saw_wrapping_mul = true,
                    (MirBinOp::Add, true) => saw_verified_add = true,
                    _ => {}
                }
            }
        }
    }

    assert!(saw_wrapping_add, "expected wrapping_add with no_wrap=false");
    assert!(saw_wrapping_sub, "expected wrapping_sub with no_wrap=false");
    assert!(saw_wrapping_mul, "expected wrapping_mul with no_wrap=false");
    assert!(saw_verified_add, "expected verified `+` with no_wrap=true");

    // 0 + 255 + 0 + 1 + 30 = 286
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(286));
}

#[test]
fn arrays_repeat_slice_mutation_and_subslices() {
    let src = r#"
fn fill_range(buf: &mut [u8], val: u8) {
    let mut i: usize = 0usize;
    while i < buf.len() {
        buf[i] = val;
        i += 1usize;
    }
}

fn sum_slice(xs: &[u8]) -> u64 {
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    while i < xs.len() {
        acc += xs[i] as u64;
        i += 1usize;
    }
    acc
}

fn main() -> u64 {
    let mut buf: [u8; 8] = [1u8; 8];
    // Mutate middle sub-slice [2..6] to 5u8 -> [1, 1, 5, 5, 5, 5, 1, 1]
    fill_range(&mut buf[2usize..6usize], 5u8);
    // Compound assign on element
    buf[0usize] += 3u8; // [4, 1, 5, 5, 5, 5, 1, 1]
    let total: u64 = sum_slice(&buf);            // 4+1+20+2 = 27
    let sub: &[u8] = &buf[1usize..7usize];       // [1, 5, 5, 5, 5, 1]
    let sub2: &[u8] = &sub[1usize..5usize];      // [5, 5, 5, 5] => sum = 20
    let sub_len: u64 = sub2.len() as u64;        // 4
    let arr_len: u64 = buf.len() as u64;         // 8
    total + sum_slice(sub2) + sub_len + arr_len  // 27 + 20 + 4 + 8 = 59
}
"#;

    let mir = lower_src(src);
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(59));
}

#[test]
fn repr_c_structs_out_of_order_eval_order_and_mut_ref_fields() {
    let src = r#"
#[copy]
struct Record {
    a: u8,
    b: u64,
    c: u16,
}

fn bump(counter: &mut u64, step: u64) -> u64 {
    *counter += step;
    *counter
}

fn tweak(r: &mut Record) {
    r.a += 2u8;
    r.b += 10u64;
    r.c *= 3u16;
}

fn main() -> u64 {
    let mut step_cnt: u64 = 0u64;
    // Out-of-order initializer: `c` evaluated 1st (step_cnt=1), `a` 2nd (step_cnt=3), `b` 3rd (step_cnt=6).
    let mut rec: Record = Record {
        c: bump(&mut step_cnt, 1u64) as u16,
        a: bump(&mut step_cnt, 2u64) as u8,
        b: bump(&mut step_cnt, 3u64),
    };
    // rec = { a: 3, b: 6, c: 1 }
    tweak(&mut rec);
    // rec = { a: 5, b: 16, c: 3 }
    (rec.a as u64) * 100u64 + rec.b + (rec.c as u64) // 500 + 16 + 3 = 519
}
"#;

    let mir = lower_src(src);
    assert_eq!(mir.structs.len(), 1);
    assert_eq!(mir.structs[0].name, "Record");
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(519));
}

#[test]
fn nested_struct_array_tuple_and_compound_assign() {
    let src = r#"
#[copy]
struct Bucket {
    vals: [u32; 4],
    meta: (u64, bool),
}

fn update_tuple(t: &mut (u64, bool)) {
    t.0 += 7u64;
    t.1 = true;
}

fn main() -> u64 {
    let mut b: Bucket = Bucket {
        vals: [10u32, 20u32, 30u32, 40u32],
        meta: (5u64, false),
    };
    b.vals[2usize] += 5u32;      // 35
    update_tuple(&mut b.meta);   // (12, true)
    b.meta.0 += 3u64;            // 15
    let flag: u64 = if b.meta.1 { 1u64 } else { 0u64 };
    (b.vals[0usize] as u64) + (b.vals[2usize] as u64) + b.meta.0 + flag // 10 + 35 + 15 + 1 = 61
}
"#;

    let mir = lower_src(src);
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(61));
}

#[test]
fn two_dimensional_arrays_and_row_subslices() {
    let src = r#"
fn sum_row(row: &[u64]) -> u64 {
    let mut i: usize = 0usize;
    let mut s: u64 = 0u64;
    while i < row.len() {
        s += row[i];
        i += 1usize;
    }
    s
}

fn sum_rows(rows: &[[u64; 3]]) -> u64 {
    let mut r: usize = 0usize;
    let mut total: u64 = 0u64;
    while r < rows.len() {
        let mut c: usize = 0usize;
        while c < 3usize {
            total += rows[r][c];
            c += 1usize;
        }
        r += 1usize;
    }
    total
}

fn main() -> u64 {
    let mut mat: [[u64; 3]; 2] = [[1u64, 2u64, 3u64], [4u64, 5u64, 6u64]];
    mat[1usize][2usize] += 10u64; // 16
    let r0: u64 = sum_row(&mat[0usize]);              // 6
    let tail_rows: &[[u64; 3]] = &mat[1usize..2usize];
    let r1: u64 = sum_rows(tail_rows);                // 4 + 5 + 16 = 25
    let cell: u64 = mat[0usize][1usize];              // 2
    r0 + r1 + cell                                    // 33
}
"#;

    let mir = lower_src(src);
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(33));
}

#[test]
fn enum_lowering_unit_equality_match_and_arm_target_propagation() {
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

fn color_score(c: Color) -> u64 {
    let eq_bonus: u64 = if c == Color::Green && c != Color::Red { 10u64 } else { 0u64 };
    let base: u64 = match c {
        Color::Red => 1u64,
        Color::Green => 2u64,
        Color::Blue => 3u64,
    };
    base + eq_bonus
}

fn pick_slice<'a>(r: SearchResult, a: &'a [u64; 2], b: &'a [u64; 3]) -> &'a [u64] {
    match r {
        SearchResult::Found(_) => a,
        SearchResult::NotFound(_) => b,
    }
}

fn make_found(idx: usize) -> SearchResult {
    SearchResult::Found(idx)
}

fn main() -> u64 {
    let a: [u64; 2] = [10u64, 20u64];
    let b: [u64; 3] = [1u64, 2u64, 3u64];
    let r1: SearchResult = make_found(7usize);
    let r2: SearchResult = SearchResult::NotFound(4usize);
    let s1: &[u64] = pick_slice(r1, &a, &b); // len 2
    let s2: &[u64] = pick_slice(r2, &a, &b); // len 3
    let extracted: u64 = match r1 {
        SearchResult::Found(i) => i as u64,
        SearchResult::NotFound(_) => 0u64,
    };
    color_score(Color::Red) + color_score(Color::Green) + color_score(Color::Blue)
        + (s1.len() as u64) + (s2.len() as u64) + extracted
}
"#;

    let mir = lower_src(src);
    assert_eq!(mir.enums.len(), 2);
    assert_eq!(mir.enums[0].name, "Color");
    assert_eq!(mir.enums[0].size, 4);
    assert_eq!(mir.enums[0].align, 4);
    assert_eq!(mir.enums[0].payload_size, 0);
    assert_eq!(mir.enums[1].name, "SearchResult");
    assert_eq!(mir.enums[1].size, 16);
    assert_eq!(mir.enums[1].align, 8);
    assert_eq!(mir.enums[1].payload_size, 8);

    // Exhaustive `match` emits `Terminator::Unreachable` fallback.
    let color_fn = mir
        .functions
        .iter()
        .find(|f| f.name == "color_score")
        .unwrap();
    assert!(
        color_fn
            .blocks
            .iter()
            .any(|bb| bb.term == Terminator::Unreachable),
        "expected Unreachable fallback in exhaustive match"
    );

    // Direct call returning an enum produces `MirValue::Enum`.
    let found = eval_fn(&mir, "make_found", &[MirValue::Int(7)], DEFAULT_STEP_BUDGET)
        .expect("eval make_found failed");
    assert_eq!(
        found,
        MirValue::Enum {
            enum_id: mir::MirEnumId(1),
            variant_idx: 0,
            fields: vec![MirValue::Int(7)],
        }
    );

    // 1 + 12 + 3 + 2 + 3 + 7 = 28
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(28));
}

#[test]
fn match_nested_patterns_negative_ints_and_diverging_arms() {
    let src = r#"
#[copy]
enum Tag {
    Pair(i64, bool),
    Single(i64),
    None,
}

fn eval_pair(x: (Tag, i64)) -> i64 {
    let v: i64 = match x {
        (Tag::Pair(-5, true), 1) => { return 100i64; }
        (Tag::Pair(a, false), -2) => a * 2i64,
        (Tag::Pair(a, _), b) => a + b,
        (Tag::Single(-1), _) => 42i64,
        (Tag::Single(n), k) => n - k,
        (Tag::None, 0) => 7i64,
        (Tag::None, k) => -k,
    };
    v + 1i64
}

fn main() -> i64 {
    let r1 = eval_pair((Tag::Pair(-5i64, true), 1i64));   // 100 (early return)
    let r2 = eval_pair((Tag::Pair(3i64, false), -2i64));  // 6 + 1 = 7
    let r3 = eval_pair((Tag::Pair(4i64, true), 5i64));    // 9 + 1 = 10
    let r4 = eval_pair((Tag::Single(-1i64), 99i64));      // 42 + 1 = 43
    let r5 = eval_pair((Tag::Single(10i64), 3i64));       // 7 + 1 = 8
    let r6 = eval_pair((Tag::None, 0i64));                // 7 + 1 = 8
    let r7 = eval_pair((Tag::None, -4i64));               // 4 + 1 = 5
    r1 + r2 + r3 + r4 + r5 + r6 + r7
}
"#;

    let mir = lower_src(src);
    // 100 + 7 + 10 + 43 + 8 + 8 + 5 = 181
    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(181));
}

#[test]
fn struct_in_enum_and_enum_in_struct_mut_borrows_and_zst_payloads() {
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

fn bump_small_auto(s: &mut Small4, dx: u32, dy: u8) {
    s.x = s.x + dx;
    s.y = s.y + dy;
}

fn bump_small_explicit(s: &mut Small4, dx: u32, dy: u8) {
    (*s).x = (*s).x + dx;
    (*s).y = (*s).y + dy;
}

fn update_container(c: &mut Container, new_shape: Shape, extra: u32) {
    (*c).shape = new_shape;
    c.bonus = c.bonus + extra;
}

fn score_zst(z: ZstOnly) -> u64 {
    match z {
        ZstOnly::UnitEmpty(e) => {
            let _copy: Empty = e;
            7u64
        }
        ZstOnly::Nothing => 3u64,
    }
}

fn score_align4(a: Align4Payload) -> u64 {
    match a {
        Align4Payload::Small(s) => (s.x as u64) + (s.y as u64),
        Align4Payload::None => 0u64,
    }
}

fn score_shape(sh: Shape) -> u64 {
    match sh {
        Shape::Zst(e) => {
            let _copy: Empty = e;
            5u64
        }
        Shape::S4(s) => (s.x as u64) + (s.y as u64),
        Shape::W8(w) => {
            let f: u64 = if w.flag { 1u64 } else { 0u64 };
            (w.tag as u64) + w.val + f
        }
    }
}

fn main() -> u64 {
    let mut s: Small4 = SmallAlias { x: 10u32, y: 2u8 };
    bump_small_auto(&mut s, 5u32, 3u8);      // x=15, y=5
    bump_small_explicit(&mut s, 4u32, 1u8);  // x=19, y=6

    let z1: u64 = score_zst(ZstOnly::UnitEmpty(Empty {})); // 7
    let z2: u64 = score_zst(ZstOnly::Nothing);             // 3
    let a1: u64 = score_align4(Align4Payload::Small(s));   // 25

    let mut c = Container {
        shape: Shape::Zst(Empty {}),
        bonus: 10u32,
    };
    let c0: u64 = score_shape(c.shape) + (c.bonus as u64); // 5 + 10 = 15

    update_container(&mut c, Shape::S4(s), 2u32);          // shape=S4(19,6), bonus=12
    let c1: u64 = score_shape(c.shape) + (c.bonus as u64); // 25 + 12 = 37

    let w = Wide8 {
        tag: 4u8,
        val: 100u64,
        flag: true,
    };
    update_container(&mut c, Shape::W8(w), 8u32);          // shape=W8(4,100,true), bonus=20
    let c2: u64 = score_shape(c.shape) + (c.bonus as u64); // 105 + 20 = 125

    // 7 + 3 + 25 + 15 + 37 + 125 = 212
    z1 + z2 + a1 + c0 + c1 + c2
}
"#;

    let mir = lower_src(src);

    // Verify `MirEnumDef` repr(C) layouts across ZST, align-4, and align-8 struct payloads.
    let zst_enum = mir.enums.iter().find(|e| e.name == "ZstOnly").unwrap();
    assert_eq!(zst_enum.size, 4);
    assert_eq!(zst_enum.align, 4);
    assert_eq!(zst_enum.payload_size, 0);
    assert_eq!(zst_enum.variants.len(), 2);

    let align4_enum = mir
        .enums
        .iter()
        .find(|e| e.name == "Align4Payload")
        .unwrap();
    assert_eq!(align4_enum.size, 12);
    assert_eq!(align4_enum.align, 4);
    assert_eq!(align4_enum.payload_size, 8);
    assert_eq!(align4_enum.variants.len(), 2);

    let shape_enum = mir.enums.iter().find(|e| e.name == "Shape").unwrap();
    assert_eq!(shape_enum.size, 32);
    assert_eq!(shape_enum.align, 8);
    assert_eq!(shape_enum.payload_size, 24);
    assert_eq!(shape_enum.variants.len(), 3);

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(212));
}

#[test]
fn bounded_stack_example_proof_erasure_and_mir_oracle() {
    let src = include_str!("../../../examples/bounded_stack.sgl");
    let mir = lower_src(src);

    // Proof erasure: `spec fn`s (`stack_inv`, `prefix_eq`, `range_eq`) must not appear in MIR.
    assert!(!mir.functions.iter().any(|f| f.name == "stack_inv"));
    assert!(!mir.functions.iter().any(|f| f.name == "prefix_eq"));
    assert!(!mir.functions.iter().any(|f| f.name == "range_eq"));

    // Verified `struct` and `enum` definitions are lowered with deterministic layouts.
    assert!(mir.structs.iter().any(|s| s.name == "BoundedStack"));
    assert!(mir.structs.iter().any(|s| s.name == "PopEntry"));
    assert!(mir.enums.iter().any(|e| e.name == "StackStatus"));
    assert!(mir.enums.iter().any(|e| e.name == "PushResult"));
    assert!(mir.enums.iter().any(|e| e.name == "PopResult"));

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(84));
}

#[test]
fn recursive_sum_example_erasure_and_mir_oracle() {
    let src = include_str!("../../../examples/recursive_sum.sgl");
    let mir = lower_src(src);

    // Proof erasure: recursive `spec fn seq_sum` must be completely stripped from MIR.
    assert!(!mir.functions.iter().any(|f| f.name == "seq_sum"));
    // Verified recursive runtime function `sum_prefix_rec` survives erasure.
    assert!(mir.functions.iter().any(|f| f.name == "sum_prefix_rec"));
    assert!(mir.functions.iter().any(|f| f.name == "sum_slice_iter"));

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(95));
}

#[test]
fn interpreter_max_call_depth_guard_prevents_stack_overflow() {
    let src = r#"
fn inf(n: u64) -> u64 {
    inf(n.wrapping_add(1u64))
}

fn main() -> u64 {
    inf(0u64)
}
"#;
    let mir = lower_src(src);
    let err = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET)
        .expect_err("infinite unsealed recursion must trigger call stack depth limit error");
    assert!(
        err.contains(&MAX_CALL_DEPTH.to_string()) && err.contains("call stack depth limit"),
        "unexpected error for infinite recursion: {err}"
    );
}

#[test]
fn generic_monomorphization_deduplicates_nested_adts_and_erases_unreferenced_generics() {
    let src = r#"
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

#[copy]
enum Result<T, E> {
    Ok(T),
    Err(E),
}

// Unreferenced generic items must be completely erased from MIR.
struct UnusedGenericStruct<T> {
    v: T,
}

enum UnusedGenericEnum<T> {
    Empty,
    Full(T),
}

fn unused_generic_fn<T>(x: T) -> T {
    x
}

// Dunder collision guard: hand-named `Pair__u64__u32` alongside generic `Pair<u64, u32>`.
#[copy]
struct Pair__u64__u32 {
    raw: u64,
}

fn unwrap_or<T>(o: Option<T>, default: T) -> T {
    match o {
        Option::Some(v) => v,
        Option::None => default,
    }
}

fn first_elem<'a, T: Copy>(xs: &'a [T]) -> Option<T> {
    if xs.len() > 0usize {
        Option::Some(xs[0usize])
    } else {
        Option::None
    }
}

fn main() -> u64 {
    let p: Pair<u64, u32> = Pair { a: 10u64, b: 5u32 };
    let op: Option<Pair<u64, u32>> = Option::Some(p);
    let unwrapped_p = unwrap_or(op, Pair { a: 0u64, b: 0u32 });

    // Second call to `unwrap_or<u64>` must reuse the same monomorphic instance.
    let u1: u64 = unwrap_or(Option::Some(20u64), 0u64);
    let u2: u64 = unwrap_or(Option::None, 7u64);

    let r: Result<usize, u32> = Result::Ok(3usize);
    let rv: u64 = match r {
        Result::Ok(n) => n as u64,
        Result::Err(e) => e as u64,
    };

    let arr: [u64; 4] = [4u64, 5u64, 6u64, 7u64];
    let oa: Option<[u64; 4]> = Option::Some(arr);
    let av: u64 = match oa {
        Option::Some(a) => a[0usize] + a[3usize],
        Option::None => 0u64,
    };

    let ot: Option<(u64, bool)> = Option::Some((9u64, true));
    let tv: u64 = match ot {
        Option::Some((x, flag)) => if flag { x } else { 0u64 },
        Option::None => 0u64,
    };

    let sl: &[u64] = &arr;
    let os: Option<&[u64]> = Option::Some(sl);
    let sv: u64 = match os {
        Option::Some(s) => unwrap_or(first_elem(s), 0u64),
        Option::None => 0u64,
    };

    let hand = Pair__u64__u32 { raw: 2u64 };

    // 10 + 5 + 20 + 7 + 3 + (4+7=11) + 9 + 4 + 2 = 71
    unwrapped_p.a + (unwrapped_p.b as u64) + u1 + u2 + rv + av + tv + sv + hand.raw
}
"#;
    let mir = lower_src(src);

    // Unreferenced generics are erased.
    assert!(
        !mir.structs
            .iter()
            .any(|s| s.name.starts_with("UnusedGenericStruct"))
    );
    assert!(
        !mir.enums
            .iter()
            .any(|e| e.name.starts_with("UnusedGenericEnum"))
    );
    assert!(
        !mir.functions
            .iter()
            .any(|f| f.name.starts_with("unused_generic_fn"))
    );

    // Collision-free Polish prefix mangling + deduplication checks.
    assert_eq!(
        mir.enums.iter().filter(|e| e.name == "Option__u64").count(),
        1
    );
    assert_eq!(
        mir.enums
            .iter()
            .filter(|e| e.name == "Result__usize__u32")
            .count(),
        1
    );
    assert_eq!(
        mir.enums
            .iter()
            .filter(|e| e.name == "Option__Pair__u64__u32")
            .count(),
        1
    );
    assert_eq!(
        mir.enums
            .iter()
            .filter(|e| e.name == "Option__arr4__u64")
            .count(),
        1
    );
    assert_eq!(
        mir.enums
            .iter()
            .filter(|e| e.name == "Option__tup2__u64__bool")
            .count(),
        1
    );
    assert_eq!(
        mir.enums
            .iter()
            .filter(|e| e.name == "Option__ref__slice__u64")
            .count(),
        1
    );
    assert_eq!(
        mir.functions
            .iter()
            .filter(|f| f.name == "unwrap_or__u64")
            .count(),
        1
    );
    // Dunder collision guard: both user `Pair__u64__u32` and mono `Pair<u64, u32>` exist with distinct names.
    assert!(mir.structs.iter().any(|s| s.name == "Pair__u64__u32"));
    assert!(mir.structs.iter().any(|s| s.name == "Pair__u64__u32_m1"));

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(71));
}

#[test]
fn generic_self_and_mutual_recursion_worklist_terminates_and_evaluates() {
    let src = r#"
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

fn main() -> u64 {
    let a: u64 = countdown(5u64, 30u64);
    let b: u64 = ping(4u64, 12u64, 99u32);
    let c: u32 = pong(3u64, 7u64, 5u32);
    a + b + (c as u64) // 30 + 12 + 5 = 47
}
"#;
    let mir = lower_src(src);

    assert_eq!(
        mir.functions
            .iter()
            .filter(|f| f.name == "countdown__u64")
            .count(),
        1
    );
    assert_eq!(
        mir.functions
            .iter()
            .filter(|f| f.name == "ping__u64__u32")
            .count(),
        1
    );
    assert_eq!(
        mir.functions
            .iter()
            .filter(|f| f.name == "pong__u32__u64")
            .count(),
        1
    );

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(47));
}

#[test]
fn generic_zst_unit_instantiations_and_ref_to_unit() {
    let src = r#"
#[copy]
struct BoxVal<T> {
    v: T,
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

fn take_ref<T>(r: &T) -> u64 {
    let _ = r;
    11u64
}

fn main() -> u64 {
    let u: () = id(());
    let b: BoxVal<()> = BoxVal { v: u };
    let p: Pair<(), u64> = Pair { a: b.v, b: 19u64 };
    let o: Option<()> = Option::Some(());
    let s1: u64 = match o {
        Option::Some(()) => 10u64,
        Option::None => 0u64,
    };
    let s2: u64 = take_ref(&u);
    let s3: u64 = take_ref(&());
    // 19 + 10 + 11 + 11 = 51
    p.b + s1 + s2 + s3
}
"#;
    let mir = lower_src(src);

    let opt_unit = mir
        .enums
        .iter()
        .find(|e| e.name == "Option__unit")
        .expect("missing Option__unit");
    assert_eq!(opt_unit.size, 4);
    assert_eq!(opt_unit.align, 4);
    assert_eq!(opt_unit.payload_size, 0);

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(51));
}

#[test]
fn generic_option_example_proof_erasure_and_mir_oracle() {
    let src = include_str!("../../../examples/generic_option.sgl");
    let mir = lower_src(src);

    // Proof erasure: polymorphic `spec fn`s `is_some` and `is_ok` must be stripped from MIR.
    assert!(
        !mir.functions
            .iter()
            .any(|f| f.name == "is_some" || f.name.starts_with("is_some__"))
    );
    assert!(
        !mir.functions
            .iter()
            .any(|f| f.name == "is_ok" || f.name.starts_with("is_ok__"))
    );

    // Monomorphized generic ADTs and functions are lowered with deterministic mangled names.
    assert!(mir.enums.iter().any(|e| e.name == "Option__u64"));
    assert!(mir.enums.iter().any(|e| e.name == "Result__u64__u32"));
    assert!(mir.structs.iter().any(|s| s.name == "Pair__u64__u32"));
    assert!(mir.enums.iter().any(|e| e.name == "Option__Pair__u64__u32"));
    assert!(mir.functions.iter().any(|f| f.name == "unwrap_or__u64"));
    assert!(mir.functions.iter().any(|f| f.name == "ok_or__u64__u32"));
    assert!(
        mir.functions
            .iter()
            .any(|f| f.name == "result_unwrap_or__u64__u32")
    );
    assert!(
        mir.functions
            .iter()
            .any(|f| f.name == "make_pair__u64__u32")
    );
    assert!(
        mir.functions
            .iter()
            .any(|f| f.name == "some_pair__u64__u32")
    );
    assert!(
        mir.functions
            .iter()
            .any(|f| f.name == "slice_nonempty_len__u64")
    );

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(88));
}

#[test]
fn multi_module_mir_name_qualification_consts_and_sub_main_isolation() {
    let src = r#"
mod a {
    pub const BASE: u64 = 10u64;

    #[copy]
    pub struct Foo {
        pub x: u64,
    }

    #[copy]
    pub enum Choice<T> {
        Left(T),
        Right,
    }

    pub fn make(v: u64) -> Foo {
        Foo { x: v + BASE }
    }
}

mod b {
    pub const BASE: u64 = 25u64;

    #[copy]
    pub struct Foo {
        pub x: u64,
        pub y: u64,
    }

    pub fn main() -> u64 {
        999u64
    }
}

pub fn main() -> u64 {
    let fa: a::Foo = a::make(5u64);
    let fb: b::Foo = b::Foo { x: a::BASE, y: b::BASE };
    let ch: a::Choice<u64> = a::Choice::Left(7u64);
    let c_val: u64 = match ch {
        a::Choice::Left(v) => v,
        a::Choice::Right => 0u64,
    };
    // 15 + 10 + 25 + 7 = 57 (and b::main = 999 must NOT hijack root main!)
    fa.x + fb.x + fb.y + c_val
}
"#;

    let mir = lower_src(src);

    // Module-qualified MIR stems prevent collisions and protect root `main`.
    assert!(mir.structs.iter().any(|s| s.name == "a__Foo"));
    assert!(mir.structs.iter().any(|s| s.name == "b__Foo"));
    assert!(mir.enums.iter().any(|e| e.name == "a__Choice__u64"));
    assert!(mir.functions.iter().any(|f| f.name == "b__main"));
    assert!(mir.functions.iter().any(|f| f.name == "main"));

    let root_val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval main failed");
    assert_eq!(root_val, MirValue::Int(57));

    let sub_val =
        eval_fn(&mir, "b__main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval b__main failed");
    assert_eq!(sub_val, MirValue::Int(999));
}

#[test]
fn const_generic_ring_buffer_monomorphization_erasure_and_mir_oracle() {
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

    pub spec fn spec_is_full(&self) -> prop {
        self.len@ == N@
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

    pub fn capacity(&self) -> usize {
        N
    }

    pub fn buf_len(&self) -> usize {
        self.buf.len()
    }

    pub fn len(&self) -> usize {
        self.len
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

    pub fn pop(&mut self, fallback: T) -> T {
        if self.len == 0usize {
            return fallback;
        }
        let v: T = self.buf[self.head];
        self.head = (self.head + 1usize) % N;
        self.len -= 1usize;
        v
    }

    pub fn into_len(self) -> usize {
        self.len
    }
}

fn push_two_u64(r: &mut RingBuffer<u64, 4>, a: u64, b: u64) -> usize {
    let _ = r.push(a);
    let _ = r.push(b);
    r.len()
}

pub fn main() -> u64 {
    let mut rb4: RingBuffer<u64, 4> = RingBuffer::make_default(0u64);
    proof {
        assert rb4.spec_len() == 0;
        assert !rb4.spec_is_full();
    }
    let _ = rb4.push(10u64);
    let _ = push_two_u64(&mut rb4, 20u64, 30u64);
    let _ = rb4.push(40u64);
    let overflowed: bool = rb4.push(99u64); // false (full)
    let p1: u64 = rb4.pop(0u64);            // 10 (head=1, len=3)
    let p2: u64 = rb4.pop(0u64);            // 20 (head=2, len=2)
    let _ = rb4.push(50u64);                // tail wraps 0->1, len=3
    let _ = rb4.push(60u64);                // tail=2, len=4
    let p3: u64 = rb4.pop(0u64);            // 30 (head=3, len=3)
    let cap4: usize = rb4.capacity();       // 4
    let blen4: usize = rb4.buf_len();       // 4
    let rem4: usize = rb4.into_len();       // 3 (moves rb4)

    let mut rb2: RingBuffer<u32, 2> = RingBuffer::new(0u32);
    let _ = rb2.push(7u32);
    let _ = rb2.push(8u32);
    let q1: u32 = rb2.pop(0u32);            // 7
    let _ = rb2.push(9u32);                 // wrap
    let q2: u32 = rb2.pop(0u32);            // 8
    let q3: u32 = rb2.pop(0u32);            // 9
    let cap2: usize = rb2.capacity();       // 2

    let ov_bonus: u64 = if !overflowed { 1u64 } else { 0u64 };
    // (10 + 20 + 30) + 4 + 4 + 3 + (7 + 8 + 9) + 2 + 1 = 60 + 11 + 24 + 3 = 98
    p1 + p2 + p3 + (cap4 as u64) + (blen4 as u64) + (rem4 as u64)
        + (q1 as u64) + (q2 as u64) + (q3 as u64) + (cap2 as u64) + ov_bonus
}
"#;

    let mir = lower_src(src);

    // Proof erasure: inherent `spec fn`s and struct invariants must leave zero MIR functions.
    assert!(
        !mir.functions
            .iter()
            .any(|f| f.name.contains("spec_len") || f.name.contains("spec_is_full")),
        "erased inherent spec fn leaked into MIR"
    );

    // Monomorphized struct names & array field lengths.
    let rb4 = mir
        .structs
        .iter()
        .find(|s| s.name == "RingBuffer__u64__4")
        .expect("missing RingBuffer__u64__4");
    assert_eq!(
        rb4.fields[0],
        (
            "buf".to_string(),
            mir::MirTy::Array(
                Box::new(mir::MirTy::Int {
                    signed: false,
                    bits: 64,
                }),
                4,
            )
        )
    );
    let rb2 = mir
        .structs
        .iter()
        .find(|s| s.name == "RingBuffer__u32__2")
        .expect("missing RingBuffer__u32__2");
    assert_eq!(
        rb2.fields[0],
        (
            "buf".to_string(),
            mir::MirTy::Array(
                Box::new(mir::MirTy::Int {
                    signed: false,
                    bits: 32,
                }),
                2,
            )
        )
    );

    // Monomorphized inherent method names.
    for expected_fn in [
        "RingBuffer__new__u64__4",
        "RingBuffer__make_default__u64__4",
        "RingBuffer__push__u64__4",
        "RingBuffer__pop__u64__4",
        "RingBuffer__len__u64__4",
        "RingBuffer__capacity__u64__4",
        "RingBuffer__into_len__u64__4",
        "RingBuffer__new__u32__2",
        "RingBuffer__push__u32__2",
        "RingBuffer__pop__u32__2",
    ] {
        assert!(
            mir.functions.iter().any(|f| f.name == expected_fn),
            "missing monomorphized method `{expected_fn}` in MIR functions: {:?}",
            mir.functions.iter().map(|f| &f.name).collect::<Vec<_>>()
        );
    }

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(98));
}

#[test]
fn const_generic_param_order_nested_mangling_slice_unsizing_and_copy_auto_deref() {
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

    pub fn is_some(&self) -> bool {
        match *self {
            Self::Some(_) => true,
            Self::None => false,
        }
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

fn sum_fixed_array<const N: usize>(arr: &[u64; N]) -> u64 {
    let s: &[u64] = arr;
    sum_slice(s) + (arr.len() as u64) + (N as u64)
}

pub fn main() -> u64 {
    let fx: Fixed<3, u64> = Fixed::filled(5u64);
    let rfx: &Fixed<3, u64> = &fx;
    let tagged: (usize, u32) = rfx.tag::<u32>(11u32);
    // Auto-deref Copy `&Fixed<3, u64>` -> by-value `self`.
    let first: u64 = rfx.first_copy();

    let wrapped: Maybe<Fixed<3, u64>> = Maybe::some(fx);
    let has_val: u64 = if wrapped.is_some() { 2u64 } else { 0u64 };
    let rwrapped: &Maybe<Fixed<3, u64>> = &wrapped;
    // Auto-deref Copy `&Maybe<Fixed<3, u64>>` -> by-value `self`.
    let unwrapped: Fixed<3, u64> = rwrapped.unwrap_or(Fixed::filled(0u64));
    let empty: Maybe<u64> = Maybe::<u64>::none();
    let fallback: u64 = empty.unwrap_or(4u64);

    // sum_fixed_array([5, 5, 5]) = 15 + 3 + 3 = 21
    let arr_total: u64 = sum_fixed_array(&unwrapped.data);
    // 3 + 11 + 5 + 2 + 4 + 21 = 46
    (tagged.0 as u64) + (tagged.1 as u64) + first + has_val + fallback + arr_total
}
"#;

    let mir = lower_src(src);

    // Const-first `param_order` mangling and nested const-generic ADT inside enum.
    assert!(mir.structs.iter().any(|s| s.name == "Fixed__3__u64"));
    assert!(mir.enums.iter().any(|e| e.name == "Maybe__Fixed__3__u64"));
    assert!(mir.enums.iter().any(|e| e.name == "Maybe__u64"));
    assert!(
        mir.functions
            .iter()
            .any(|f| f.name == "Fixed__tag__3__u64__u32")
    );
    assert!(mir.functions.iter().any(|f| f.name == "sum_fixed_array__3"));
    assert!(
        mir.functions
            .iter()
            .any(|f| f.name == "Maybe__unwrap_or__Fixed__3__u64")
    );

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(46));
}

#[test]
fn trait_static_monomorphized_sort_search_erasure_and_dead_impl_omission() {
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

        // Unused concrete trait impl: must be omitted from MIR by demand-driven lowering!
        impl Ord for u32 {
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

// Inherent `cmp` coexists collision-free with `impl Ord for PacketKey`.
impl PacketKey {
    pub fn cmp(&self, _other: &Self) -> i32 {
        42i32
    }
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

fn unwrap_or_99(o: Option<usize>) -> u64 {
    match o {
        Option::Some(idx) => idx as u64,
        Option::None => 99u64,
    }
}

pub fn main() -> u64 {
    // 1. u64 sort + search
    let mut us: [u64; 5] = [50u64, 10u64, 40u64, 20u64, 30u64];
    insertion_sort(&mut us);
    let u_hit: u64 = unwrap_or_99(binary_search(&us, &30u64));  // 2
    let u_miss: u64 = unwrap_or_99(binary_search(&us, &25u64)); // 99

    // 2. i64 sort + search (including negative numbers)
    let mut is: [i64; 5] = [7i64, -20i64, 0i64, -5i64, 12i64];
    insertion_sort(&mut is);
    // sorted: [-20, -5, 0, 7, 12]
    let i_neg: u64 = unwrap_or_99(binary_search(&is, &-5i64));  // 1
    let i_zero: u64 = unwrap_or_99(binary_search(&is, &0i64));  // 2

    // 3. PacketKey sort + search + collision-free inherent vs trait cmp
    let mut pkts: [PacketKey; 4] = [
        PacketKey { priority: 2u64, seq_no: 5u64 },
        PacketKey { priority: 1u64, seq_no: 9u64 },
        PacketKey { priority: 2u64, seq_no: 1u64 },
        PacketKey { priority: 1u64, seq_no: 3u64 },
    ];
    insertion_sort(&mut pkts);
    // sorted: (1,3), (1,9), (2,1), (2,5)
    let p_target: PacketKey = PacketKey { priority: 2u64, seq_no: 1u64 };
    let p_hit: u64 = unwrap_or_99(binary_search(&pkts, &p_target)); // 2
    let inherent_sentinel: u64 = pkts[0usize].cmp(&pkts[1usize]) as u64; // 42
    let trait_cmp_ok: u64 = if Ord::cmp(&pkts[0usize], &pkts[1usize]) == -1i32 { 1u64 } else { 0u64 };

    // 4. Generic Wrapper<u64> + nested Wrapper<Wrapper<u64>>
    let mut ws: [Wrapper<u64>; 3] = [
        Wrapper { inner: 9u64 },
        Wrapper { inner: 2u64 },
        Wrapper { inner: 6u64 },
    ];
    insertion_sort(&mut ws);
    let w_target: Wrapper<u64> = Wrapper { inner: 6u64 };
    let w_hit: u64 = unwrap_or_99(binary_search(&ws, &w_target)); // 1

    let nw1: Wrapper<Wrapper<u64>> = Wrapper { inner: Wrapper { inner: 3u64 } };
    let nw2: Wrapper<Wrapper<u64>> = Wrapper { inner: Wrapper { inner: 8u64 } };
    let nw_ok: u64 = if nw1.cmp(&nw2) == -1i32 { 1u64 } else { 0u64 };

    // 2 + 99 + 1 + 2 + 2 + 42 + 1 + 1 + 1 = 151
    u_hit + u_miss + i_neg + i_zero + p_hit + inherent_sentinel + trait_cmp_ok + w_hit + nw_ok
}
"#;

    let mir = lower_src(src);
    let fn_names: Vec<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();

    // Expected monomorphized trait impl and generic function symbols.
    for expected in [
        "core__ord__impl0__Ord__u64__cmp",
        "core__ord__impl1__Ord__i64__cmp",
        "PacketKey__cmp",
        "impl3__Ord__PacketKey__cmp",
        "impl4__Ord__Wrapper__u64__cmp",
        "impl4__Ord__Wrapper__Wrapper__u64__cmp",
        "insertion_sort__u64",
        "insertion_sort__i64",
        "insertion_sort__PacketKey",
        "insertion_sort__Wrapper__u64",
        "binary_search__u64",
        "binary_search__i64",
        "binary_search__PacketKey",
        "binary_search__Wrapper__u64",
    ] {
        assert!(
            fn_names.contains(&expected),
            "missing expected MIR function `{expected}` in {fn_names:?}"
        );
    }

    // Proof erasure: no trait `spec fn le` or `law_*` theorems leak into MIR.
    for name in &fn_names {
        assert!(
            !name.ends_with("__le") && !name.contains("law_"),
            "erased trait spec fn or law leaked into MIR: `{name}`"
        );
    }

    // Dead trait impl omission: unused `impl Ord for u32` must NOT be emitted.
    assert!(
        !fn_names.iter().any(|n| n.contains("u32")),
        "unused `impl Ord for u32` should be omitted from MIR: {fn_names:?}"
    );

    // Verify direct monomorphized `Rvalue::Call` targets (zero vtables).
    let calls_in = |fname: &str| -> Vec<String> {
        let f = mir
            .functions
            .iter()
            .find(|f| f.name == fname)
            .unwrap_or_else(|| panic!("missing MIR fn `{fname}`"));
        let mut out = Vec::new();
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Assign(_, Rvalue::Call { callee, .. }) = stmt {
                    out.push(callee.clone());
                }
            }
        }
        out
    };
    assert!(
        calls_in("binary_search__u64").contains(&"core__ord__impl0__Ord__u64__cmp".to_string())
    );
    assert!(
        calls_in("binary_search__i64").contains(&"core__ord__impl1__Ord__i64__cmp".to_string())
    );
    assert!(
        calls_in("binary_search__PacketKey").contains(&"impl3__Ord__PacketKey__cmp".to_string())
    );
    assert!(
        calls_in("binary_search__Wrapper__u64")
            .contains(&"impl4__Ord__Wrapper__u64__cmp".to_string())
    );
    assert!(
        calls_in("impl4__Ord__Wrapper__u64__cmp")
            .contains(&"core__ord__impl0__Ord__u64__cmp".to_string())
    );
    assert!(
        calls_in("impl4__Ord__Wrapper__Wrapper__u64__cmp")
            .contains(&"impl4__Ord__Wrapper__u64__cmp".to_string())
    );

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(151));
}

#[test]
fn trait_all_four_call_syntaxes_and_receiver_adaptations_evaluate_identically() {
    let src = r#"
trait Ord {
    spec fn le(a: Self, b: Self) -> prop;
    fn cmp(&self, other: &Self) -> i32;
    fn is_lt(&self, other: &Self) -> bool;
    fn into_rank(self) -> i64;
    fn bump(&mut self);
}

impl Ord for i64 {
    spec fn le(a: Self, b: Self) -> prop {
        a@ <= b@
    }

    fn cmp(&self, other: &Self) -> i32 {
        if *self < *other { -1i32 } else if *self > *other { 1i32 } else { 0i32 }
    }

    // Syntax 4: `Self::cmp(&a, &b)` inside trait impl.
    fn is_lt(&self, other: &Self) -> bool {
        Self::cmp(self, other) < 0i32
    }

    fn into_rank(self) -> i64 {
        self
    }

    fn bump(&mut self) {
        *self = *self + 1i64;
    }
}

#[copy]
struct Tag {
    v: i64,
}

impl Ord for Tag {
    spec fn le(a: Self, b: Self) -> prop {
        a.v@ <= b.v@
    }

    fn cmp(&self, other: &Self) -> i32 {
        self.v.cmp(&other.v)
    }

    // Syntax 4: `Self::cmp` on a custom struct.
    fn is_lt(&self, other: &Self) -> bool {
        Self::cmp(self, other) < 0i32
    }

    fn into_rank(self) -> i64 {
        self.v
    }

    fn bump(&mut self) {
        self.v = self.v + 2i64;
    }
}

// Exercises Syntaxes 1 (`a.cmp(&b)`), 2 (`Ord::cmp(&a, &b)`), 3 (`T::cmp(&a, &b)`),
// and 4 (`Self::cmp` inside `is_lt`), plus `&T` ref-receiver, auto-deref Copy, and auto-mut-ref.
fn exercise_four_syntaxes<T: Ord + Copy>(mut a: T, b: T) -> i64 {
    let c1: i32 = a.cmp(&b);
    let c2: i32 = Ord::cmp(&a, &b);
    let c3: i32 = T::cmp(&a, &b);
    let lt: bool = a.is_lt(&b);
    let c4: i32 = if lt { -1i32 } else { 0i32 };

    // Shared ref receiver `&T` -> `&self`, and auto-deref Copy `&T` -> `self`.
    let ref_res: (i32, i64) = {
        let ra: &T = &a;
        (ra.cmp(&b), ra.into_rank())
    };
    let c_ref: i32 = ref_res.0;
    let r_copy: i64 = ref_res.1;

    // Auto-mut-ref `T` -> `&mut self`.
    a.bump();
    let after_bump: i64 = a.into_rank();

    let match_all: i64 = if c1 == c2 && c2 == c3 && c1 == c_ref && ((c1 < 0i32) == (c4 < 0i32)) {
        10i64
    } else {
        0i64
    };
    match_all + (after_bump - r_copy)
}

pub fn main() -> i64 {
    // For i64: match_all (10) + bump delta (1) = 11
    let r1: i64 = exercise_four_syntaxes(-10i64, 5i64);
    // For Tag: match_all (10) + bump delta (2) = 12
    let r2: i64 = exercise_four_syntaxes(Tag { v: 3i64 }, Tag { v: 9i64 });
    // Direct concrete turbofish `Ord::cmp::<i64>`
    let r3: i64 = if Ord::cmp::<i64>(&5i64, &5i64) == 0i32 { 1i64 } else { 0i64 };
    // 11 + 12 + 1 = 24
    r1 + r2 + r3
}
"#;

    let mir = lower_src(src);

    // Every call to `cmp` inside `exercise_four_syntaxes__i64` (method, Ord::, T::, &&T peel)
    // and inside `impl0__Ord__i64__is_lt` (`Self::cmp`) must target the EXACT same symbol.
    let expected_i64_cmp = "impl0__Ord__i64__cmp";
    let ex_i64 = mir
        .functions
        .iter()
        .find(|f| f.name == "exercise_four_syntaxes__i64")
        .expect("missing exercise_four_syntaxes__i64");
    let i64_cmp_calls: usize = ex_i64
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter(|s| {
            matches!(
                s,
                MirStmt::Assign(_, Rvalue::Call { callee, .. }) if callee == expected_i64_cmp
            )
        })
        .count();
    assert_eq!(
        i64_cmp_calls, 4,
        "expected 4 direct calls to `{expected_i64_cmp}` (a.cmp, Ord::cmp, T::cmp, ra.cmp)"
    );

    let is_lt_i64 = mir
        .functions
        .iter()
        .find(|f| f.name == "impl0__Ord__i64__is_lt")
        .expect("missing impl0__Ord__i64__is_lt");
    assert!(
        is_lt_i64.blocks.iter().flat_map(|b| &b.stmts).any(|s| {
            matches!(
                s,
                MirStmt::Assign(_, Rvalue::Call { callee, .. }) if callee == expected_i64_cmp
            )
        }),
        "expected `Self::cmp` inside `impl0__Ord__i64__is_lt` to call `{expected_i64_cmp}`"
    );

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(24));
}

#[test]
fn byte_string_literals_raw_pointers_casts_and_inclusive_subslice() {
    let src = r#"
fn sum_slice(xs: &[u8]) -> u64 {
    let mut acc: u64 = 0u64;
    let mut i: usize = 0usize;
    while i < xs.len() {
        acc += xs[i] as u64;
        i += 1usize;
    }
    acc
}

pub fn main() -> u64 {
    // Byte string literal deduplication, unsizing to `&[u8]`, indexing, inclusive subslice
    let tag_a: &[u8] = b"ABCD";
    let tag_b: &[u8; 4] = b"ABCD";
    let empty: &[u8] = b"";
    let mid: &[u8] = &tag_b[1usize..=2usize]; // "BC" = 66 + 67 = 133

    // `.as_ptr()`, `.as_mut_ptr()`, `ptr.add()`, `*p = v`, `*p.add(i)`
    let mut buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let p_mut: *mut u8 = buf.as_mut_ptr();
    let p_const: *const u8 = buf.as_ptr();
    let p_elem0: *const u8 = &buf[0usize] as *const u8;
    let p_null: *const u8 = 0usize as *const u8;

    let mut score: u64 = 0u64;
    if p_const == p_elem0 && p_const != p_null && p_null == (0usize as *const u8) {
        score += 10u64;
    }

    // `usize <-> *const T` and `*const T <-> *mut U` casts
    let addr_int: usize = p_const as usize;
    let roundtrip: *const u8 = addr_int as *const u8;
    let cast_mut: *mut u8 = p_const as *mut u8;
    if addr_int != 0usize && roundtrip == p_const && (cast_mut as *const u8) == p_const {
        score += 10u64;
    }

    unsafe {
        *p_mut = 10u8;
        *p_mut.add(2usize) = 30u8;
        let b0: u8 = *roundtrip;
        let b2: u8 = *p_const.add(2usize);
        let lit_d: u8 = *b"ABCD".as_ptr().add(3usize);
        if b0 == 10u8 && b2 == 30u8 && lit_d == b'D' {
            score += 20u64;
        }
    }

    // buf is [10, 2, 30, 4] -> sum = 46
    // mid is [66, 67] -> sum = 133
    // tag_a.len() == 4, empty.len() == 0
    // score (40) + 46 + 133 + 4 + 0 = 223
    score + sum_slice(&buf) + sum_slice(mid) + (tag_a.len() as u64) + (empty.len() as u64)
}
"#;

    let mir = lower_src(src);
    // Deduplication: `b"ABCD"` appears 3 times + `b""` appears once => 2 distinct byte literals.
    assert_eq!(mir.byte_literals.len(), 2);
    assert_eq!(mir.byte_literals[0], b"ABCD");
    assert_eq!(mir.byte_literals[1], b"");

    let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("MIR eval failed");
    assert_eq!(val, MirValue::Int(223));
}

#[test]
fn eval_fn_with_io_captures_extern_c_write_puts_strlen_memcmp_and_rejects_unknown_foreign() {
    let src = r#"
extern "C" {
    fn write(fd: i32, buf: *const u8, count: usize) -> isize;
    fn puts(s: *const u8) -> i32;
    fn strlen(s: *const u8) -> usize;
    fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32;
}

pub fn main() -> u64 {
    let msg: &[u8] = b"TLV OK\n";
    let mut stack_buf: [u8; 4] = [b'H', b'i', b'!', b'\n'];
    let mut out_ok: u64 = 0u64;

    unsafe {
        let n1: isize = write(1i32, msg.as_ptr(), msg.len());
        let n2: isize = write(1i32, stack_buf.as_ptr(), 4usize);
        let cstr: &[u8; 6] = b"hello\0";
        let slen: usize = strlen(cstr.as_ptr());
        let _p: i32 = puts(cstr.as_ptr());

        let cmp_eq: i32 = memcmp(b"Hi!\n".as_ptr(), stack_buf.as_ptr(), 4usize);
        let cmp_lt: i32 = memcmp(b"aaa".as_ptr(), b"aab".as_ptr(), 3usize);
        let cmp_gt: i32 = memcmp(b"aab".as_ptr(), b"aaa".as_ptr(), 3usize);

        if n1 == 7isize && n2 == 4isize && slen == 5usize && cmp_eq == 0i32 && cmp_lt < 0i32 && cmp_gt > 0i32 {
            out_ok = 42u64;
        }
    }
    out_ok
}
"#;

    let mir = lower_src(src);
    assert_eq!(mir.extern_fns.len(), 4);
    assert_eq!(mir.extern_fns[0].name, "write");

    let (val, io_out) = eval_fn_with_io(&mir, "main", &[], DEFAULT_STEP_BUDGET)
        .expect("MIR eval_fn_with_io failed");
    assert_eq!(val, MirValue::Int(42));
    assert_eq!(io_out, b"TLV OK\nHi!\nhello\n");

    // Unknown foreign symbol produces a clean actionable error.
    let unknown_src = r#"
extern "C" {
    fn custom_c_helper(x: u64) -> u64;
}

pub fn main() -> u64 {
    unsafe { custom_c_helper(1u64) }
}
"#;
    let unknown_mir = lower_src(unknown_src);
    let err = eval_fn_with_io(&unknown_mir, "main", &[], DEFAULT_STEP_BUDGET)
        .expect_err("unknown extern C symbol must error in interpreter");
    assert!(
        err.contains("cannot execute linked foreign extern \"C\" function `custom_c_helper`"),
        "unexpected error: {err}"
    );
    assert!(
        err.contains("sigillum run"),
        "error should point to `sigillum run`: {err}"
    );
}
