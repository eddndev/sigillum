use diagnostics::{ColorMode, DiagnosticRenderer, SourceMap};
use lexer::Interner;
use mir::{
    DEFAULT_STEP_BUDGET, MirBinOp, MirProgram, MirStmt, MirValue, Rvalue, Terminator,
    erase_and_lower, eval_fn,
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
