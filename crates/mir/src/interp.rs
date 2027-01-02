//! Lightweight Miri-style MIR reference interpreter (test oracle only).
//!
//! Never linked into native binaries. Used for differential testing against
//! LLVM/Clang AOT binaries (carrying over Achronyme's `engine_oracle` win
//! without any runtime VM baggage).

use crate::mir::{
    MirBinOp, MirFn, MirProgram, MirStmt, MirTy, MirUnaryOp, Operand, Rvalue, Terminator,
};

/// Runtime value in the MIR reference interpreter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MirValue {
    Void,
    Bool(bool),
    Int(i128),
    /// Stack address `(frame_index, local_index)` for `&x` / `&mut x`.
    Ptr(usize, usize),
}

/// Default instruction step budget (prevents infinite loops in tests, inspired by Artik).
pub const DEFAULT_STEP_BUDGET: u64 = 1_000_000;

/// Execute a named function in `program` with `args` under `step_budget`.
pub fn eval_fn(
    program: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
    step_budget: u64,
) -> Result<MirValue, String> {
    let mut frames: Vec<Vec<MirValue>> = Vec::new();
    let mut budget = step_budget;
    eval_call(program, fn_name, args, &mut frames, &mut budget)
}

fn eval_call(
    program: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
    frames: &mut Vec<Vec<MirValue>>,
    budget: &mut u64,
) -> Result<MirValue, String> {
    let func: &MirFn = program
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .ok_or_else(|| format!("MIR function `{fn_name}` not found"))?;

    if func.params.len() != args.len() {
        return Err(format!(
            "MIR call `{fn_name}`: expected {} arg(s), got {}",
            func.params.len(),
            args.len()
        ));
    }

    let frame_idx = frames.len();
    let mut slots = vec![MirValue::Void; func.locals.len()];
    for ((param_id, _), &arg) in func.params.iter().zip(args.iter()) {
        slots[param_id.0 as usize] = arg;
    }
    frames.push(slots);

    let mut bb_idx = 0usize;
    let result = loop {
        // Charge 1 step per basic block entry so empty infinite loops (`loop {}`, `while true {}`)
        // cannot bypass the step budget.
        if *budget == 0 {
            return Err("MIR interpreter step budget exceeded".into());
        }
        *budget -= 1;

        let bb = &func.blocks[bb_idx];
        for stmt in &bb.stmts {
            if *budget == 0 {
                return Err("MIR interpreter step budget exceeded".into());
            }
            *budget -= 1;

            match stmt {
                MirStmt::Assign(dst, rval) => {
                    let val = eval_rvalue(program, rval, frame_idx, frames, budget)?;
                    frames[frame_idx][dst.0 as usize] = val;
                }
                MirStmt::StorePtr { ptr, val, .. } => {
                    let ptr_v = read_operand(ptr, &frames[frame_idx]);
                    let val_v = read_operand(val, &frames[frame_idx]);
                    match ptr_v {
                        MirValue::Ptr(f_idx, l_idx) => {
                            frames[f_idx][l_idx] = val_v;
                        }
                        other => {
                            return Err(format!("store through non-pointer `{other:?}`"));
                        }
                    }
                }
            }
        }

        match &bb.term {
            Terminator::Goto(next) => bb_idx = next.0 as usize,
            Terminator::Branch {
                cond,
                then_bb,
                else_bb,
            } => match read_operand(cond, &frames[frame_idx]) {
                MirValue::Bool(true) => bb_idx = then_bb.0 as usize,
                MirValue::Bool(false) => bb_idx = else_bb.0 as usize,
                other => return Err(format!("branch on non-bool `{other:?}`")),
            },
            Terminator::Return(op) => {
                let v = op
                    .as_ref()
                    .map(|o| read_operand(o, &frames[frame_idx]))
                    .unwrap_or(MirValue::Void);
                break Ok(v);
            }
            Terminator::Unreachable => {
                break Err("reached unreachable MIR terminator".into());
            }
        }
    };

    frames.pop();
    result
}

fn read_operand(op: &Operand, frame: &[MirValue]) -> MirValue {
    match op {
        Operand::Local(id) => frame[id.0 as usize],
        Operand::ConstInt { value, ty } => MirValue::Int(truncate_int(*value, *ty)),
        Operand::ConstBool(b) => MirValue::Bool(*b),
        Operand::Unit => MirValue::Void,
    }
}

fn eval_rvalue(
    program: &MirProgram,
    rval: &Rvalue,
    frame_idx: usize,
    frames: &mut Vec<Vec<MirValue>>,
    budget: &mut u64,
) -> Result<MirValue, String> {
    match rval {
        Rvalue::Use(op) => Ok(read_operand(op, &frames[frame_idx])),
        Rvalue::Unary { op, operand, ty } => {
            let v = read_operand(operand, &frames[frame_idx]);
            match (op, v) {
                (MirUnaryOp::Neg, MirValue::Int(x)) => Ok(MirValue::Int(truncate_int(-x, *ty))),
                (MirUnaryOp::Not, MirValue::Bool(b)) => Ok(MirValue::Bool(!b)),
                (MirUnaryOp::Not, MirValue::Int(x)) => Ok(MirValue::Int(truncate_int(!x, *ty))),
                _ => Err(format!("invalid unary op `{op:?}` on `{v:?}`")),
            }
        }
        Rvalue::Binary {
            op,
            lhs,
            rhs,
            ty,
            no_wrap: _,
        } => {
            let l = read_operand(lhs, &frames[frame_idx]);
            let r = read_operand(rhs, &frames[frame_idx]);
            match (l, r) {
                (MirValue::Int(a), MirValue::Int(b)) => Ok(match op {
                    MirBinOp::Add => MirValue::Int(truncate_int(a.wrapping_add(b), *ty)),
                    MirBinOp::Sub => MirValue::Int(truncate_int(a.wrapping_sub(b), *ty)),
                    MirBinOp::Mul => MirValue::Int(truncate_int(a.wrapping_mul(b), *ty)),
                    MirBinOp::Div => {
                        if b == 0 {
                            return Err("division by zero in MIR interpreter".into());
                        }
                        if is_signed_min_div_neg_one(a, b, *ty) {
                            return Err(
                                "signed division overflow (MIN / -1) in MIR interpreter".into()
                            );
                        }
                        MirValue::Int(truncate_int(a / b, *ty))
                    }
                    MirBinOp::Rem => {
                        if b == 0 {
                            return Err("remainder by zero in MIR interpreter".into());
                        }
                        if is_signed_min_div_neg_one(a, b, *ty) {
                            return Err(
                                "signed remainder overflow (MIN % -1) in MIR interpreter".into()
                            );
                        }
                        MirValue::Int(truncate_int(a % b, *ty))
                    }
                    MirBinOp::BitAnd => MirValue::Int(truncate_int(a & b, *ty)),
                    MirBinOp::BitOr => MirValue::Int(truncate_int(a | b, *ty)),
                    MirBinOp::BitXor => MirValue::Int(truncate_int(a ^ b, *ty)),
                    MirBinOp::Shl => {
                        let bits = int_bits(*ty);
                        if b < 0 || b >= bits as i128 {
                            return Err(format!(
                                "shift left amount `{b}` out of range for {bits}-bit integer"
                            ));
                        }
                        MirValue::Int(truncate_int(a.wrapping_shl(b as u32), *ty))
                    }
                    MirBinOp::Shr => {
                        let bits = int_bits(*ty);
                        if b < 0 || b >= bits as i128 {
                            return Err(format!(
                                "shift right amount `{b}` out of range for {bits}-bit integer"
                            ));
                        }
                        let shifted = match *ty {
                            MirTy::Int { signed: true, .. } => a >> (b as u32),
                            MirTy::Int {
                                signed: false,
                                bits,
                            } => {
                                let mask = if bits >= 128 {
                                    u128::MAX
                                } else {
                                    (1u128 << bits) - 1
                                };
                                (((a as u128) & mask) >> (b as u32)) as i128
                            }
                            _ => a >> (b as u32),
                        };
                        MirValue::Int(truncate_int(shifted, *ty))
                    }
                    MirBinOp::Eq => MirValue::Bool(a == b),
                    MirBinOp::Ne => MirValue::Bool(a != b),
                    MirBinOp::Lt => MirValue::Bool(a < b),
                    MirBinOp::Le => MirValue::Bool(a <= b),
                    MirBinOp::Gt => MirValue::Bool(a > b),
                    MirBinOp::Ge => MirValue::Bool(a >= b),
                }),
                (MirValue::Bool(a), MirValue::Bool(b)) => match op {
                    MirBinOp::Eq => Ok(MirValue::Bool(a == b)),
                    MirBinOp::Ne => Ok(MirValue::Bool(a != b)),
                    _ => Err(format!("invalid bool binary op `{op:?}`")),
                },
                _ => Err(format!(
                    "type mismatch in MIR binary op: `{l:?}` vs `{r:?}`"
                )),
            }
        }
        Rvalue::Cast { operand, to, .. } => match read_operand(operand, &frames[frame_idx]) {
            MirValue::Int(x) => Ok(MirValue::Int(truncate_int(x, *to))),
            MirValue::Bool(b) => Ok(MirValue::Int(if b { 1 } else { 0 })),
            other => Ok(other),
        },
        Rvalue::AddrOf(local_id) => Ok(MirValue::Ptr(frame_idx, local_id.0 as usize)),
        Rvalue::LoadPtr { ptr, .. } => match read_operand(ptr, &frames[frame_idx]) {
            MirValue::Ptr(f_idx, l_idx) => Ok(frames[f_idx][l_idx]),
            other => Err(format!("load through non-pointer `{other:?}`")),
        },
        Rvalue::Call { callee, args, .. } => {
            let arg_vals: Vec<MirValue> = args
                .iter()
                .map(|a| read_operand(a, &frames[frame_idx]))
                .collect();
            eval_call(program, callee, &arg_vals, frames, budget)
        }
    }
}

fn int_bits(ty: MirTy) -> u16 {
    match ty {
        MirTy::Int { bits, .. } => bits,
        _ => 64,
    }
}

fn is_signed_min_div_neg_one(a: i128, b: i128, ty: MirTy) -> bool {
    if b != -1 {
        return false;
    }
    if let MirTy::Int { signed: true, bits } = ty {
        let min = -(1i128 << (bits - 1));
        a == min
    } else {
        false
    }
}

fn truncate_int(val: i128, ty: MirTy) -> i128 {
    let MirTy::Int { signed, bits } = ty else {
        return val;
    };
    let mask = if bits >= 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    };
    let raw = (val as u128) & mask;
    if signed {
        let sign_bit = 1u128 << (bits - 1);
        if (raw & sign_bit) != 0 {
            (raw | !mask) as i128
        } else {
            raw as i128
        }
    } else {
        raw as i128
    }
}
