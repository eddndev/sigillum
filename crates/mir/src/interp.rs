//! Lightweight Miri-style MIR reference interpreter (test oracle only).
//!
//! Never linked into native binaries. Used for differential testing against
//! LLVM/Clang AOT binaries (carrying over Achronyme's `engine_oracle` win
//! without any runtime VM baggage).

use crate::mir::{
    LocalId, MirBinOp, MirEnumId, MirFn, MirProgram, MirStmt, MirStructId, MirTy, MirUnaryOp,
    Operand, Rvalue, Terminator,
};

/// Projection step inside a stack address (`MirAddr`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlaceElem {
    Index(usize),
    Field(usize),
}

/// Stack address pointing to a local slot or projected sub-element.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirAddr {
    pub frame: usize,
    pub local: usize,
    pub proj: Vec<PlaceElem>,
}

/// Runtime value in the MIR reference interpreter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MirValue {
    Void,
    Bool(bool),
    Int(i128),
    Ptr(MirAddr),
    Slice {
        ptr: MirAddr,
        len: usize,
    },
    Array(Vec<MirValue>),
    Tuple(Vec<MirValue>),
    Struct(MirStructId, Vec<MirValue>),
    Enum {
        enum_id: MirEnumId,
        variant_idx: u32,
        fields: Vec<MirValue>,
    },
}

struct Frame<'a> {
    func: &'a MirFn,
    bb_idx: usize,
    stmt_idx: usize,
    return_dst: Option<LocalId>,
    slots: Vec<MirValue>,
    local_tys: Vec<MirTy>,
}

/// Default instruction step budget (prevents infinite loops in tests, inspired by Artik).
pub const DEFAULT_STEP_BUDGET: u64 = 1_000_000;

/// Maximum call stack depth (prevents unbounded recursion in unsealed MIR execution).
pub const MAX_CALL_DEPTH: usize = 1024;

fn build_frame<'a>(
    program: &'a MirProgram,
    fn_name: &str,
    args: &[MirValue],
    return_dst: Option<LocalId>,
    current_depth: usize,
) -> Result<Frame<'a>, String> {
    if current_depth >= MAX_CALL_DEPTH {
        return Err(format!(
            "MIR interpreter call stack depth limit ({MAX_CALL_DEPTH}) exceeded calling `{fn_name}`"
        ));
    }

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

    let mut slots = vec![MirValue::Void; func.locals.len()];
    let local_tys: Vec<MirTy> = func.locals.iter().map(|l| l.ty.clone()).collect();
    for ((param_id, _), arg) in func.params.iter().zip(args.iter()) {
        slots[param_id.0 as usize] = arg.clone();
    }

    Ok(Frame {
        func,
        bb_idx: 0,
        stmt_idx: 0,
        return_dst,
        slots,
        local_tys,
    })
}

/// Execute a named function in `program` with `args` under `step_budget`.
pub fn eval_fn(
    program: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
    step_budget: u64,
) -> Result<MirValue, String> {
    let mut frames: Vec<Frame<'_>> = vec![build_frame(program, fn_name, args, None, 0)?];
    let mut budget = step_budget;

    loop {
        let frame_idx = frames.len() - 1;
        let func = frames[frame_idx].func;
        let bb_idx = frames[frame_idx].bb_idx;
        let stmt_idx = frames[frame_idx].stmt_idx;

        if stmt_idx == 0 {
            // Charge 1 step per basic block entry so empty infinite loops (`loop {}`, `while true {}`)
            // cannot bypass the step budget.
            if budget == 0 {
                return Err("MIR interpreter step budget exceeded".into());
            }
            budget -= 1;
        }

        let bb = &func.blocks[bb_idx];
        if stmt_idx < bb.stmts.len() {
            frames[frame_idx].stmt_idx = stmt_idx + 1;
            if budget == 0 {
                return Err("MIR interpreter step budget exceeded".into());
            }
            budget -= 1;

            match &bb.stmts[stmt_idx] {
                MirStmt::Assign(dst, Rvalue::Call { callee, args, .. }) => {
                    let arg_vals: Vec<MirValue> = args
                        .iter()
                        .map(|a| read_operand(a, &frames[frame_idx]))
                        .collect();
                    let next_frame =
                        build_frame(program, callee, &arg_vals, Some(*dst), frames.len())?;
                    frames.push(next_frame);
                }
                MirStmt::Assign(dst, rval) => {
                    let val = eval_rvalue(program, rval, frame_idx, &frames)?;
                    frames[frame_idx].slots[dst.0 as usize] = val;
                }
                MirStmt::StorePtr { ptr, val, ty } => {
                    if *ty == MirTy::Void {
                        continue;
                    }
                    let ptr_v = read_operand(ptr, &frames[frame_idx]);
                    let val_v = read_operand(val, &frames[frame_idx]);
                    match ptr_v {
                        MirValue::Ptr(addr) => {
                            let target = &mut frames[addr.frame].slots[addr.local];
                            write_at(target, &addr.proj, val_v)?;
                        }
                        other => {
                            return Err(format!("store through non-pointer `{other:?}`"));
                        }
                    }
                }
            }
            continue;
        }

        match &bb.term {
            Terminator::Goto(next) => {
                frames[frame_idx].bb_idx = next.0 as usize;
                frames[frame_idx].stmt_idx = 0;
            }
            Terminator::Branch {
                cond,
                then_bb,
                else_bb,
            } => match read_operand(cond, &frames[frame_idx]) {
                MirValue::Bool(true) => {
                    frames[frame_idx].bb_idx = then_bb.0 as usize;
                    frames[frame_idx].stmt_idx = 0;
                }
                MirValue::Bool(false) => {
                    frames[frame_idx].bb_idx = else_bb.0 as usize;
                    frames[frame_idx].stmt_idx = 0;
                }
                other => return Err(format!("branch on non-bool `{other:?}`")),
            },
            Terminator::Return(op) => {
                let ret_val = op
                    .as_ref()
                    .map(|o| read_operand(o, &frames[frame_idx]))
                    .unwrap_or(MirValue::Void);
                let popped = frames.pop().expect("active frame must exist");
                if let Some(caller) = frames.last_mut() {
                    if let Some(dst) = popped.return_dst {
                        caller.slots[dst.0 as usize] = ret_val;
                    }
                } else {
                    return Ok(ret_val);
                }
            }
            Terminator::Unreachable => {
                return Err("reached unreachable MIR terminator".into());
            }
        }
    }
}

fn read_operand(op: &Operand, frame: &Frame) -> MirValue {
    match op {
        Operand::Local(id) => frame.slots[id.0 as usize].clone(),
        Operand::ConstInt { value, ty } => MirValue::Int(truncate_int(*value, ty)),
        Operand::ConstBool(b) => MirValue::Bool(*b),
        Operand::Unit => MirValue::Void,
    }
}

fn read_at(val: &MirValue, proj: &[PlaceElem]) -> Result<MirValue, String> {
    if proj.is_empty() {
        return Ok(val.clone());
    }
    match (val, proj[0]) {
        (MirValue::Array(elems), PlaceElem::Index(i)) => {
            let elem = elems.get(i).ok_or_else(|| {
                format!(
                    "MIR interpreter array index {i} out of bounds (len {})",
                    elems.len()
                )
            })?;
            read_at(elem, &proj[1..])
        }
        (MirValue::Tuple(elems), PlaceElem::Field(i)) => {
            let elem = elems.get(i).ok_or_else(|| {
                format!(
                    "MIR interpreter tuple index {i} out of bounds (len {})",
                    elems.len()
                )
            })?;
            read_at(elem, &proj[1..])
        }
        (MirValue::Struct(_, fields), PlaceElem::Field(i)) => {
            let f = fields.get(i).ok_or_else(|| {
                format!(
                    "MIR interpreter struct field {i} out of bounds (len {})",
                    fields.len()
                )
            })?;
            read_at(f, &proj[1..])
        }
        (other, step) => Err(format!(
            "MIR interpreter cannot project `{step:?}` from `{other:?}`"
        )),
    }
}

fn write_at(val: &mut MirValue, proj: &[PlaceElem], new_val: MirValue) -> Result<(), String> {
    if proj.is_empty() {
        *val = new_val;
        return Ok(());
    }
    match (val, proj[0]) {
        (MirValue::Array(elems), PlaceElem::Index(i)) => {
            let len = elems.len();
            let elem = elems.get_mut(i).ok_or_else(|| {
                format!("MIR interpreter array store index {i} out of bounds (len {len})")
            })?;
            write_at(elem, &proj[1..], new_val)
        }
        (MirValue::Tuple(elems), PlaceElem::Field(i)) => {
            let len = elems.len();
            let elem = elems.get_mut(i).ok_or_else(|| {
                format!("MIR interpreter tuple store index {i} out of bounds (len {len})")
            })?;
            write_at(elem, &proj[1..], new_val)
        }
        (MirValue::Struct(_, fields), PlaceElem::Field(i)) => {
            let len = fields.len();
            let f = fields.get_mut(i).ok_or_else(|| {
                format!("MIR interpreter struct field store {i} out of bounds (len {len})")
            })?;
            write_at(f, &proj[1..], new_val)
        }
        (other, step) => Err(format!(
            "MIR interpreter cannot store-project `{step:?}` into `{other:?}`"
        )),
    }
}

fn resolve_addr_ty(program: &MirProgram, frame: &Frame, addr: &MirAddr) -> Result<MirTy, String> {
    let mut ty = frame.local_tys[addr.local].clone();
    for step in &addr.proj {
        match (ty, *step) {
            (MirTy::Array(inner, _), PlaceElem::Index(_)) => {
                ty = *inner;
            }
            (MirTy::Tuple(mut elems), PlaceElem::Field(i)) if i < elems.len() => {
                ty = elems.swap_remove(i);
            }
            (MirTy::Struct(sid), PlaceElem::Field(i)) => {
                let sdef = program
                    .structs
                    .get(sid.0 as usize)
                    .ok_or_else(|| format!("unknown struct id {:?}", sid))?;
                let (_, fty) = sdef
                    .fields
                    .get(i)
                    .ok_or_else(|| format!("struct `{}` field {i} out of bounds", sdef.name))?;
                ty = fty.clone();
            }
            (other, bad_step) => {
                return Err(format!(
                    "MIR interpreter invalid address projection `{bad_step:?}` on type `{other:?}`"
                ));
            }
        }
    }
    Ok(ty)
}

fn eval_rvalue(
    program: &MirProgram,
    rval: &Rvalue,
    frame_idx: usize,
    frames: &[Frame<'_>],
) -> Result<MirValue, String> {
    match rval {
        Rvalue::Use(op) => Ok(read_operand(op, &frames[frame_idx])),
        Rvalue::Unary { op, operand, ty } => {
            let v = read_operand(operand, &frames[frame_idx]);
            match (op, v) {
                (MirUnaryOp::Neg, MirValue::Int(x)) => Ok(MirValue::Int(truncate_int(-x, ty))),
                (MirUnaryOp::Not, MirValue::Bool(b)) => Ok(MirValue::Bool(!b)),
                (MirUnaryOp::Not, MirValue::Int(x)) => Ok(MirValue::Int(truncate_int(!x, ty))),
                (_, other) => Err(format!("invalid unary op `{op:?}` on `{other:?}`")),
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
                    MirBinOp::Add => MirValue::Int(truncate_int(a.wrapping_add(b), ty)),
                    MirBinOp::Sub => MirValue::Int(truncate_int(a.wrapping_sub(b), ty)),
                    MirBinOp::Mul => MirValue::Int(truncate_int(a.wrapping_mul(b), ty)),
                    MirBinOp::Div => {
                        if b == 0 {
                            return Err("division by zero in MIR interpreter".into());
                        }
                        if is_signed_min_div_neg_one(a, b, ty) {
                            return Err(
                                "signed division overflow (MIN / -1) in MIR interpreter".into()
                            );
                        }
                        MirValue::Int(truncate_int(a / b, ty))
                    }
                    MirBinOp::Rem => {
                        if b == 0 {
                            return Err("remainder by zero in MIR interpreter".into());
                        }
                        if is_signed_min_div_neg_one(a, b, ty) {
                            return Err(
                                "signed remainder overflow (MIN % -1) in MIR interpreter".into()
                            );
                        }
                        MirValue::Int(truncate_int(a % b, ty))
                    }
                    MirBinOp::BitAnd => MirValue::Int(truncate_int(a & b, ty)),
                    MirBinOp::BitOr => MirValue::Int(truncate_int(a | b, ty)),
                    MirBinOp::BitXor => MirValue::Int(truncate_int(a ^ b, ty)),
                    MirBinOp::Shl => {
                        let bits = int_bits(ty);
                        if b < 0 || b >= bits as i128 {
                            return Err(format!(
                                "shift left amount `{b}` out of range for {bits}-bit integer"
                            ));
                        }
                        MirValue::Int(truncate_int(a.wrapping_shl(b as u32), ty))
                    }
                    MirBinOp::Shr => {
                        let bits = int_bits(ty);
                        if b < 0 || b >= bits as i128 {
                            return Err(format!(
                                "shift right amount `{b}` out of range for {bits}-bit integer"
                            ));
                        }
                        let shifted = match ty {
                            MirTy::Int { signed: true, .. } => a >> (b as u32),
                            MirTy::Int {
                                signed: false,
                                bits,
                            } => {
                                let mask = if *bits >= 128 {
                                    u128::MAX
                                } else {
                                    (1u128 << *bits) - 1
                                };
                                (((a as u128) & mask) >> (b as u32)) as i128
                            }
                            _ => a >> (b as u32),
                        };
                        MirValue::Int(truncate_int(shifted, ty))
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
                (lv, rv) => Err(format!(
                    "type mismatch in MIR binary op: `{lv:?}` vs `{rv:?}`"
                )),
            }
        }
        Rvalue::Cast { operand, to, .. } => match read_operand(operand, &frames[frame_idx]) {
            MirValue::Int(x) => Ok(MirValue::Int(truncate_int(x, to))),
            MirValue::Bool(b) => Ok(MirValue::Int(if b { 1 } else { 0 })),
            other => Ok(other),
        },
        Rvalue::AddrOf(local_id) => Ok(MirValue::Ptr(MirAddr {
            frame: frame_idx,
            local: local_id.0 as usize,
            proj: Vec::new(),
        })),
        Rvalue::LoadPtr { ptr, ty } => {
            if *ty == MirTy::Void {
                return Ok(MirValue::Void);
            }
            match read_operand(ptr, &frames[frame_idx]) {
                MirValue::Ptr(addr) => {
                    let root = &frames[addr.frame].slots[addr.local];
                    read_at(root, &addr.proj)
                }
                other => Err(format!("load through non-pointer `{other:?}`")),
            }
        }
        Rvalue::Call { .. } => {
            unreachable!("Rvalue::Call is handled directly in the iterative frame loop")
        }
        Rvalue::AggregateTuple { elems, .. } => {
            let vals = elems
                .iter()
                .map(|e| read_operand(e, &frames[frame_idx]))
                .collect();
            Ok(MirValue::Tuple(vals))
        }
        Rvalue::AggregateArray { elems, .. } => {
            let vals = elems
                .iter()
                .map(|e| read_operand(e, &frames[frame_idx]))
                .collect();
            Ok(MirValue::Array(vals))
        }
        Rvalue::ArrayRepeat { val, len, .. } => {
            let v = read_operand(val, &frames[frame_idx]);
            Ok(MirValue::Array(vec![v; *len as usize]))
        }
        Rvalue::AggregateStruct { struct_id, fields } => {
            let vals = fields
                .iter()
                .map(|f| read_operand(f, &frames[frame_idx]))
                .collect();
            Ok(MirValue::Struct(*struct_id, vals))
        }
        Rvalue::AggregateEnum {
            enum_id,
            variant_idx,
            fields,
        } => {
            let vals = fields
                .iter()
                .map(|f| read_operand(f, &frames[frame_idx]))
                .collect();
            Ok(MirValue::Enum {
                enum_id: *enum_id,
                variant_idx: *variant_idx,
                fields: vals,
            })
        }
        Rvalue::EnumTag { base, enum_id } => match read_operand(base, &frames[frame_idx]) {
            MirValue::Enum {
                enum_id: eid,
                variant_idx,
                ..
            } if eid == *enum_id => Ok(MirValue::Int(variant_idx as i128)),
            other => Err(format!(
                "EnumTag on non-matching value `{other:?}` (expected enum {enum_id:?})"
            )),
        },
        Rvalue::EnumField {
            base,
            enum_id,
            variant_idx,
            field_idx,
        } => match read_operand(base, &frames[frame_idx]) {
            MirValue::Enum {
                enum_id: eid,
                variant_idx: v,
                fields,
            } if eid == *enum_id && v == *variant_idx => {
                fields.get(*field_idx as usize).cloned().ok_or_else(|| {
                    format!(
                        "enum field index {field_idx} out of bounds for variant {v} (len {})",
                        fields.len()
                    )
                })
            }
            other => Err(format!(
                "EnumField on mismatched value `{other:?}` (expected enum {enum_id:?} variant {variant_idx})"
            )),
        },
        Rvalue::MakeSlice { data_ptr, len } => {
            let ptr = match read_operand(data_ptr, &frames[frame_idx]) {
                MirValue::Ptr(addr) => addr,
                other => return Err(format!("MakeSlice data_ptr is not a pointer: `{other:?}`")),
            };
            let len = match read_operand(len, &frames[frame_idx]) {
                MirValue::Int(n) if n >= 0 => n as usize,
                other => return Err(format!("MakeSlice len is invalid: `{other:?}`")),
            };
            Ok(MirValue::Slice { ptr, len })
        }
        Rvalue::SlicePtr(op) => match read_operand(op, &frames[frame_idx]) {
            MirValue::Slice { ptr, .. } => Ok(MirValue::Ptr(ptr)),
            other => Err(format!("SlicePtr on non-slice `{other:?}`")),
        },
        Rvalue::SliceLen(op) => match read_operand(op, &frames[frame_idx]) {
            MirValue::Slice { len, .. } => Ok(MirValue::Int(len as i128)),
            other => Err(format!("SliceLen on non-slice `{other:?}`")),
        },
        Rvalue::Field { base, idx } => match read_operand(base, &frames[frame_idx]) {
            MirValue::Tuple(elems) => elems.get(*idx as usize).cloned().ok_or_else(|| {
                format!(
                    "tuple field index {idx} out of bounds (len {})",
                    elems.len()
                )
            }),
            MirValue::Struct(_, fields) => fields.get(*idx as usize).cloned().ok_or_else(|| {
                format!(
                    "struct field index {idx} out of bounds (len {})",
                    fields.len()
                )
            }),
            other => Err(format!("Field extract on non-aggregate `{other:?}`")),
        },
        Rvalue::IndexAddr {
            base,
            index,
            elem_ty,
        } => {
            let mut addr = match read_operand(base, &frames[frame_idx]) {
                MirValue::Ptr(a) => a,
                other => return Err(format!("IndexAddr base is not a pointer: `{other:?}`")),
            };
            let idx = match read_operand(index, &frames[frame_idx]) {
                MirValue::Int(n) if n >= 0 => n as usize,
                other => return Err(format!("IndexAddr index is invalid: `{other:?}`")),
            };

            let addr_ty = resolve_addr_ty(program, &frames[addr.frame], &addr)?;
            if addr_ty == *elem_ty {
                // Element-pointer offset (e.g., indexing into a sub-slice whose base ptr already
                // points to `arr[lo]`).
                match addr.proj.last_mut() {
                    Some(PlaceElem::Index(base_idx)) => {
                        *base_idx = base_idx
                            .checked_add(idx)
                            .ok_or_else(|| "MIR interpreter index overflow".to_string())?;
                    }
                    _ if idx == 0 => {}
                    _ => {
                        return Err(format!(
                            "MIR interpreter cannot offset non-array element pointer by {idx}"
                        ));
                    }
                }
            } else if matches!(&addr_ty, MirTy::Array(inner, _) if inner.as_ref() == elem_ty) {
                // Container-array indexing (including outer or inner dimensions of 2D arrays).
                addr.proj.push(PlaceElem::Index(idx));
            } else {
                return Err(format!(
                    "MIR interpreter IndexAddr type mismatch: addr points to `{addr_ty:?}`, elem_ty is `{elem_ty:?}`"
                ));
            }
            Ok(MirValue::Ptr(addr))
        }
        Rvalue::FieldAddr { base, idx, .. } => {
            let mut addr = match read_operand(base, &frames[frame_idx]) {
                MirValue::Ptr(a) => a,
                other => return Err(format!("FieldAddr base is not a pointer: `{other:?}`")),
            };
            addr.proj.push(PlaceElem::Field(*idx as usize));
            Ok(MirValue::Ptr(addr))
        }
    }
}

fn int_bits(ty: &MirTy) -> u16 {
    match ty {
        MirTy::Int { bits, .. } => *bits,
        _ => 64,
    }
}

fn is_signed_min_div_neg_one(a: i128, b: i128, ty: &MirTy) -> bool {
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

fn truncate_int(val: i128, ty: &MirTy) -> i128 {
    let MirTy::Int { signed, bits } = ty else {
        return val;
    };
    let mask = if *bits >= 128 {
        u128::MAX
    } else {
        (1u128 << *bits) - 1
    };
    let raw = (val as u128) & mask;
    if *signed {
        let sign_bit = 1u128 << (*bits - 1);
        if (raw & sign_bit) != 0 {
            (raw | !mask) as i128
        } else {
            raw as i128
        }
    } else {
        raw as i128
    }
}
