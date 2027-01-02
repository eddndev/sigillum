//! Lightweight Miri-style MIR reference interpreter (test oracle only).
//!
//! Never linked into native binaries. Used for differential testing against
//! LLVM/Clang AOT binaries (carrying over Achronyme's `engine_oracle` win
//! without any runtime VM baggage).

use std::cmp::Ordering;
use std::collections::HashMap;

use crate::mir::{
    LocalId, MirBinOp, MirEnumId, MirFn, MirProgram, MirStmt, MirStructId, MirTy, MirUnaryOp,
    Operand, Rvalue, Terminator,
};

/// Projection step inside a stack address (`MirAddr::Stack`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PlaceElem {
    Index(usize),
    Field(usize),
}

/// Memory address in the MIR reference interpreter.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MirAddr {
    /// Stack address pointing to a local slot or projected sub-element.
    Stack {
        frame: usize,
        local: usize,
        proj: Vec<PlaceElem>,
    },
    /// Immutable static byte-string literal address at `program.byte_literals[id][offset..]`.
    GlobalBytes { id: usize, offset: usize },
    /// Raw integer address produced by `usize as *const T` / `*mut T` (e.g., null `0`).
    Raw(u64),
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

struct PtrTable {
    next_raw: u64,
    canon_to_raw: HashMap<MirAddr, u64>,
    raw_to_addr: HashMap<u64, MirAddr>,
}

impl PtrTable {
    fn new() -> Self {
        Self {
            next_raw: 0x1000_0000,
            canon_to_raw: HashMap::new(),
            raw_to_addr: HashMap::new(),
        }
    }

    fn ptr_to_int(&mut self, addr: &MirAddr) -> u64 {
        if let MirAddr::Raw(v) = addr {
            return *v;
        }
        let key = canonical_addr(addr);
        if let Some(&raw) = self.canon_to_raw.get(&key) {
            return raw;
        }
        let raw = self.next_raw;
        self.next_raw = self.next_raw.wrapping_add(8);
        self.canon_to_raw.insert(key, raw);
        self.raw_to_addr.insert(raw, addr.clone());
        raw
    }

    fn int_to_ptr(&self, raw: u64) -> MirAddr {
        if let Some(addr) = self.raw_to_addr.get(&raw) {
            addr.clone()
        } else {
            MirAddr::Raw(raw)
        }
    }
}

fn canonical_addr(addr: &MirAddr) -> MirAddr {
    match addr {
        MirAddr::Stack { frame, local, proj } => {
            let mut trimmed = proj.clone();
            while matches!(
                trimmed.last(),
                Some(PlaceElem::Index(0) | PlaceElem::Field(0))
            ) {
                trimmed.pop();
            }
            MirAddr::Stack {
                frame: *frame,
                local: *local,
                proj: trimmed,
            }
        }
        other => other.clone(),
    }
}

fn ptr_eq(a: &MirAddr, b: &MirAddr) -> bool {
    canonical_addr(a) == canonical_addr(b)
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
    eval_fn_with_io(program, fn_name, args, step_budget).map(|(v, _)| v)
}

/// Execute a named function in `program` with `args` under `step_budget`,
/// returning both the return value and captured I/O output bytes from built-in
/// `extern "C"` shims (`write`, `puts`).
pub fn eval_fn_with_io(
    program: &MirProgram,
    fn_name: &str,
    args: &[MirValue],
    step_budget: u64,
) -> Result<(MirValue, Vec<u8>), String> {
    let mut frames: Vec<Frame<'_>> = vec![build_frame(program, fn_name, args, None, 0)?];
    let mut budget = step_budget;
    let mut io_out: Vec<u8> = Vec::new();
    let mut ptr_table = PtrTable::new();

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
                MirStmt::Assign(
                    dst,
                    Rvalue::Call {
                        callee,
                        args,
                        ret_ty,
                        is_extern,
                    },
                ) => {
                    let arg_vals: Vec<MirValue> = args
                        .iter()
                        .map(|a| read_operand(a, &frames[frame_idx]))
                        .collect();
                    if *is_extern {
                        let val = eval_extern_call(
                            program,
                            &frames,
                            callee,
                            &arg_vals,
                            ret_ty,
                            &mut io_out,
                        )?;
                        frames[frame_idx].slots[dst.0 as usize] = val;
                    } else {
                        let next_frame =
                            build_frame(program, callee, &arg_vals, Some(*dst), frames.len())?;
                        frames.push(next_frame);
                    }
                }
                MirStmt::Assign(dst, rval) => {
                    let val = eval_rvalue(program, rval, frame_idx, &frames, &mut ptr_table)?;
                    frames[frame_idx].slots[dst.0 as usize] = val;
                }
                MirStmt::StorePtr { ptr, val, ty } => {
                    if *ty == MirTy::Void {
                        continue;
                    }
                    let ptr_v = read_operand(ptr, &frames[frame_idx]);
                    let val_v = read_operand(val, &frames[frame_idx]);
                    match ptr_v {
                        MirValue::Ptr(MirAddr::Stack { frame, local, proj }) => {
                            if frame >= frames.len() {
                                return Err(
                                    "MIR interpreter dangling stack pointer on store".into()
                                );
                            }
                            let eff_proj = resolve_stack_proj_for_ty(
                                program,
                                &frames[frame],
                                local,
                                &proj,
                                ty,
                            )?;
                            let target = &mut frames[frame].slots[local];
                            write_at(target, &eff_proj, val_v)?;
                        }
                        MirValue::Ptr(MirAddr::GlobalBytes { .. }) => {
                            return Err(
                                "MIR interpreter cannot store through immutable byte-string literal pointer"
                                    .into(),
                            );
                        }
                        MirValue::Ptr(MirAddr::Raw(raw)) => {
                            return Err(format!(
                                "MIR interpreter cannot store through raw integer pointer `0x{raw:x}`"
                            ));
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
                    return Ok((ret_val, io_out));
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
        Operand::GlobalBytes(id) => MirValue::Ptr(MirAddr::GlobalBytes {
            id: *id as usize,
            offset: 0,
        }),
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

fn resolve_stack_ty(
    program: &MirProgram,
    frame: &Frame,
    local: usize,
    proj: &[PlaceElem],
) -> Result<MirTy, String> {
    let mut ty = frame.local_tys[local].clone();
    for step in proj {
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

/// Descend zero-offset container projections (e.g., `[T; N]` -> `Index(0)` -> `T`)
/// when a raw pointer to an array or aggregate base is dereferenced at its first element type.
fn resolve_stack_proj_for_ty(
    program: &MirProgram,
    frame: &Frame,
    local: usize,
    proj: &[PlaceElem],
    target_ty: &MirTy,
) -> Result<Vec<PlaceElem>, String> {
    let mut eff = proj.to_vec();
    let mut ty = resolve_stack_ty(program, frame, local, &eff)?;
    while ty != *target_ty {
        match ty {
            MirTy::Array(inner, _) => {
                eff.push(PlaceElem::Index(0));
                ty = *inner;
            }
            MirTy::Tuple(mut elems) if !elems.is_empty() => {
                eff.push(PlaceElem::Field(0));
                ty = elems.swap_remove(0);
            }
            MirTy::Struct(sid) => {
                let Some(sdef) = program.structs.get(sid.0 as usize) else {
                    break;
                };
                let Some((_, fty)) = sdef.fields.first() else {
                    break;
                };
                eff.push(PlaceElem::Field(0));
                ty = fty.clone();
            }
            _ => break,
        }
    }
    Ok(eff)
}

fn read_byte_slice(
    program: &MirProgram,
    frames: &[Frame<'_>],
    addr: &MirAddr,
    len: usize,
) -> Result<Vec<u8>, String> {
    match addr {
        MirAddr::GlobalBytes { id, offset } => {
            let bytes = program
                .byte_literals
                .get(*id)
                .ok_or_else(|| format!("MIR interpreter invalid byte literal id `{id}`"))?;
            let end = offset
                .checked_add(len)
                .ok_or_else(|| "MIR interpreter byte slice length overflow".to_string())?;
            if end > bytes.len() {
                return Err(format!(
                    "MIR interpreter byte literal read out of bounds: {offset}..{end} (len {})",
                    bytes.len()
                ));
            }
            Ok(bytes[*offset..end].to_vec())
        }
        MirAddr::Stack { frame, local, proj } => {
            if *frame >= frames.len() {
                return Err("MIR interpreter dangling stack pointer in extern call".into());
            }
            let frame_ref = &frames[*frame];
            let root = &frame_ref.slots[*local];

            if let Some(&PlaceElem::Index(start_idx)) = proj.last() {
                let parent_proj = &proj[..proj.len() - 1];
                let parent_ty = resolve_stack_ty(program, frame_ref, *local, parent_proj)?;
                let parent_val = read_at(root, parent_proj)?;
                if let (MirTy::Array(elem_ty, _), MirValue::Array(elems)) = (parent_ty, parent_val)
                {
                    if !matches!(elem_ty.as_ref(), MirTy::Int { bits: 8, .. }) {
                        return Err(format!(
                            "MIR interpreter expected byte array `[u8; N]`, found `[{elem_ty:?}; _]`"
                        ));
                    }
                    let end = start_idx
                        .checked_add(len)
                        .ok_or_else(|| "MIR interpreter byte slice length overflow".to_string())?;
                    if end > elems.len() {
                        return Err(format!(
                            "MIR interpreter stack byte read out of bounds: {start_idx}..{end} (len {})",
                            elems.len()
                        ));
                    }
                    let mut out = Vec::with_capacity(len);
                    for elem in &elems[start_idx..end] {
                        match elem {
                            MirValue::Int(v) => out.push(*v as u8),
                            other => {
                                return Err(format!(
                                    "MIR interpreter uninitialized or non-byte element `{other:?}`"
                                ));
                            }
                        }
                    }
                    return Ok(out);
                }
            }

            let val_ty = resolve_stack_ty(program, frame_ref, *local, proj)?;
            let val = read_at(root, proj)?;
            match (val_ty, val) {
                (MirTy::Array(elem_ty, _), MirValue::Array(elems)) => {
                    if !matches!(elem_ty.as_ref(), MirTy::Int { bits: 8, .. }) {
                        return Err(format!(
                            "MIR interpreter expected byte array `[u8; N]`, found `[{elem_ty:?}; _]`"
                        ));
                    }
                    if len > elems.len() {
                        return Err(format!(
                            "MIR interpreter stack byte read out of bounds: 0..{len} (len {})",
                            elems.len()
                        ));
                    }
                    let mut out = Vec::with_capacity(len);
                    for elem in &elems[..len] {
                        match elem {
                            MirValue::Int(v) => out.push(*v as u8),
                            other => {
                                return Err(format!(
                                    "MIR interpreter uninitialized or non-byte element `{other:?}`"
                                ));
                            }
                        }
                    }
                    Ok(out)
                }
                (MirTy::Int { bits: 8, .. }, MirValue::Int(v)) => {
                    if len == 0 {
                        Ok(Vec::new())
                    } else if len == 1 {
                        Ok(vec![v as u8])
                    } else {
                        Err(format!(
                            "MIR interpreter cannot read {len} bytes from single byte local"
                        ))
                    }
                }
                (_, _) if len == 0 => Ok(Vec::new()),
                (ty, other) => Err(format!(
                    "MIR interpreter cannot read {len} bytes from `{ty:?}` value `{other:?}`"
                )),
            }
        }
        MirAddr::Raw(raw) => {
            if len == 0 {
                Ok(Vec::new())
            } else {
                Err(format!(
                    "MIR interpreter cannot read {len} bytes from raw integer pointer `0x{raw:x}`"
                ))
            }
        }
    }
}

fn read_cstr(
    program: &MirProgram,
    frames: &[Frame<'_>],
    addr: &MirAddr,
) -> Result<Vec<u8>, String> {
    match addr {
        MirAddr::GlobalBytes { id, offset } => {
            let bytes = program
                .byte_literals
                .get(*id)
                .ok_or_else(|| format!("MIR interpreter invalid byte literal id `{id}`"))?;
            if *offset >= bytes.len() {
                return Err(format!(
                    "MIR interpreter C string read out of bounds at offset {offset} (len {})",
                    bytes.len()
                ));
            }
            let slice = &bytes[*offset..];
            let nul_pos = slice.iter().position(|&b| b == 0).ok_or_else(|| {
                "MIR interpreter C string is not NUL-terminated before end of byte literal"
                    .to_string()
            })?;
            Ok(slice[..nul_pos].to_vec())
        }
        MirAddr::Stack { frame, local, proj } => {
            if *frame >= frames.len() {
                return Err("MIR interpreter dangling stack pointer in extern call".into());
            }
            let frame_ref = &frames[*frame];
            let root = &frame_ref.slots[*local];

            let (elems, start_idx) = if let Some(&PlaceElem::Index(start_idx)) = proj.last() {
                let parent_proj = &proj[..proj.len() - 1];
                let parent_ty = resolve_stack_ty(program, frame_ref, *local, parent_proj)?;
                let parent_val = read_at(root, parent_proj)?;
                match (parent_ty, parent_val) {
                    (MirTy::Array(elem_ty, _), MirValue::Array(elems))
                        if matches!(elem_ty.as_ref(), MirTy::Int { bits: 8, .. }) =>
                    {
                        (elems, start_idx)
                    }
                    (ty, _) => {
                        return Err(format!(
                            "MIR interpreter expected byte array for C string, found `{ty:?}`"
                        ));
                    }
                }
            } else {
                let val_ty = resolve_stack_ty(program, frame_ref, *local, proj)?;
                let val = read_at(root, proj)?;
                match (val_ty, val) {
                    (MirTy::Array(elem_ty, _), MirValue::Array(elems))
                        if matches!(elem_ty.as_ref(), MirTy::Int { bits: 8, .. }) =>
                    {
                        (elems, 0)
                    }
                    (ty, _) => {
                        return Err(format!(
                            "MIR interpreter expected byte array for C string, found `{ty:?}`"
                        ));
                    }
                }
            };

            if start_idx >= elems.len() {
                return Err(format!(
                    "MIR interpreter C string start index {start_idx} out of bounds (len {})",
                    elems.len()
                ));
            }
            let mut out = Vec::new();
            for elem in &elems[start_idx..] {
                match elem {
                    MirValue::Int(v) => {
                        let b = *v as u8;
                        if b == 0 {
                            return Ok(out);
                        }
                        out.push(b);
                    }
                    other => {
                        return Err(format!(
                            "MIR interpreter uninitialized or non-byte element `{other:?}` in C string"
                        ));
                    }
                }
            }
            Err("MIR interpreter C string is not NUL-terminated within stack buffer".into())
        }
        MirAddr::Raw(raw) => Err(format!(
            "MIR interpreter cannot read C string from raw integer pointer `0x{raw:x}`"
        )),
    }
}

fn eval_extern_call(
    program: &MirProgram,
    frames: &[Frame<'_>],
    callee: &str,
    args: &[MirValue],
    ret_ty: &MirTy,
    io_out: &mut Vec<u8>,
) -> Result<MirValue, String> {
    match callee {
        "write" => {
            if args.len() != 3 {
                return Err(format!(
                    "MIR interpreter extern `write` expects 3 args (fd, ptr, len), got {}",
                    args.len()
                ));
            }
            let fd = match args[0] {
                MirValue::Int(n) => n,
                ref other => {
                    return Err(format!(
                        "MIR interpreter extern `write` expects integer fd, got `{other:?}`"
                    ));
                }
            };
            if fd != 1 && fd != 2 {
                return Err(format!(
                    "MIR interpreter extern `write` only supports fd 1 (stdout) or 2 (stderr), got {fd}"
                ));
            }
            let addr = match &args[1] {
                MirValue::Ptr(a) => a,
                other => {
                    return Err(format!(
                        "MIR interpreter extern `write` expects pointer buf, got `{other:?}`"
                    ));
                }
            };
            let len = match args[2] {
                MirValue::Int(n) if n >= 0 => usize::try_from(n)
                    .map_err(|_| format!("MIR interpreter extern `write` length overflow: {n}"))?,
                ref other => {
                    return Err(format!(
                        "MIR interpreter extern `write` expects non-negative length, got `{other:?}`"
                    ));
                }
            };
            let bytes = read_byte_slice(program, frames, addr, len)?;
            io_out.extend_from_slice(&bytes);
            if *ret_ty == MirTy::Void {
                Ok(MirValue::Void)
            } else {
                Ok(MirValue::Int(truncate_int(len as i128, ret_ty)))
            }
        }
        "memcmp" => {
            if args.len() != 3 {
                return Err(format!(
                    "MIR interpreter extern `memcmp` expects 3 args (s1, s2, n), got {}",
                    args.len()
                ));
            }
            let a1 = match &args[0] {
                MirValue::Ptr(a) => a,
                other => {
                    return Err(format!(
                        "MIR interpreter extern `memcmp` expects pointer s1, got `{other:?}`"
                    ));
                }
            };
            let a2 = match &args[1] {
                MirValue::Ptr(a) => a,
                other => {
                    return Err(format!(
                        "MIR interpreter extern `memcmp` expects pointer s2, got `{other:?}`"
                    ));
                }
            };
            let n = match args[2] {
                MirValue::Int(v) if v >= 0 => usize::try_from(v)
                    .map_err(|_| format!("MIR interpreter extern `memcmp` length overflow: {v}"))?,
                ref other => {
                    return Err(format!(
                        "MIR interpreter extern `memcmp` expects non-negative length, got `{other:?}`"
                    ));
                }
            };
            let b1 = read_byte_slice(program, frames, a1, n)?;
            let b2 = read_byte_slice(program, frames, a2, n)?;
            let cmp = match b1.cmp(&b2) {
                Ordering::Less => -1i128,
                Ordering::Equal => 0i128,
                Ordering::Greater => 1i128,
            };
            if *ret_ty == MirTy::Void {
                Ok(MirValue::Void)
            } else {
                Ok(MirValue::Int(truncate_int(cmp, ret_ty)))
            }
        }
        "strlen" => {
            if args.len() != 1 {
                return Err(format!(
                    "MIR interpreter extern `strlen` expects 1 arg (s), got {}",
                    args.len()
                ));
            }
            let addr = match &args[0] {
                MirValue::Ptr(a) => a,
                other => {
                    return Err(format!(
                        "MIR interpreter extern `strlen` expects pointer s, got `{other:?}`"
                    ));
                }
            };
            let bytes = read_cstr(program, frames, addr)?;
            if *ret_ty == MirTy::Void {
                Ok(MirValue::Void)
            } else {
                Ok(MirValue::Int(truncate_int(bytes.len() as i128, ret_ty)))
            }
        }
        "puts" => {
            if args.len() != 1 {
                return Err(format!(
                    "MIR interpreter extern `puts` expects 1 arg (s), got {}",
                    args.len()
                ));
            }
            let addr = match &args[0] {
                MirValue::Ptr(a) => a,
                other => {
                    return Err(format!(
                        "MIR interpreter extern `puts` expects pointer s, got `{other:?}`"
                    ));
                }
            };
            let bytes = read_cstr(program, frames, addr)?;
            let written = bytes.len() + 1;
            io_out.extend_from_slice(&bytes);
            io_out.push(b'\n');
            if *ret_ty == MirTy::Void {
                Ok(MirValue::Void)
            } else {
                Ok(MirValue::Int(truncate_int(written as i128, ret_ty)))
            }
        }
        _ => Err(format!(
            "MIR interpreter cannot execute linked foreign extern \"C\" function `{callee}`; use `sigillum run` or `sigillum build`"
        )),
    }
}

fn eval_rvalue(
    program: &MirProgram,
    rval: &Rvalue,
    frame_idx: usize,
    frames: &[Frame<'_>],
    ptr_table: &mut PtrTable,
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
                (MirValue::Ptr(a), MirValue::Ptr(b)) => match op {
                    MirBinOp::Eq => Ok(MirValue::Bool(ptr_eq(&a, &b))),
                    MirBinOp::Ne => Ok(MirValue::Bool(!ptr_eq(&a, &b))),
                    _ => Err(format!("invalid pointer binary op `{op:?}`")),
                },
                (lv, rv) => Err(format!(
                    "type mismatch in MIR binary op: `{lv:?}` vs `{rv:?}`"
                )),
            }
        }
        Rvalue::Cast { operand, to, .. } => match read_operand(operand, &frames[frame_idx]) {
            MirValue::Int(x) if *to == MirTy::Ptr => {
                let ptr_bits = program.ptr_width.bits();
                let mask = if ptr_bits >= 64 {
                    u64::MAX
                } else {
                    (1u64 << ptr_bits) - 1
                };
                let raw = (x as u64) & mask;
                Ok(MirValue::Ptr(ptr_table.int_to_ptr(raw)))
            }
            MirValue::Ptr(addr) if matches!(to, MirTy::Int { .. }) => {
                let raw = ptr_table.ptr_to_int(&addr);
                Ok(MirValue::Int(truncate_int(raw as i128, to)))
            }
            MirValue::Int(x) => Ok(MirValue::Int(truncate_int(x, to))),
            MirValue::Bool(b) => Ok(MirValue::Int(if b { 1 } else { 0 })),
            other => Ok(other),
        },
        Rvalue::AddrOf(local_id) => Ok(MirValue::Ptr(MirAddr::Stack {
            frame: frame_idx,
            local: local_id.0 as usize,
            proj: Vec::new(),
        })),
        Rvalue::LoadPtr { ptr, ty } => {
            if *ty == MirTy::Void {
                return Ok(MirValue::Void);
            }
            match read_operand(ptr, &frames[frame_idx]) {
                MirValue::Ptr(MirAddr::Stack { frame, local, proj }) => {
                    if frame >= frames.len() {
                        return Err("MIR interpreter dangling stack pointer on load".into());
                    }
                    let eff_proj =
                        resolve_stack_proj_for_ty(program, &frames[frame], local, &proj, ty)?;
                    let root = &frames[frame].slots[local];
                    read_at(root, &eff_proj)
                }
                MirValue::Ptr(MirAddr::GlobalBytes { id, offset }) => {
                    let bytes = program
                        .byte_literals
                        .get(id)
                        .ok_or_else(|| format!("MIR interpreter invalid byte literal id `{id}`"))?;
                    match ty {
                        MirTy::Int { signed, bits: 8 } => {
                            let &b = bytes.get(offset).ok_or_else(|| {
                                format!(
                                    "MIR interpreter byte literal index {offset} out of bounds (len {})",
                                    bytes.len()
                                )
                            })?;
                            let v = if *signed {
                                (b as i8) as i128
                            } else {
                                b as i128
                            };
                            Ok(MirValue::Int(v))
                        }
                        MirTy::Array(elem, len)
                            if matches!(elem.as_ref(), MirTy::Int { bits: 8, .. }) =>
                        {
                            let signed = matches!(elem.as_ref(), MirTy::Int { signed: true, .. });
                            let end = offset.checked_add(*len as usize).ok_or_else(|| {
                                "MIR interpreter byte literal array load overflow".to_string()
                            })?;
                            if end > bytes.len() {
                                return Err(format!(
                                    "MIR interpreter byte literal array load out of bounds: {offset}..{end} (len {})",
                                    bytes.len()
                                ));
                            }
                            let elems = bytes[offset..end]
                                .iter()
                                .map(|&b| {
                                    MirValue::Int(if signed {
                                        (b as i8) as i128
                                    } else {
                                        b as i128
                                    })
                                })
                                .collect();
                            Ok(MirValue::Array(elems))
                        }
                        other => Err(format!(
                            "MIR interpreter cannot load type `{other:?}` from byte-string literal"
                        )),
                    }
                }
                MirValue::Ptr(MirAddr::Raw(raw)) => Err(format!(
                    "MIR interpreter cannot load through raw integer pointer `0x{raw:x}`"
                )),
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
            let addr = match read_operand(base, &frames[frame_idx]) {
                MirValue::Ptr(a) => a,
                other => return Err(format!("IndexAddr base is not a pointer: `{other:?}`")),
            };
            let idx = match read_operand(index, &frames[frame_idx]) {
                MirValue::Int(n) if n >= 0 => n as usize,
                other => return Err(format!("IndexAddr index is invalid: `{other:?}`")),
            };

            match addr {
                MirAddr::GlobalBytes { id, offset } => {
                    if *elem_ty == MirTy::Void || idx == 0 {
                        return Ok(MirValue::Ptr(MirAddr::GlobalBytes { id, offset }));
                    }
                    if !matches!(elem_ty, MirTy::Int { bits: 8, .. }) {
                        return Err(format!(
                            "MIR interpreter IndexAddr on byte literal requires 8-bit elem_ty, got `{elem_ty:?}`"
                        ));
                    }
                    let new_offset = offset
                        .checked_add(idx)
                        .ok_or_else(|| "MIR interpreter GlobalBytes index overflow".to_string())?;
                    Ok(MirValue::Ptr(MirAddr::GlobalBytes {
                        id,
                        offset: new_offset,
                    }))
                }
                MirAddr::Raw(raw) => {
                    if *elem_ty == MirTy::Void || idx == 0 {
                        return Ok(MirValue::Ptr(MirAddr::Raw(raw)));
                    }
                    let stride: u64 = match elem_ty {
                        MirTy::Bool => 1,
                        MirTy::Int { bits, .. } => (*bits as u64).div_ceil(8),
                        MirTy::Ptr => program.ptr_width.bytes(),
                        MirTy::Slice => program.ptr_width.bytes() * 2,
                        _ => {
                            return Err(format!(
                                "MIR interpreter cannot offset raw integer pointer for elem_ty `{elem_ty:?}`"
                            ));
                        }
                    };
                    let delta = (idx as u64)
                        .checked_mul(stride)
                        .ok_or_else(|| "MIR interpreter raw pointer offset overflow".to_string())?;
                    Ok(MirValue::Ptr(MirAddr::Raw(raw.wrapping_add(delta))))
                }
                MirAddr::Stack {
                    frame,
                    local,
                    mut proj,
                } => {
                    if frame >= frames.len() {
                        return Err("MIR interpreter dangling stack pointer in IndexAddr".into());
                    }
                    let mut addr_ty = resolve_stack_ty(program, &frames[frame], local, &proj)?;
                    if addr_ty == *elem_ty {
                        // Element-pointer offset (e.g., indexing into a sub-slice whose base ptr already
                        // points to `arr[lo]`, or chained `ptr.add(i).add(j)`).
                        match proj.last_mut() {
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
                    } else {
                        // Descend nested arrays if needed (e.g. `[[u8; 4]; 2]` indexed as `*const u8`).
                        let mut matched = false;
                        while let MirTy::Array(ref inner, _) = addr_ty {
                            if inner.as_ref() == elem_ty {
                                proj.push(PlaceElem::Index(idx));
                                matched = true;
                                break;
                            }
                            proj.push(PlaceElem::Index(0));
                            addr_ty = inner.as_ref().clone();
                        }
                        if !matched {
                            return Err(format!(
                                "MIR interpreter IndexAddr type mismatch: addr points to `{addr_ty:?}`, elem_ty is `{elem_ty:?}`"
                            ));
                        }
                    }
                    Ok(MirValue::Ptr(MirAddr::Stack { frame, local, proj }))
                }
            }
        }
        Rvalue::FieldAddr { base, idx, .. } => match read_operand(base, &frames[frame_idx]) {
            MirValue::Ptr(MirAddr::Stack {
                frame,
                local,
                mut proj,
            }) => {
                proj.push(PlaceElem::Field(*idx as usize));
                Ok(MirValue::Ptr(MirAddr::Stack { frame, local, proj }))
            }
            MirValue::Ptr(other) => Err(format!(
                "FieldAddr not supported on non-stack pointer `{other:?}`"
            )),
            other => Err(format!("FieldAddr base is not a pointer: `{other:?}`")),
        },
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
