//! Bare-metal textual LLVM IR (opaque `ptr`) emitter for erased [`MirProgram`].
//!
//! Verified arithmetic emits `nuw`/`nsw` flags directly because VCGen proved
//! absence of overflow; explicit `wrapping_*` intrinsics omit those flags.
//!
//! Every emitted module carries explicit `target datalayout` and `target triple`
//! headers (probed once from the host `clang` driver with a deterministic fallback)
//! and explicit natural `, align N` annotations on `alloca`/`load`/`store` so
//! LLVM has exact ABI layout and alignment guarantees from the very first pass.
//!
//! Thin reference parameters carry LLVM aliasing metadata derived from Sigillum's
//! affine borrow checker (which has zero interior mutability / `UnsafeCell`):
//! - `&T` (non-slice/str)     -> `ptr noalias readonly nonnull [dereferenceable(N)]`
//! - `&mut T` (non-slice/str) -> `ptr noalias nonnull [dereferenceable(N)]`
//! - ZST references (`&()`, `&EmptyStruct`) omit `dereferenceable(0)` (invalid in LLVM IR).
//! - Raw pointers (`*const T`, `*mut T`), slices, and `extern "C"` declarations omit
//!   all reference aliasing attributes.
//!
//! ## Design Plan for Slice Parameter Decomposition (`&[T]` / `&mut [T]` / `&str`)
//!
//! Slice parameters currently remain `{ ptr, usize }` aggregates in LLVM IR because
//! LLVM parameter attributes (`noalias`, `readonly`, `nonnull`) apply only to `ptr`
//! parameters, not struct aggregates, and all Sigillum `@sig_*` functions currently
//! have external linkage without a `pub`/internal visibility split. To enable slice
//! aliasing attributes safely in a follow-up:
//! 1. Record function visibility (`is_pub: bool` / linkage) on [`MirFn`] so C-interop
//!    `pub` `@sig_*` entrypoints keep a stable ABI while module-private helpers use
//!    `internal` linkage.
//! 2. Add `MirParamAttr::SharedSlice` and `MirParamAttr::MutSlice` variants during
//!    MIR lowering (`Ty::Ref { is_mut, inner: Ty::Slice(_) | Ty::Str }`).
//! 3. Guarantee non-null dangling aligned pointers for empty slice construction
//!    (`Rvalue::MakeSlice` when `len == 0`, including empty byte literals).
//! 4. For `internal` functions only, split each slice parameter into two LLVM
//!    parameters `(ptr noalias [readonly] nonnull %arg_k_ptr, i{W} %arg_k_len)`,
//!    reassemble `{ ptr, i{W} }` in `bb0` into `%l{k}` (eliminated by `sroa`),
//!    and at non-extern `Rvalue::Call` sites targeting a decomposed internal callee,
//!    pass `extractvalue { ptr, i{W} } %s, 0` and `extractvalue { ptr, i{W} } %s, 1`.
//! 5. Never decompose `extern "C"` declarations or exported `pub` `@sig_*` functions.

use std::fmt::Write as _;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use mir::{
    LocalId, MirBinOp, MirFn, MirParamAttr, MirProgram, MirStmt, MirTy, MirUnaryOp, Operand,
    Rvalue, Terminator,
};

/// Target data layout and triple emitted at the top of an LLVM IR module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetSpec {
    pub datalayout: String,
    pub triple: String,
}

static HOST_TARGET: OnceLock<TargetSpec> = OnceLock::new();

/// Return the cached host [`TargetSpec`], probed once from `clang` with a
/// deterministic fallback if `clang` is unavailable.
pub fn host_target_spec() -> &'static TargetSpec {
    HOST_TARGET.get_or_init(detect_host_target_spec)
}

fn detect_host_target_spec() -> TargetSpec {
    if let Ok(output) = Command::new("clang")
        .args(["-x", "c", "-S", "-emit-llvm", "-o", "-", "-"])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .output()
        && output.status.success()
        && let Ok(ir) = std::str::from_utf8(&output.stdout)
        && let Some(spec) = parse_clang_target_header(ir)
    {
        return spec;
    }
    fallback_target_spec()
}

fn parse_clang_target_header(ir: &str) -> Option<TargetSpec> {
    let mut datalayout = None;
    let mut triple = None;
    for line in ir.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("target datalayout = \"")
            && let Some(val) = rest.strip_suffix('"')
        {
            datalayout = Some(val.to_string());
        } else if let Some(rest) = trimmed.strip_prefix("target triple = \"")
            && let Some(val) = rest.strip_suffix('"')
        {
            triple = Some(val.to_string());
        }
        if datalayout.is_some() && triple.is_some() {
            break;
        }
    }
    Some(TargetSpec {
        datalayout: datalayout?,
        triple: triple?,
    })
}

fn fallback_target_spec() -> TargetSpec {
    if cfg!(all(target_arch = "x86_64", target_os = "macos")) {
        TargetSpec {
            datalayout:
                "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
                    .into(),
            triple: "x86_64-apple-darwin".into(),
        }
    } else if cfg!(target_arch = "x86_64") {
        TargetSpec {
            datalayout:
                "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
                    .into(),
            triple: "x86_64-unknown-linux-gnu".into(),
        }
    } else if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
        TargetSpec {
            datalayout: "e-m:o-i64:64-i128:128-n32:64-S128-Fn32".into(),
            triple: "aarch64-apple-darwin".into(),
        }
    } else if cfg!(target_arch = "aarch64") {
        TargetSpec {
            datalayout: "e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32".into(),
            triple: "aarch64-unknown-linux-gnu".into(),
        }
    } else {
        TargetSpec {
            datalayout: "e-m:e-i64:64-n8:16:32:64-S128".into(),
            triple: format!("{}-unknown-linux-gnu", std::env::consts::ARCH),
        }
    }
}

/// Emit complete textual LLVM IR (`.ll`) for a [`MirProgram`] targeting the host machine.
pub fn emit_llvm_ir(program: &MirProgram) -> String {
    emit_llvm_ir_for_target(program, host_target_spec())
}

/// Emit complete textual LLVM IR (`.ll`) for a [`MirProgram`] using an explicit [`TargetSpec`].
pub fn emit_llvm_ir_for_target(program: &MirProgram, target: &TargetSpec) -> String {
    let mut out = String::from(
        "; ModuleID = 'sigillum'\n\
         ; Generated by Sigillum AOT compiler (bare-metal, zero GC, proofs erased)\n",
    );
    let _ = writeln!(out, "target datalayout = \"{}\"", target.datalayout);
    let _ = writeln!(out, "target triple = \"{}\"\n", target.triple);

    // Emit deterministic `repr(C)` aligned tagged-union enum type declarations.
    for e in &program.enums {
        if e.payload_size == 0 {
            let _ = writeln!(out, "%enum.{} = type {{ i32 }}", e.name);
        } else if e.align >= 8 {
            let k = e.payload_size.div_ceil(8);
            let _ = writeln!(out, "%enum.{} = type {{ i32, [{k} x i64] }}", e.name);
        } else {
            let k = e.payload_size.div_ceil(4);
            let _ = writeln!(out, "%enum.{} = type {{ i32, [{k} x i32] }}", e.name);
        }
    }
    if !program.enums.is_empty() {
        out.push('\n');
    }

    // Emit deterministic `repr(C)` struct type declarations at top of module.
    for s in &program.structs {
        if s.fields.is_empty() {
            let _ = writeln!(out, "%struct.{} = type {{}}", s.name);
        } else {
            let field_tys: Vec<String> = s
                .fields
                .iter()
                .map(|(_, ty)| llvm_ty(program, ty))
                .collect();
            let _ = writeln!(
                out,
                "%struct.{} = type {{ {} }}",
                s.name,
                field_tys.join(", ")
            );
        }
    }
    if !program.structs.is_empty() {
        out.push('\n');
    }

    // Emit immutable static byte-string literals (`@__sgl_bytes_N`).
    for (idx, bytes) in program.byte_literals.iter().enumerate() {
        let len = bytes.len();
        if len == 0 {
            let _ = writeln!(
                out,
                "@__sgl_bytes_{idx} = private unnamed_addr constant [0 x i8] zeroinitializer"
            );
        } else {
            let escaped = format_llvm_bytes(bytes);
            let _ = writeln!(
                out,
                "@__sgl_bytes_{idx} = private unnamed_addr constant [{len} x i8] c\"{escaped}\""
            );
        }
    }
    if !program.byte_literals.is_empty() {
        out.push('\n');
    }

    // Emit unprefixed `extern "C"` declarations (`declare {ret} @{name}({params})`).
    for ef in &program.extern_fns {
        let ret = llvm_ret_ty(program, &ef.ret_ty);
        let params: Vec<String> = ef
            .params
            .iter()
            .filter(|ty| **ty != MirTy::Void)
            .map(|ty| llvm_ty(program, ty))
            .collect();
        let _ = writeln!(out, "declare {ret} @{}({})", ef.name, params.join(", "));
    }
    if !program.extern_fns.is_empty() {
        out.push('\n');
    }

    let mut has_main: Option<MirTy> = None;

    for func in &program.functions {
        if func.name == "main" && func.params.iter().all(|(_, ty)| *ty == MirTy::Void) {
            has_main = Some(func.ret_ty.clone());
        }
        emit_fn(&mut out, program, func);
        out.push('\n');
    }

    // Emit C-ABI `main` shim calling `@sig_main` if the program defines `fn main`.
    if let Some(ret_ty) = has_main {
        out.push_str("define i32 @main() {\nentry:\n");
        match ret_ty {
            MirTy::Void => {
                out.push_str("  call void @sig_main()\n");
                out.push_str("  ret i32 0\n");
            }
            MirTy::Bool => {
                out.push_str("  %r = call i1 @sig_main()\n");
                out.push_str("  %code = zext i1 %r to i32\n");
                out.push_str("  ret i32 %code\n");
            }
            MirTy::Int { signed, bits } => {
                let llvm_t = llvm_ty(program, &ret_ty);
                let _ = writeln!(out, "  %r = call {llvm_t} @sig_main()");
                if bits == 32 {
                    out.push_str("  ret i32 %r\n");
                } else if bits < 32 {
                    let ext = if signed { "sext" } else { "zext" };
                    let _ = writeln!(out, "  %code = {ext} {llvm_t} %r to i32");
                    out.push_str("  ret i32 %code\n");
                } else {
                    let _ = writeln!(out, "  %code = trunc {llvm_t} %r to i32");
                    out.push_str("  ret i32 %code\n");
                }
            }
            MirTy::Ptr
            | MirTy::Slice
            | MirTy::Array(_, _)
            | MirTy::Tuple(_)
            | MirTy::Struct(_)
            | MirTy::Enum(_) => {
                let llvm_t = llvm_ty(program, &ret_ty);
                let _ = writeln!(out, "  %r = call {llvm_t} @sig_main()");
                out.push_str("  ret i32 0\n");
            }
        }
        out.push_str("}\n");
    }

    out
}

fn emit_fn(out: &mut String, program: &MirProgram, func: &MirFn) {
    let ret = llvm_ret_ty(program, &func.ret_ty);
    let _ = write!(out, "define {ret} @sig_{}(", func.name);
    let mut emitted_param = false;
    for (idx, (id, ty)) in func.params.iter().enumerate() {
        if *ty == MirTy::Void {
            continue;
        }
        if emitted_param {
            out.push_str(", ");
        }
        let attr = func
            .param_attrs
            .get(idx)
            .copied()
            .unwrap_or(MirParamAttr::None);
        let _ = write!(
            out,
            "{} %arg_{}",
            llvm_param_ty_with_attrs(program, ty, attr),
            id.0
        );
        emitted_param = true;
    }
    out.push_str(") {\n");

    let mut ssa = 0usize;
    let mut entry_allocas = String::new();
    let mut blocks_body = String::new();

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        if bb_idx > 0 {
            let _ = writeln!(blocks_body, "bb{bb_idx}:");
        }

        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign(dst, rval) => {
                    let dst_ty = &func.locals[dst.0 as usize].ty;
                    let val = emit_rvalue(
                        &mut blocks_body,
                        &mut entry_allocas,
                        program,
                        func,
                        rval,
                        &mut ssa,
                    );
                    if *dst_ty != MirTy::Void
                        && let Some(v) = val
                    {
                        let lt = llvm_ty(program, dst_ty);
                        let align = mir_ty_align(program, dst_ty);
                        let _ = writeln!(
                            blocks_body,
                            "  store {lt} {v}, ptr %l{}, align {align}",
                            dst.0
                        );
                    }
                }
                MirStmt::StorePtr { ptr, val, ty } => {
                    if *ty != MirTy::Void {
                        let p = emit_operand(&mut blocks_body, program, func, ptr, &mut ssa);
                        let v = emit_operand(&mut blocks_body, program, func, val, &mut ssa);
                        let lt = llvm_ty(program, ty);
                        let align = mir_ty_align(program, ty);
                        let _ = writeln!(blocks_body, "  store {lt} {v}, ptr {p}, align {align}");
                    }
                }
            }
        }

        match &bb.term {
            Terminator::Goto(target) => {
                let _ = writeln!(blocks_body, "  br label %bb{}", target.0);
            }
            Terminator::Branch {
                cond,
                then_bb,
                else_bb,
            } => {
                let c = emit_operand(&mut blocks_body, program, func, cond, &mut ssa);
                let _ = writeln!(
                    blocks_body,
                    "  br i1 {c}, label %bb{}, label %bb{}",
                    then_bb.0, else_bb.0
                );
            }
            Terminator::Return(op) => match (&func.ret_ty, op) {
                (MirTy::Void, _) => {
                    blocks_body.push_str("  ret void\n");
                }
                (_, None) => {
                    blocks_body.push_str("  unreachable\n");
                }
                (rty, Some(o)) => {
                    let v = emit_operand(&mut blocks_body, program, func, o, &mut ssa);
                    let _ = writeln!(blocks_body, "  ret {} {v}", llvm_ty(program, rty));
                }
            },
            Terminator::Unreachable => {
                blocks_body.push_str("  unreachable\n");
            }
        }
    }

    if !func.blocks.is_empty() {
        out.push_str("bb0:\n");
        for local in &func.locals {
            if local.ty != MirTy::Void {
                let align = mir_ty_align(program, &local.ty);
                let _ = writeln!(
                    out,
                    "  %l{} = alloca {}, align {align}",
                    local.id.0,
                    llvm_ty(program, &local.ty)
                );
            }
        }
        out.push_str(&entry_allocas);
        for (id, ty) in &func.params {
            if *ty != MirTy::Void {
                let lt = llvm_ty(program, ty);
                let align = mir_ty_align(program, ty);
                let _ = writeln!(out, "  store {lt} %arg_{0}, ptr %l{0}, align {align}", id.0);
            }
        }
        out.push_str(&blocks_body);
    }

    out.push_str("}\n");
}

fn fresh(ssa: &mut usize) -> String {
    let n = *ssa;
    *ssa += 1;
    format!("%t{n}")
}

fn emit_operand(
    out: &mut String,
    program: &MirProgram,
    func: &MirFn,
    op: &Operand,
    ssa: &mut usize,
) -> String {
    match op {
        Operand::Local(id) => {
            let ty = &func.locals[id.0 as usize].ty;
            if *ty == MirTy::Void {
                return "zeroinitializer".into();
            }
            let tmp = fresh(ssa);
            let align = mir_ty_align(program, ty);
            let _ = writeln!(
                out,
                "  {tmp} = load {}, ptr %l{}, align {align}",
                llvm_ty(program, ty),
                id.0
            );
            tmp
        }
        Operand::ConstInt { value, ty } => format_const_int(*value, ty),
        Operand::ConstBool(b) => if *b { "true" } else { "false" }.into(),
        Operand::GlobalBytes(id) => format!("@__sgl_bytes_{id}"),
        Operand::Unit => "zeroinitializer".into(),
    }
}

fn is_zero_operand(op: &Operand) -> bool {
    matches!(
        op,
        Operand::ConstInt { value: 0, .. } | Operand::ConstBool(false) | Operand::Unit
    )
}

fn format_const_int(val: i128, ty: &MirTy) -> String {
    let MirTy::Int { signed, bits } = ty else {
        return val.to_string();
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
            ((raw | !mask) as i128).to_string()
        } else {
            (raw as i128).to_string()
        }
    } else {
        raw.to_string()
    }
}

fn emit_rvalue(
    out: &mut String,
    entry_allocas: &mut String,
    program: &MirProgram,
    func: &MirFn,
    rval: &Rvalue,
    ssa: &mut usize,
) -> Option<String> {
    match rval {
        Rvalue::Use(Operand::Unit) => None,
        Rvalue::Use(op) => Some(emit_operand(out, program, func, op, ssa)),

        Rvalue::Unary { op, operand, ty } => {
            let v = emit_operand(out, program, func, operand, ssa);
            let tmp = fresh(ssa);
            let lt = llvm_ty(program, ty);
            match op {
                MirUnaryOp::Neg => {
                    let _ = writeln!(out, "  {tmp} = sub nsw {lt} 0, {v}");
                }
                MirUnaryOp::Not => {
                    let mask = if *ty == MirTy::Bool { "true" } else { "-1" };
                    let _ = writeln!(out, "  {tmp} = xor {lt} {v}, {mask}");
                }
            }
            Some(tmp)
        }

        Rvalue::Binary {
            op,
            lhs,
            rhs,
            ty,
            no_wrap,
        } => {
            let l = emit_operand(out, program, func, lhs, ssa);
            let r = emit_operand(out, program, func, rhs, ssa);
            let tmp = fresh(ssa);
            let lt = llvm_ty(program, ty);
            let signed = matches!(ty, MirTy::Int { signed: true, .. });
            let wrap_flag = if *no_wrap {
                if signed { " nsw" } else { " nuw" }
            } else {
                ""
            };

            match op {
                MirBinOp::Add => {
                    let _ = writeln!(out, "  {tmp} = add{wrap_flag} {lt} {l}, {r}");
                }
                MirBinOp::Sub => {
                    let _ = writeln!(out, "  {tmp} = sub{wrap_flag} {lt} {l}, {r}");
                }
                MirBinOp::Mul => {
                    let _ = writeln!(out, "  {tmp} = mul{wrap_flag} {lt} {l}, {r}");
                }
                MirBinOp::Div => {
                    let ins = if signed { "sdiv" } else { "udiv" };
                    let _ = writeln!(out, "  {tmp} = {ins} {lt} {l}, {r}");
                }
                MirBinOp::Rem => {
                    let ins = if signed { "srem" } else { "urem" };
                    let _ = writeln!(out, "  {tmp} = {ins} {lt} {l}, {r}");
                }
                MirBinOp::BitAnd => {
                    let _ = writeln!(out, "  {tmp} = and {lt} {l}, {r}");
                }
                MirBinOp::BitOr => {
                    let _ = writeln!(out, "  {tmp} = or {lt} {l}, {r}");
                }
                MirBinOp::BitXor => {
                    let _ = writeln!(out, "  {tmp} = xor {lt} {l}, {r}");
                }
                MirBinOp::Shl => {
                    let _ = writeln!(out, "  {tmp} = shl {lt} {l}, {r}");
                }
                MirBinOp::Shr => {
                    let ins = if signed { "ashr" } else { "lshr" };
                    let _ = writeln!(out, "  {tmp} = {ins} {lt} {l}, {r}");
                }
                MirBinOp::Eq => {
                    let _ = writeln!(out, "  {tmp} = icmp eq {lt} {l}, {r}");
                }
                MirBinOp::Ne => {
                    let _ = writeln!(out, "  {tmp} = icmp ne {lt} {l}, {r}");
                }
                MirBinOp::Lt => {
                    let pred = if signed { "slt" } else { "ult" };
                    let _ = writeln!(out, "  {tmp} = icmp {pred} {lt} {l}, {r}");
                }
                MirBinOp::Le => {
                    let pred = if signed { "sle" } else { "ule" };
                    let _ = writeln!(out, "  {tmp} = icmp {pred} {lt} {l}, {r}");
                }
                MirBinOp::Gt => {
                    let pred = if signed { "sgt" } else { "ugt" };
                    let _ = writeln!(out, "  {tmp} = icmp {pred} {lt} {l}, {r}");
                }
                MirBinOp::Ge => {
                    let pred = if signed { "sge" } else { "uge" };
                    let _ = writeln!(out, "  {tmp} = icmp {pred} {lt} {l}, {r}");
                }
            }
            Some(tmp)
        }

        Rvalue::Cast { operand, from, to } => {
            let v = emit_operand(out, program, func, operand, ssa);
            if from == to {
                return Some(v);
            }
            let fl = llvm_ty(program, from);
            let tl = llvm_ty(program, to);
            match (from, to) {
                (MirTy::Bool, MirTy::Int { .. }) => {
                    let tmp = fresh(ssa);
                    let _ = writeln!(out, "  {tmp} = zext i1 {v} to {tl}");
                    Some(tmp)
                }
                (
                    MirTy::Int {
                        signed: f_signed,
                        bits: fb,
                    },
                    MirTy::Int { bits: tb, .. },
                ) => {
                    if fb == tb {
                        Some(v)
                    } else if fb < tb {
                        let tmp = fresh(ssa);
                        let ins = if *f_signed { "sext" } else { "zext" };
                        let _ = writeln!(out, "  {tmp} = {ins} {fl} {v} to {tl}");
                        Some(tmp)
                    } else {
                        let tmp = fresh(ssa);
                        let _ = writeln!(out, "  {tmp} = trunc {fl} {v} to {tl}");
                        Some(tmp)
                    }
                }
                (MirTy::Int { .. }, MirTy::Ptr) => {
                    let tmp = fresh(ssa);
                    let _ = writeln!(out, "  {tmp} = inttoptr {fl} {v} to ptr");
                    Some(tmp)
                }
                (MirTy::Ptr, MirTy::Int { .. }) => {
                    let tmp = fresh(ssa);
                    let _ = writeln!(out, "  {tmp} = ptrtoint ptr {v} to {tl}");
                    Some(tmp)
                }
                _ => Some(v),
            }
        }

        Rvalue::AddrOf(LocalId(id)) => {
            if func.locals[*id as usize].ty == MirTy::Void {
                let tmp = fresh(ssa);
                let _ = writeln!(entry_allocas, "  {tmp} = alloca i8, align 1");
                Some(tmp)
            } else {
                Some(format!("%l{id}"))
            }
        }

        Rvalue::LoadPtr { ptr, ty } => {
            if *ty == MirTy::Void {
                return None;
            }
            let p = emit_operand(out, program, func, ptr, ssa);
            let tmp = fresh(ssa);
            let align = mir_ty_align(program, ty);
            let _ = writeln!(
                out,
                "  {tmp} = load {}, ptr {p}, align {align}",
                llvm_ty(program, ty)
            );
            Some(tmp)
        }

        Rvalue::Call {
            callee,
            args,
            ret_ty,
            is_extern,
        } => {
            let mut rendered_args = Vec::with_capacity(args.len());
            for a in args {
                let ty = operand_ty(func, a);
                if ty == MirTy::Void {
                    continue;
                }
                let val = emit_operand(out, program, func, a, ssa);
                rendered_args.push(format!("{} {val}", llvm_ty(program, &ty)));
            }
            let rt = llvm_ret_ty(program, ret_ty);
            let sym = if *is_extern {
                format!("@{callee}")
            } else {
                format!("@sig_{callee}")
            };
            if *ret_ty == MirTy::Void {
                let _ = writeln!(out, "  call void {sym}({})", rendered_args.join(", "));
                None
            } else {
                let tmp = fresh(ssa);
                let _ = writeln!(
                    out,
                    "  {tmp} = call {rt} {sym}({})",
                    rendered_args.join(", ")
                );
                Some(tmp)
            }
        }

        Rvalue::AggregateTuple { elems, ty } => {
            let agg_ty = llvm_ty(program, ty);
            let MirTy::Tuple(elem_tys) = ty else {
                return Some("zeroinitializer".into());
            };
            if elems.is_empty() {
                return Some("zeroinitializer".into());
            }
            let mut acc = "poison".to_string();
            for (i, (elem, ety)) in elems.iter().zip(elem_tys.iter()).enumerate() {
                let v = emit_operand(out, program, func, elem, ssa);
                let elt = llvm_ty(program, ety);
                let next = fresh(ssa);
                let _ = writeln!(out, "  {next} = insertvalue {agg_ty} {acc}, {elt} {v}, {i}");
                acc = next;
            }
            Some(acc)
        }

        Rvalue::AggregateArray { elems, ty } => {
            let agg_ty = llvm_ty(program, ty);
            let MirTy::Array(elem_ty, _) = ty else {
                return Some("zeroinitializer".into());
            };
            if elems.is_empty() {
                return Some("zeroinitializer".into());
            }
            let elt = llvm_ty(program, elem_ty);
            let mut acc = "poison".to_string();
            for (i, elem) in elems.iter().enumerate() {
                let v = emit_operand(out, program, func, elem, ssa);
                let next = fresh(ssa);
                let _ = writeln!(out, "  {next} = insertvalue {agg_ty} {acc}, {elt} {v}, {i}");
                acc = next;
            }
            Some(acc)
        }

        Rvalue::ArrayRepeat { val, len, ty } => {
            if *len == 0 || is_zero_operand(val) {
                return Some("zeroinitializer".into());
            }
            let agg_ty = llvm_ty(program, ty);
            let MirTy::Array(elem_ty, _) = ty else {
                return Some("zeroinitializer".into());
            };
            let elt = llvm_ty(program, elem_ty);
            let v = emit_operand(out, program, func, val, ssa);
            if *len <= 64 {
                let mut acc = "poison".to_string();
                for i in 0..*len {
                    let next = fresh(ssa);
                    let _ = writeln!(out, "  {next} = insertvalue {agg_ty} {acc}, {elt} {v}, {i}");
                    acc = next;
                }
                Some(acc)
            } else {
                let usize_ty = format!("i{}", program.ptr_width.bits());
                let ptr_align = program.ptr_width.bytes();
                let elem_align = mir_ty_align(program, elem_ty);
                let arr_slot = fresh(ssa);
                let idx_slot = fresh(ssa);
                let lbl_id = *ssa;
                *ssa += 1;
                let hdr = format!("rep_hdr_{lbl_id}");
                let body = format!("rep_body_{lbl_id}");
                let exit = format!("rep_exit_{lbl_id}");

                let _ = writeln!(
                    entry_allocas,
                    "  {arr_slot} = alloca {agg_ty}, align {elem_align}"
                );
                let _ = writeln!(
                    entry_allocas,
                    "  {idx_slot} = alloca {usize_ty}, align {ptr_align}"
                );
                let _ = writeln!(
                    out,
                    "  store {usize_ty} 0, ptr {idx_slot}, align {ptr_align}"
                );
                let _ = writeln!(out, "  br label %{hdr}");
                let _ = writeln!(out, "{hdr}:");
                let cur = fresh(ssa);
                let cmp = fresh(ssa);
                let _ = writeln!(
                    out,
                    "  {cur} = load {usize_ty}, ptr {idx_slot}, align {ptr_align}"
                );
                let _ = writeln!(out, "  {cmp} = icmp ult {usize_ty} {cur}, {len}");
                let _ = writeln!(out, "  br i1 {cmp}, label %{body}, label %{exit}");
                let _ = writeln!(out, "{body}:");
                let gep = fresh(ssa);
                let next_i = fresh(ssa);
                let _ = writeln!(
                    out,
                    "  {gep} = getelementptr inbounds {elt}, ptr {arr_slot}, {usize_ty} {cur}"
                );
                let _ = writeln!(out, "  store {elt} {v}, ptr {gep}, align {elem_align}");
                let _ = writeln!(out, "  {next_i} = add nuw {usize_ty} {cur}, 1");
                let _ = writeln!(
                    out,
                    "  store {usize_ty} {next_i}, ptr {idx_slot}, align {ptr_align}"
                );
                let _ = writeln!(out, "  br label %{hdr}");
                let _ = writeln!(out, "{exit}:");
                let loaded = fresh(ssa);
                let _ = writeln!(
                    out,
                    "  {loaded} = load {agg_ty}, ptr {arr_slot}, align {elem_align}"
                );
                Some(loaded)
            }
        }

        Rvalue::AggregateStruct { struct_id, fields } => {
            let sdef = &program.structs[struct_id.0 as usize];
            let agg_ty = format!("%struct.{}", sdef.name);
            if fields.is_empty() {
                return Some("zeroinitializer".into());
            }
            let mut acc = "poison".to_string();
            for (i, (field_op, (_, fty))) in fields.iter().zip(sdef.fields.iter()).enumerate() {
                let v = emit_operand(out, program, func, field_op, ssa);
                let flt = llvm_ty(program, fty);
                let next = fresh(ssa);
                let _ = writeln!(out, "  {next} = insertvalue {agg_ty} {acc}, {flt} {v}, {i}");
                acc = next;
            }
            Some(acc)
        }

        Rvalue::AggregateEnum {
            enum_id,
            variant_idx,
            fields,
        } => {
            let edef = &program.enums[enum_id.0 as usize];
            let vdef = &edef.variants[*variant_idx as usize];
            let enum_llvm = format!("%enum.{}", edef.name);

            // Evaluate all payload field operands first.
            let mut field_vals: Vec<Option<String>> = Vec::with_capacity(fields.len());
            for (fop, fty) in fields.iter().zip(vdef.fields.iter()) {
                if *fty == MirTy::Void {
                    field_vals.push(None);
                } else {
                    field_vals.push(Some(emit_operand(out, program, func, fop, ssa)));
                }
            }

            let enum_align = edef.align.max(1);
            let slot = fresh(ssa);
            let _ = writeln!(
                entry_allocas,
                "  {slot} = alloca {enum_llvm}, align {enum_align}"
            );
            // Scrub padding bytes with zeroinitializer before writing tag & payload.
            let _ = writeln!(
                out,
                "  store {enum_llvm} zeroinitializer, ptr {slot}, align {enum_align}"
            );

            let tag_ptr = fresh(ssa);
            let _ = writeln!(
                out,
                "  {tag_ptr} = getelementptr inbounds {enum_llvm}, ptr {slot}, i32 0, i32 0"
            );
            let _ = writeln!(out, "  store i32 {variant_idx}, ptr {tag_ptr}, align 4");

            if edef.payload_size > 0 && !vdef.fields.is_empty() {
                let payload_ptr = fresh(ssa);
                let _ = writeln!(
                    out,
                    "  {payload_ptr} = getelementptr inbounds {enum_llvm}, ptr {slot}, i32 0, i32 1"
                );
                let payload_ty = variant_payload_llvm_ty(program, &vdef.fields);
                for (i, (val_opt, fty)) in field_vals.iter().zip(vdef.fields.iter()).enumerate() {
                    if let Some(val) = val_opt {
                        let f_ptr = fresh(ssa);
                        let _ = writeln!(
                            out,
                            "  {f_ptr} = getelementptr inbounds {payload_ty}, ptr {payload_ptr}, i32 0, i32 {i}"
                        );
                        let flt = llvm_ty(program, fty);
                        let f_align = mir_ty_align(program, fty);
                        let _ = writeln!(out, "  store {flt} {val}, ptr {f_ptr}, align {f_align}");
                    }
                }
            }

            let loaded = fresh(ssa);
            let _ = writeln!(
                out,
                "  {loaded} = load {enum_llvm}, ptr {slot}, align {enum_align}"
            );
            Some(loaded)
        }

        Rvalue::EnumTag { base, enum_id } => {
            let edef = &program.enums[enum_id.0 as usize];
            let enum_llvm = format!("%enum.{}", edef.name);
            let b = emit_operand(out, program, func, base, ssa);
            let tmp = fresh(ssa);
            let _ = writeln!(out, "  {tmp} = extractvalue {enum_llvm} {b}, 0");
            Some(tmp)
        }

        Rvalue::EnumField {
            base,
            enum_id,
            variant_idx,
            field_idx,
        } => {
            let edef = &program.enums[enum_id.0 as usize];
            let vdef = &edef.variants[*variant_idx as usize];
            let fty = &vdef.fields[*field_idx as usize];
            if *fty == MirTy::Void {
                return None;
            }
            if edef.payload_size == 0 {
                return Some("zeroinitializer".into());
            }
            let enum_llvm = format!("%enum.{}", edef.name);
            let enum_align = edef.align.max(1);
            let b = emit_operand(out, program, func, base, ssa);
            let slot = fresh(ssa);
            let _ = writeln!(
                entry_allocas,
                "  {slot} = alloca {enum_llvm}, align {enum_align}"
            );
            let _ = writeln!(
                out,
                "  store {enum_llvm} {b}, ptr {slot}, align {enum_align}"
            );

            let payload_ptr = fresh(ssa);
            let _ = writeln!(
                out,
                "  {payload_ptr} = getelementptr inbounds {enum_llvm}, ptr {slot}, i32 0, i32 1"
            );
            let payload_ty = variant_payload_llvm_ty(program, &vdef.fields);
            let f_ptr = fresh(ssa);
            let _ = writeln!(
                out,
                "  {f_ptr} = getelementptr inbounds {payload_ty}, ptr {payload_ptr}, i32 0, i32 {field_idx}"
            );
            let flt = llvm_ty(program, fty);
            let f_align = mir_ty_align(program, fty);
            let loaded = fresh(ssa);
            let _ = writeln!(out, "  {loaded} = load {flt}, ptr {f_ptr}, align {f_align}");
            Some(loaded)
        }

        Rvalue::MakeSlice { data_ptr, len } => {
            let slice_ty = llvm_ty(program, &MirTy::Slice);
            let usize_ty = format!("i{}", program.ptr_width.bits());
            let p = emit_operand(out, program, func, data_ptr, ssa);
            let n = emit_operand(out, program, func, len, ssa);
            let t0 = fresh(ssa);
            let t1 = fresh(ssa);
            let _ = writeln!(out, "  {t0} = insertvalue {slice_ty} poison, ptr {p}, 0");
            let _ = writeln!(
                out,
                "  {t1} = insertvalue {slice_ty} {t0}, {usize_ty} {n}, 1"
            );
            Some(t1)
        }

        Rvalue::SlicePtr(op) => {
            let slice_ty = llvm_ty(program, &MirTy::Slice);
            let s = emit_operand(out, program, func, op, ssa);
            let tmp = fresh(ssa);
            let _ = writeln!(out, "  {tmp} = extractvalue {slice_ty} {s}, 0");
            Some(tmp)
        }

        Rvalue::SliceLen(op) => {
            let slice_ty = llvm_ty(program, &MirTy::Slice);
            let s = emit_operand(out, program, func, op, ssa);
            let tmp = fresh(ssa);
            let _ = writeln!(out, "  {tmp} = extractvalue {slice_ty} {s}, 1");
            Some(tmp)
        }

        Rvalue::Field { base, idx } => {
            let base_ty = operand_ty(func, base);
            let agg_ty = llvm_ty(program, &base_ty);
            let b = emit_operand(out, program, func, base, ssa);
            let tmp = fresh(ssa);
            let _ = writeln!(out, "  {tmp} = extractvalue {agg_ty} {b}, {idx}");
            Some(tmp)
        }

        Rvalue::IndexAddr {
            base,
            index,
            elem_ty,
        } => {
            let p = emit_operand(out, program, func, base, ssa);
            let i = emit_operand(out, program, func, index, ssa);
            let idx_ty = llvm_ty(program, &operand_ty(func, index));
            let elt = llvm_ty(program, elem_ty);
            let tmp = fresh(ssa);
            // Zero runtime bounds checks: safety is discharged statically by VCGen/Lean 4.
            let _ = writeln!(
                out,
                "  {tmp} = getelementptr inbounds {elt}, ptr {p}, {idx_ty} {i}"
            );
            Some(tmp)
        }

        Rvalue::FieldAddr {
            base,
            container_ty,
            idx,
        } => {
            let p = emit_operand(out, program, func, base, ssa);
            let cont = llvm_ty(program, container_ty);
            let tmp = fresh(ssa);
            let _ = writeln!(
                out,
                "  {tmp} = getelementptr inbounds {cont}, ptr {p}, i32 0, i32 {idx}"
            );
            Some(tmp)
        }
    }
}

fn operand_ty(func: &MirFn, op: &Operand) -> MirTy {
    match op {
        Operand::Local(id) => func.locals[id.0 as usize].ty.clone(),
        Operand::ConstInt { ty, .. } => ty.clone(),
        Operand::ConstBool(_) => MirTy::Bool,
        Operand::GlobalBytes(_) => MirTy::Ptr,
        Operand::Unit => MirTy::Void,
    }
}

fn format_llvm_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        if (0x20..=0x7E).contains(&b) && b != b'\\' && b != b'"' {
            out.push(b as char);
        } else {
            let _ = write!(out, "\\{b:02X}");
        }
    }
    out
}

fn llvm_ret_ty(program: &MirProgram, ty: &MirTy) -> String {
    match ty {
        MirTy::Void => "void".into(),
        other => llvm_ty(program, other),
    }
}

fn llvm_ty(program: &MirProgram, ty: &MirTy) -> String {
    match ty {
        MirTy::Void => "{}".into(),
        MirTy::Bool => "i1".into(),
        MirTy::Int { bits, .. } => format!("i{bits}"),
        MirTy::Ptr => "ptr".into(),
        MirTy::Slice => format!("{{ ptr, i{} }}", program.ptr_width.bits()),
        MirTy::Array(elem, len) => format!("[{len} x {}]", llvm_ty(program, elem)),
        MirTy::Tuple(elems) => {
            if elems.is_empty() {
                "{}".into()
            } else {
                let parts: Vec<String> = elems.iter().map(|e| llvm_ty(program, e)).collect();
                format!("{{ {} }}", parts.join(", "))
            }
        }
        MirTy::Struct(id) => format!("%struct.{}", program.structs[id.0 as usize].name),
        MirTy::Enum(id) => format!("%enum.{}", program.enums[id.0 as usize].name),
    }
}

fn llvm_param_ty_with_attrs(program: &MirProgram, ty: &MirTy, attr: MirParamAttr) -> String {
    let base = llvm_ty(program, ty);
    if *ty != MirTy::Ptr {
        return base;
    }
    match attr {
        MirParamAttr::None => base,
        MirParamAttr::SharedRef { deref_bytes } => {
            if deref_bytes > 0 {
                format!("ptr noalias readonly nonnull dereferenceable({deref_bytes})")
            } else {
                "ptr noalias readonly nonnull".into()
            }
        }
        MirParamAttr::MutRef { deref_bytes } => {
            if deref_bytes > 0 {
                format!("ptr noalias nonnull dereferenceable({deref_bytes})")
            } else {
                "ptr noalias nonnull".into()
            }
        }
    }
}

fn mir_ty_align(program: &MirProgram, ty: &MirTy) -> u64 {
    match ty {
        MirTy::Void | MirTy::Bool => 1,
        MirTy::Int { bits, .. } => u64::from(*bits).div_ceil(8).max(1).next_power_of_two(),
        MirTy::Ptr | MirTy::Slice => program.ptr_width.bytes(),
        MirTy::Array(elem, _) => mir_ty_align(program, elem),
        MirTy::Tuple(elems) => elems
            .iter()
            .map(|e| mir_ty_align(program, e))
            .max()
            .unwrap_or(1),
        MirTy::Struct(id) => program.structs[id.0 as usize]
            .fields
            .iter()
            .map(|(_, fty)| mir_ty_align(program, fty))
            .max()
            .unwrap_or(1),
        MirTy::Enum(id) => program.enums[id.0 as usize].align.max(1),
    }
}

fn variant_payload_llvm_ty(program: &MirProgram, fields: &[MirTy]) -> String {
    if fields.is_empty() {
        "{}".into()
    } else {
        let parts: Vec<String> = fields.iter().map(|f| llvm_ty(program, f)).collect();
        format!("{{ {} }}", parts.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use mir::{BasicBlock, BlockId, MirExternFn, MirLocalDecl, MirStructDef, MirStructId};
    use sema::PtrWidth;

    use super::*;

    fn minimal_program(functions: Vec<MirFn>, extern_fns: Vec<MirExternFn>) -> MirProgram {
        MirProgram {
            ptr_width: PtrWidth::W64,
            structs: vec![MirStructDef {
                id: MirStructId(0),
                name: "Pair".into(),
                fields: vec![
                    (
                        "a".into(),
                        MirTy::Int {
                            signed: false,
                            bits: 64,
                        },
                    ),
                    (
                        "b".into(),
                        MirTy::Int {
                            signed: false,
                            bits: 32,
                        },
                    ),
                ],
            }],
            enums: Vec::new(),
            extern_fns,
            byte_literals: Vec::new(),
            functions,
        }
    }

    #[test]
    fn parse_clang_target_header_extracts_datalayout_and_triple() {
        let sample = "\
; ModuleID = '-'
source_filename = \"-\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-redhat-linux-gnu\"
";
        let spec = parse_clang_target_header(sample).expect("expected parsed TargetSpec");
        assert_eq!(
            spec.datalayout,
            "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
        );
        assert_eq!(spec.triple, "x86_64-redhat-linux-gnu");
    }

    #[test]
    fn emit_llvm_ir_for_target_emits_explicit_header_and_natural_alignment() {
        let u64_ty = MirTy::Int {
            signed: false,
            bits: 64,
        };
        let func = MirFn {
            name: "read_and_write".into(),
            params: vec![
                (LocalId(0), MirTy::Ptr),
                (LocalId(1), MirTy::Ptr),
                (LocalId(2), MirTy::Ptr),
                (LocalId(3), MirTy::Ptr),
            ],
            param_attrs: vec![
                MirParamAttr::SharedRef { deref_bytes: 8 },
                MirParamAttr::MutRef { deref_bytes: 8 },
                MirParamAttr::SharedRef { deref_bytes: 0 },
                MirParamAttr::None,
            ],
            ret_ty: u64_ty.clone(),
            locals: vec![
                MirLocalDecl {
                    id: LocalId(0),
                    name: "r".into(),
                    ty: MirTy::Ptr,
                },
                MirLocalDecl {
                    id: LocalId(1),
                    name: "m".into(),
                    ty: MirTy::Ptr,
                },
                MirLocalDecl {
                    id: LocalId(2),
                    name: "z".into(),
                    ty: MirTy::Ptr,
                },
                MirLocalDecl {
                    id: LocalId(3),
                    name: "raw".into(),
                    ty: MirTy::Ptr,
                },
                MirLocalDecl {
                    id: LocalId(4),
                    name: "val".into(),
                    ty: u64_ty.clone(),
                },
            ],
            blocks: vec![BasicBlock {
                id: BlockId(0),
                stmts: vec![
                    MirStmt::Assign(
                        LocalId(4),
                        Rvalue::LoadPtr {
                            ptr: Operand::Local(LocalId(0)),
                            ty: u64_ty.clone(),
                        },
                    ),
                    MirStmt::StorePtr {
                        ptr: Operand::Local(LocalId(1)),
                        val: Operand::Local(LocalId(4)),
                        ty: u64_ty.clone(),
                    },
                ],
                term: Terminator::Return(Some(Operand::Local(LocalId(4)))),
            }],
        };

        let ext = MirExternFn {
            name: "c_probe".into(),
            abi: "C".into(),
            params: vec![MirTy::Ptr],
            ret_ty: MirTy::Void,
        };

        let prog = minimal_program(vec![func], vec![ext]);
        let custom_target = TargetSpec {
            datalayout: "e-m:e-i64:64-n8:16:32:64-S128".into(),
            triple: "x86_64-unknown-linux-gnu".into(),
        };
        let ll = emit_llvm_ir_for_target(&prog, &custom_target);

        assert!(ll.contains("target datalayout = \"e-m:e-i64:64-n8:16:32:64-S128\""));
        assert!(ll.contains("target triple = \"x86_64-unknown-linux-gnu\""));
        assert!(
            ll.contains(
                "define i64 @sig_read_and_write(\
                 ptr noalias readonly nonnull dereferenceable(8) %arg_0, \
                 ptr noalias nonnull dereferenceable(8) %arg_1, \
                 ptr noalias readonly nonnull %arg_2, \
                 ptr %arg_3)"
            ),
            "unexpected parameter attributes in emitted IR:\n{ll}"
        );
        assert!(
            !ll.contains("dereferenceable(0)"),
            "ZST reference must never emit dereferenceable(0):\n{ll}"
        );
        assert!(
            ll.contains("declare void @c_probe(ptr)"),
            "extern C declaration must not have reference aliasing attributes:\n{ll}"
        );
        assert!(
            ll.contains("%l0 = alloca ptr, align 8"),
            "pointer alloca must carry align 8:\n{ll}"
        );
        assert!(
            ll.contains("%l4 = alloca i64, align 8"),
            "i64 alloca must carry align 8:\n{ll}"
        );
        assert!(
            ll.contains("load i64, ptr %t0, align 8"),
            "i64 load must carry align 8:\n{ll}"
        );
        assert!(
            ll.contains("store i64 %t3, ptr %t2, align 8"),
            "i64 store must carry align 8:\n{ll}"
        );
    }

    #[test]
    fn host_target_spec_is_non_empty_and_emitted_by_default() {
        let spec = host_target_spec();
        assert!(!spec.datalayout.is_empty());
        assert!(!spec.triple.is_empty());

        let prog = minimal_program(Vec::new(), Vec::new());
        let ll = emit_llvm_ir(&prog);
        assert!(ll.contains(&format!("target datalayout = \"{}\"", spec.datalayout)));
        assert!(ll.contains(&format!("target triple = \"{}\"", spec.triple)));
    }
}
