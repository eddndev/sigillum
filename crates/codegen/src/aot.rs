//! Clang AOT native compilation driver for emitted LLVM IR (`.ll`).

use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use mir::MirProgram;

use crate::llvm::emit_llvm_ir;

static LL_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Compile a [`MirProgram`] ahead-of-time into a standalone native executable via Clang.
///
/// Returns the emitted textual LLVM IR on success.
pub fn compile_aot(
    program: &MirProgram,
    output_bin: &Path,
    opt_level: u8,
) -> Result<String, String> {
    let ll_source = emit_llvm_ir(program);
    let tmp_dir = std::env::temp_dir();
    let seq = LL_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let ll_path = tmp_dir.join(format!("sigillum_aot_{pid}_{seq}.ll"));

    std::fs::write(&ll_path, &ll_source)
        .map_err(|e| format!("failed to write temporary LLVM IR file: {e}"))?;

    let opt_flag = format!("-O{}", opt_level.min(3));
    let output = Command::new("clang")
        .arg("-Wno-override-module")
        .arg(&opt_flag)
        .arg(&ll_path)
        .arg("-o")
        .arg(output_bin)
        .output();

    let _ = std::fs::remove_file(&ll_path);

    let output = output.map_err(|e| format!("failed to invoke `clang`: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "clang AOT compilation failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }

    Ok(ll_source)
}
