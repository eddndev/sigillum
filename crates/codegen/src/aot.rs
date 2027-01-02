//! Clang AOT native compilation driver for emitted LLVM IR (`.ll`).

use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use mir::MirProgram;

use crate::llvm::emit_llvm_ir;

static LL_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Configuration options for Clang AOT compilation and linking.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AotOptions {
    pub opt_level: u8,
    pub emit_obj: bool,
    pub link_args: Vec<String>,
}

fn push_link_arg(cmd: &mut Command, arg: &str) {
    if arg.starts_with('-')
        || arg.contains('/')
        || arg.contains('\\')
        || arg.ends_with(".o")
        || arg.ends_with(".a")
        || arg.ends_with(".so")
        || arg.ends_with(".dylib")
        || Path::new(arg).exists()
    {
        cmd.arg(arg);
    } else {
        cmd.arg(format!("-l{arg}"));
    }
}

/// Compile a [`MirProgram`] ahead-of-time into a standalone native executable via Clang.
///
/// Returns the emitted textual LLVM IR on success.
pub fn compile_aot(
    program: &MirProgram,
    output_bin: &Path,
    opt_level: u8,
) -> Result<String, String> {
    compile_aot_with_options(
        program,
        output_bin,
        &AotOptions {
            opt_level,
            emit_obj: false,
            link_args: Vec::new(),
        },
    )
}

/// Compile a [`MirProgram`] ahead-of-time via Clang using explicit [`AotOptions`]
/// (`-O<N>`, `--emit-obj` -> `-c`, and linker arguments).
///
/// Returns the emitted textual LLVM IR on success.
pub fn compile_aot_with_options(
    mir: &MirProgram,
    output_path: &Path,
    opts: &AotOptions,
) -> Result<String, String> {
    let ll_source = emit_llvm_ir(mir);
    let tmp_dir = std::env::temp_dir();
    let seq = LL_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let ll_path = tmp_dir.join(format!("sigillum_aot_{pid}_{seq}.ll"));

    std::fs::write(&ll_path, &ll_source)
        .map_err(|e| format!("failed to write temporary LLVM IR file: {e}"))?;

    let opt_flag = format!("-O{}", opts.opt_level.min(3));
    let mut cmd = Command::new("clang");
    cmd.arg("-Wno-override-module").arg(&opt_flag);
    if opts.emit_obj {
        cmd.arg("-c").arg(&ll_path).arg("-o").arg(output_path);
    } else {
        cmd.arg(&ll_path);
        for link_arg in &opts.link_args {
            push_link_arg(&mut cmd, link_arg);
        }
        cmd.arg("-o").arg(output_path);
    }

    let output = cmd.output();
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
