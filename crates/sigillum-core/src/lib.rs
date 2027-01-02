//! End-to-end compiler driver for Sigillum v0.
//!
//! Connects `diagnostics` -> `lexer` -> `parser` -> `sema` -> `vcgen` (Lean 4)
//! -> `mir` (proof erasure + interpreter oracle) -> `codegen` (LLVM IR + Clang AOT).

use std::path::Path;

pub use codegen::{compile_aot, emit_llvm_ir};
pub use diagnostics::{ColorMode, DiagnosticBag, DiagnosticRenderer, FileId, SourceMap};
pub use lexer::Interner;
pub use mir::{DEFAULT_STEP_BUDGET, MirProgram, MirValue, erase_and_lower, eval_fn};
pub use parser::{Program, parse_source};
pub use sema::{PtrWidth, SemaResult, analyze_program};
pub use vcgen::{DischargeSummary, Vc, discharge_with_lean, generate_vcs, render_lean_module};

/// Returns the current Sigillum compiler version string.
pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

/// Complete checked compilation unit ready for VCGen, MIR lowering, or codegen.
pub struct CheckedUnit {
    pub source_map: SourceMap,
    pub file_id: FileId,
    pub interner: Interner,
    pub program: Program,
    pub sema: SemaResult,
    pub diags: DiagnosticBag,
}

/// Run frontend static analysis (`lexer` -> `parser` -> `sema`).
pub fn check_source(name: impl Into<String>, src: impl Into<String>) -> CheckedUnit {
    let mut source_map = SourceMap::new();
    let src_string = src.into();
    let file_id = source_map.add_file(name, src_string);
    let mut interner = Interner::new();

    let (program, mut diags) = {
        let src_ref = source_map.get(file_id).unwrap().source();
        parse_source(file_id, src_ref, &mut interner)
    };

    let sema = {
        let src_ref = source_map.get(file_id).unwrap().source();
        analyze_program(&program, src_ref, &interner, &mut diags)
    };

    CheckedUnit {
        source_map,
        file_id,
        interner,
        program,
        sema,
        diags,
    }
}

/// Run frontend static analysis AND discharge all verification conditions with Lean 4.
pub fn verify_source(
    name: impl Into<String>,
    src: impl Into<String>,
    ptr_width: PtrWidth,
) -> Result<(CheckedUnit, DischargeSummary), String> {
    let mut unit = check_source(name, src);
    if unit.diags.has_errors() {
        return Ok((
            unit,
            DischargeSummary {
                total_vcs: 0,
                proved_vcs: 0,
                failed_vcs: 0,
            },
        ));
    }

    let vcs = {
        let src_ref = unit.source_map.get(unit.file_id).unwrap().source();
        generate_vcs(
            &unit.program,
            &unit.sema,
            src_ref,
            &unit.interner,
            ptr_width,
        )
    };
    let summary = discharge_with_lean(&vcs, &mut unit.diags)?;
    Ok((unit, summary))
}

/// Erase proofs and lower a checked unit into bare-metal MIR.
pub fn lower_to_mir(unit: &CheckedUnit, ptr_width: PtrWidth) -> MirProgram {
    let src_ref = unit.source_map.get(unit.file_id).unwrap().source();
    erase_and_lower(
        &unit.program,
        &unit.sema,
        src_ref,
        &unit.interner,
        ptr_width,
    )
}

/// Verify with Lean 4, erase proofs, emit LLVM IR, and compile a native binary via Clang AOT.
pub fn build_native(
    name: impl Into<String>,
    src: impl Into<String>,
    output_bin: &Path,
    opt_level: u8,
) -> Result<(CheckedUnit, DischargeSummary, String), String> {
    let (unit, summary) = verify_source(name, src, PtrWidth::W64)?;
    if unit.diags.has_errors() {
        return Ok((unit, summary, String::new()));
    }
    let mir_prog = lower_to_mir(&unit, PtrWidth::W64);
    match mir_prog.functions.iter().find(|f| f.name == "main") {
        None => {
            return Err(
                "cannot build native executable: no `fn main()` entry point defined".into(),
            );
        }
        Some(main_fn) if main_fn.params.iter().any(|(_, ty)| *ty != mir::MirTy::Void) => {
            return Err("`fn main` must take 0 runtime parameters".into());
        }
        Some(_) => {}
    }
    let ll = compile_aot(&mir_prog, output_bin, opt_level)?;
    Ok((unit, summary, ll))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn version_is_non_empty() {
        assert!(!version().is_empty());
    }
}
