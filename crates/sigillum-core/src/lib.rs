//! End-to-end compiler driver for Sigillum v0.
//!
//! Connects `diagnostics` -> `lexer` -> `parser` -> `loader` -> `sema`
//! -> `vcgen` (Lean 4) -> `mir` (proof erasure + interpreter oracle)
//! -> `codegen` (LLVM IR + Clang AOT).

pub mod loader;
pub mod stdlib;

use std::path::{Path, PathBuf};

pub use codegen::{AotOptions, compile_aot, compile_aot_with_options, emit_llvm_ir};
pub use diagnostics::{ColorMode, DiagnosticBag, DiagnosticRenderer, FileId, SourceMap};
pub use lexer::Interner;
pub use mir::{
    DEFAULT_STEP_BUDGET, MirProgram, MirValue, erase_and_lower, eval_fn, eval_fn_with_io,
};
pub use parser::{Program, parse_source, parse_source_with_base};
pub use sema::{PtrWidth, SemaResult, analyze_program};
pub use vcgen::{
    DischargeReport, DischargeSummary, UnitReport, UnitStatus, Vc, VerifyOptions,
    discharge_with_lean, discharge_with_lean_options, generate_vcs, render_lean_module,
};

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

fn check_source_with_paths(
    name: String,
    src: String,
    root_file: Option<&Path>,
    mod_dir: Option<&Path>,
) -> CheckedUnit {
    let mut source_map = SourceMap::new();
    let file_id = source_map.add_file(name, src);
    let mut interner = Interner::new();

    let (mut program, mut diags, mut next_expr_id) = {
        let src_ref = source_map.get(file_id).unwrap().source();
        parse_source_with_base(file_id, src_ref, &mut interner, 0)
    };

    loader::expand_modules(
        &mut program,
        root_file,
        mod_dir,
        &mut source_map,
        &mut interner,
        &mut diags,
        &mut next_expr_id,
    );

    let sema = analyze_program(&program, &source_map, &interner, &mut diags);

    CheckedUnit {
        source_map,
        file_id,
        interner,
        program,
        sema,
        diags,
    }
}

/// Run frontend static analysis (`lexer` -> `parser` -> `loader` -> `sema`).
pub fn check_source(name: impl Into<String>, src: impl Into<String>) -> CheckedUnit {
    let name_str = name.into();
    let src_str = src.into();
    let mod_dir = loader::derive_mod_dir_from_name(&name_str);
    let root_file = mod_dir.as_ref().map(|_| PathBuf::from(&name_str));
    check_source_with_paths(name_str, src_str, root_file.as_deref(), mod_dir.as_deref())
}

/// Read an on-disk `.sgl` entry point, expand external modules, and run frontend analysis.
pub fn check_file(path: &Path) -> Result<CheckedUnit, String> {
    let src = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    let mod_dir = path.parent().map(|p| {
        if p.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            p.to_path_buf()
        }
    });
    Ok(check_source_with_paths(
        path.display().to_string(),
        src,
        Some(path),
        mod_dir.as_deref(),
    ))
}

fn verify_unit_with_options(
    mut unit: CheckedUnit,
    ptr_width: PtrWidth,
    opts: &VerifyOptions,
) -> Result<(CheckedUnit, DischargeReport), String> {
    if unit.diags.has_errors() {
        return Ok((
            unit,
            DischargeReport {
                summary: DischargeSummary {
                    total_vcs: 0,
                    proved_vcs: 0,
                    failed_vcs: 0,
                },
                units: Vec::new(),
                total_elapsed: std::time::Duration::ZERO,
                cached_units: 0,
                total_units: 0,
                dumped_lean: None,
            },
        ));
    }

    let vcs = generate_vcs(
        &unit.program,
        &unit.sema,
        &unit.source_map,
        &unit.interner,
        ptr_width,
    );
    let report = discharge_with_lean_options(&vcs, Some(&unit.source_map), opts, &mut unit.diags)?;
    Ok((unit, report))
}

/// Run frontend static analysis AND discharge all verification conditions with explicit [`VerifyOptions`].
pub fn verify_source_with_options(
    name: impl Into<String>,
    src: impl Into<String>,
    ptr_width: PtrWidth,
    opts: &VerifyOptions,
) -> Result<(CheckedUnit, DischargeReport), String> {
    let unit = check_source(name, src);
    verify_unit_with_options(unit, ptr_width, opts)
}

/// Read an on-disk `.sgl` file, expand modules, run frontend analysis, and discharge all VCs
/// with explicit [`VerifyOptions`].
pub fn verify_file_with_options(
    path: &Path,
    ptr_width: PtrWidth,
    opts: &VerifyOptions,
) -> Result<(CheckedUnit, DischargeReport), String> {
    let unit = check_file(path)?;
    verify_unit_with_options(unit, ptr_width, opts)
}

/// Run frontend static analysis AND discharge all verification conditions with Lean 4.
pub fn verify_source(
    name: impl Into<String>,
    src: impl Into<String>,
    ptr_width: PtrWidth,
) -> Result<(CheckedUnit, DischargeSummary), String> {
    let (unit, report) =
        verify_source_with_options(name, src, ptr_width, &VerifyOptions::default())?;
    Ok((unit, report.summary))
}

/// Read an on-disk `.sgl` file, expand modules, run frontend analysis, and discharge all VCs with Lean 4.
pub fn verify_file(
    path: &Path,
    ptr_width: PtrWidth,
) -> Result<(CheckedUnit, DischargeSummary), String> {
    let (unit, report) = verify_file_with_options(path, ptr_width, &VerifyOptions::default())?;
    Ok((unit, report.summary))
}

/// Erase proofs and lower a checked unit into bare-metal MIR.
pub fn lower_to_mir(unit: &CheckedUnit, ptr_width: PtrWidth) -> MirProgram {
    erase_and_lower(
        &unit.program,
        &unit.sema,
        &unit.source_map,
        &unit.interner,
        ptr_width,
    )
}

fn compile_verified_unit(
    unit: CheckedUnit,
    report: DischargeReport,
    output_path: &Path,
    opts: &AotOptions,
) -> Result<(CheckedUnit, DischargeReport, String), String> {
    if unit.diags.has_errors() {
        return Ok((unit, report, String::new()));
    }
    let mir_prog = lower_to_mir(&unit, PtrWidth::W64);
    if !opts.emit_obj {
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
    }
    let ll = compile_aot_with_options(&mir_prog, output_path, opts)?;
    Ok((unit, report, ll))
}

/// Verify with Lean 4, erase proofs, emit LLVM IR, and compile a native binary via Clang AOT.
pub fn build_native(
    name: impl Into<String>,
    src: impl Into<String>,
    output_bin: &Path,
    opt_level: u8,
) -> Result<(CheckedUnit, DischargeSummary, String), String> {
    let (unit, report) =
        verify_source_with_options(name, src, PtrWidth::W64, &VerifyOptions::default())?;
    let opts = AotOptions {
        opt_level,
        emit_obj: false,
        link_args: Vec::new(),
    };
    let (unit, report, ll) = compile_verified_unit(unit, report, output_bin, &opts)?;
    Ok((unit, report.summary, ll))
}

/// Read an on-disk `.sgl` entry point, expand modules, verify with Lean 4, erase proofs,
/// emit LLVM IR, and compile a native binary via Clang AOT.
pub fn build_native_file(
    path: &Path,
    output_bin: &Path,
    opt_level: u8,
) -> Result<(CheckedUnit, DischargeSummary, String), String> {
    let opts = AotOptions {
        opt_level,
        emit_obj: false,
        link_args: Vec::new(),
    };
    build_native_file_with_options(path, output_bin, &opts)
}

/// Read an on-disk `.sgl` entry point, expand modules, verify with Lean 4, erase proofs,
/// emit LLVM IR, and compile via Clang AOT with explicit [`AotOptions`] (`--emit-obj`, `--link`).
pub fn build_native_file_with_options(
    path: &Path,
    output: &Path,
    opts: &AotOptions,
) -> Result<(CheckedUnit, DischargeSummary, String), String> {
    let (unit, report, ll) =
        build_native_file_with_all_options(path, output, opts, &VerifyOptions::default())?;
    Ok((unit, report.summary, ll))
}

/// Read an on-disk `.sgl` entry point, expand modules, verify with explicit [`VerifyOptions`],
/// erase proofs, emit LLVM IR, and compile via Clang AOT with explicit [`AotOptions`].
pub fn build_native_file_with_all_options(
    path: &Path,
    output: &Path,
    aot_opts: &AotOptions,
    verify_opts: &VerifyOptions,
) -> Result<(CheckedUnit, DischargeReport, String), String> {
    let (unit, report) = verify_file_with_options(path, PtrWidth::W64, verify_opts)?;
    compile_verified_unit(unit, report, output, aot_opts)
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::*;

    static TMP_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDir {
        path: PathBuf,
    }

    impl TempDir {
        fn new(prefix: &str) -> Self {
            let seq = TMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("{prefix}_{}_{seq}", std::process::id()));
            let _ = std::fs::remove_dir_all(&path);
            std::fs::create_dir_all(&path).expect("create temp dir");
            Self { path }
        }

        fn write(&self, rel: &str, content: &str) -> PathBuf {
            let p = self.path.join(rel);
            if let Some(parent) = p.parent() {
                std::fs::create_dir_all(parent).expect("create parent dir");
            }
            std::fs::write(&p, content).expect("write temp file");
            p
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }

    #[test]
    fn version_is_non_empty() {
        assert!(!version().is_empty());
    }

    #[test]
    fn multi_file_loader_supports_flat_and_directory_modules() {
        let dir = TempDir::new("sigillum_mod_load");
        dir.write(
            "math.sgl",
            r#"
pub sealed fn add_ten(x: u64) -> u64
    requires x@ <= 100
    ensures result@ == x@ + 10
{
    x + 10u64
}
"#,
        );
        dir.write(
            "nested/mod.sgl",
            r#"
pub mod leaf;
pub use leaf::MAGIC;
"#,
        );
        dir.write(
            "nested/leaf.sgl",
            r#"
pub const MAGIC: u64 = 32u64;
"#,
        );
        let main = dir.write(
            "main.sgl",
            r#"
mod math;
mod nested;

use math::add_ten;
use nested::MAGIC;

pub sealed fn main() -> u64
    ensures result@ == 42
{
    add_ten(MAGIC)
}
"#,
        );

        let (unit, summary) = verify_file(&main, PtrWidth::W64).expect("verify_file failed");
        assert!(
            !unit.diags.has_errors(),
            "unexpected diagnostics:\n{}",
            DiagnosticRenderer::new(&unit.source_map, ColorMode::Never)
                .render_all(unit.diags.as_slice())
        );
        assert_eq!(summary.failed_vcs, 0);
        assert!(summary.proved_vcs >= 2);
        // Zero overhead: `core` was not referenced so only 4 files were loaded.
        assert_eq!(unit.source_map.len(), 4);

        let mir = lower_to_mir(&unit, PtrWidth::W64);
        let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("eval_fn failed");
        assert_eq!(val, MirValue::Int(42));
    }

    #[test]
    fn multi_file_loader_emits_e0211_for_missing_module() {
        let dir = TempDir::new("sigillum_mod_missing");
        let main = dir.write(
            "main.sgl",
            r#"
mod does_not_exist;
fn main() -> u64 { 0u64 }
"#,
        );
        let unit = check_file(&main).expect("check_file failed");
        assert!(
            unit.diags
                .iter()
                .any(|d| d.code.as_deref() == Some("E0211")),
            "expected E0211, got:\n{}",
            DiagnosticRenderer::new(&unit.source_map, ColorMode::Never)
                .render_all(unit.diags.as_slice())
        );
    }

    #[test]
    fn multi_file_loader_emits_e0212_for_ambiguous_module() {
        let dir = TempDir::new("sigillum_mod_ambig");
        dir.write("dup.sgl", "pub const X: u64 = 1u64;\n");
        dir.write("dup/mod.sgl", "pub const X: u64 = 2u64;\n");
        let main = dir.write(
            "main.sgl",
            r#"
mod dup;
fn main() -> u64 { 0u64 }
"#,
        );
        let unit = check_file(&main).expect("check_file failed");
        assert!(
            unit.diags
                .iter()
                .any(|d| d.code.as_deref() == Some("E0212")),
            "expected E0212, got:\n{}",
            DiagnosticRenderer::new(&unit.source_map, ColorMode::Never)
                .render_all(unit.diags.as_slice())
        );
    }

    #[test]
    fn multi_file_loader_emits_e0213_for_cyclic_module() {
        let dir = TempDir::new("sigillum_mod_cycle");
        let a_file = dir.write("a.sgl", "mod b;\n");
        std::fs::create_dir_all(dir.path.join("a")).expect("create a/");
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&a_file, dir.path.join("a/b.sgl"))
                .expect("create cyclic symlink");
            let main = dir.write("main.sgl", "mod a;\nfn main() -> u64 { 0u64 }\n");
            let unit = check_file(&main).expect("check_file failed");
            assert!(
                unit.diags
                    .iter()
                    .any(|d| d.code.as_deref() == Some("E0213")),
                "expected E0213, got:\n{}",
                DiagnosticRenderer::new(&unit.source_map, ColorMode::Never)
                    .render_all(unit.diags.as_slice())
            );
        }
    }

    #[test]
    fn multi_file_span_rendering_points_to_exact_submodule_file_and_line() {
        let dir = TempDir::new("sigillum_mod_span");
        dir.write(
            "sub.sgl",
            "pub fn ok() -> u64 {\n    1u64\n}\n\npub fn bad() -> u64 {\n    let x: u64 = true;\n    x\n}\n",
        );
        let main = dir.write("main.sgl", "mod sub;\nfn main() -> u64 { sub::ok() }\n");
        let unit = check_file(&main).expect("check_file failed");
        assert!(unit.diags.has_errors());
        let rendered = DiagnosticRenderer::new(&unit.source_map, ColorMode::Never)
            .render_all(unit.diags.as_slice());
        assert!(
            rendered.contains("sub.sgl:6:"),
            "expected span pointing to sub.sgl line 6, got:\n{rendered}"
        );
    }

    #[test]
    fn embedded_core_stdlib_verifies_and_evaluates_on_demand() {
        let src = r#"
use core::option::{Option, is_some, is_none, unwrap_or};
use core::results::{Result, is_ok, is_err, unwrap_or_res};
use core::seqs::{is_sorted, lemma_sorted_prefix_lt, lemma_sorted_suffix_gt};

pub sealed fn check_sorted<'a>(xs: &'a [u64], key: u64) -> Option<usize>
    requires is_sorted(xs@)
    requires xs@.len() == 3
    ensures match result {
        Option::Some(idx) => idx@ < xs@.len() && xs@[idx@] == key@,
        Option::None => forall(k: int) 0 <= k && k < xs@.len() ==> xs@[k] != key@,
    }
{
    let mid: usize = 1usize;
    let v: u64 = xs[mid];
    if v < key {
        proof { lemma_sorted_prefix_lt(xs@, mid@, key@); }
        if xs[2usize] == key {
            Option::Some(2usize)
        } else {
            Option::None
        }
    } else if key < v {
        proof { lemma_sorted_suffix_gt(xs@, mid@, key@); }
        if xs[0usize] == key {
            Option::Some(0usize)
        } else {
            Option::None
        }
    } else {
        Option::Some(mid)
    }
}

pub sealed fn main() -> u64
    ensures result@ == 60
{
    let arr: [u64; 3] = [10u64, 20u64, 30u64];
    let hit: Option<usize> = check_sorted(&arr, 20u64);
    let miss: Option<usize> = check_sorted(&arr, 99u64);
    assert is_some(hit);
    assert is_none(miss);

    let a: u64 = unwrap_or(Option::Some(40u64), 0u64);
    let b: u64 = unwrap_or(Option::<u64>::None, 5u64);
    let ok_r: Result<u64, u32> = Result::Ok(12u64);
    let err_r: Result<u64, u32> = Result::Err(7u32);
    assert is_ok(ok_r);
    assert is_err(err_r);
    let c: u64 = unwrap_or_res(ok_r, 0u64);
    let d: u64 = unwrap_or_res(err_r, 3u64);
    a + b + c + d
}
"#;
        let (unit, summary) =
            verify_source("core_smoke.sgl", src, PtrWidth::W64).expect("verify_source failed");
        assert!(
            !unit.diags.has_errors(),
            "unexpected diagnostics:\n{}",
            DiagnosticRenderer::new(&unit.source_map, ColorMode::Never)
                .render_all(unit.diags.as_slice())
        );
        assert_eq!(summary.failed_vcs, 0);
        assert!(summary.proved_vcs > 0);

        let mir = lower_to_mir(&unit, PtrWidth::W64);
        let val = eval_fn(&mir, "main", &[], DEFAULT_STEP_BUDGET).expect("eval_fn failed");
        assert_eq!(val, MirValue::Int(60));
    }
}
