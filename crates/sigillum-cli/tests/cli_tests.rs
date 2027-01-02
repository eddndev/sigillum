use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn sigillum_bin() -> &'static str {
    env!("CARGO_BIN_EXE_sigillum")
}

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn tmp_path(prefix: &str, ext: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("{prefix}_{}_{seq}{ext}", std::process::id()))
}

#[test]
fn cli_build_supports_opt_levels_and_runs_verified_sum() {
    let example = workspace_root().join("examples/verified_sum.sgl");

    for flag in ["--O0", "--O1", "--O2", "--O3", "-O2"] {
        let out_bin = tmp_path("sigillum_cli_build", "");
        let output = Command::new(sigillum_bin())
            .arg("build")
            .arg(&example)
            .arg(flag)
            .arg("-o")
            .arg(&out_bin)
            .output()
            .expect("failed to invoke sigillum build");

        assert!(
            output.status.success(),
            "`sigillum build {flag}` failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );

        let run_status = Command::new(&out_bin)
            .status()
            .expect("failed to execute built binary");
        let _ = std::fs::remove_file(&out_bin);
        assert_eq!(
            run_status.code(),
            Some(57),
            "built binary for {flag} returned unexpected exit code"
        );
    }
}

#[test]
fn cli_run_and_interp_verified_sum() {
    let example = workspace_root().join("examples/verified_sum.sgl");

    let run_out = Command::new(sigillum_bin())
        .args(["run", "--O2"])
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum run");
    assert_eq!(run_out.status.code(), Some(57));

    let interp_out = Command::new(sigillum_bin())
        .arg("interp")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum interp");
    assert!(interp_out.status.success());
    let stdout = String::from_utf8_lossy(&interp_out.stdout);
    assert!(
        stdout.contains("Int(57)"),
        "expected Int(57) in interp output, got: {stdout}"
    );
}

#[test]
fn cli_errors_cleanly_when_main_is_missing() {
    let no_main = workspace_root().join("examples/zero_prefix.sgl");

    for subcmd in ["run", "interp"] {
        let out = Command::new(sigillum_bin())
            .arg(subcmd)
            .arg(&no_main)
            .output()
            .expect("failed to invoke sigillum");
        assert!(
            !out.status.success(),
            "`sigillum {subcmd}` should fail without main"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("no `fn main()` entry point"),
            "expected clean missing-main error for `{subcmd}`, got:\n{stderr}"
        );
    }

    let out_bin = tmp_path("sigillum_cli_nomain", "");
    let build_out = Command::new(sigillum_bin())
        .arg("build")
        .arg(&no_main)
        .arg("-o")
        .arg(&out_bin)
        .output()
        .expect("failed to invoke sigillum build");
    let _ = std::fs::remove_file(&out_bin);
    assert!(!build_out.status.success());
    let stderr = String::from_utf8_lossy(&build_out.stderr);
    assert!(
        stderr.contains("no `fn main()` entry point"),
        "expected clean missing-main error for `build`, got:\n{stderr}"
    );
}

#[test]
fn cli_errors_cleanly_on_invalid_source_and_bad_flags() {
    let bad_file = tmp_path("sigillum_bad_src", ".sgl");
    std::fs::write(&bad_file, "fn main() -> u64 { let x: u64 = true; x }\n")
        .expect("write bad file");

    for subcmd in ["check", "verify", "emit-ir", "interp", "run"] {
        let out = Command::new(sigillum_bin())
            .arg(subcmd)
            .arg(&bad_file)
            .output()
            .expect("failed to invoke sigillum");
        assert!(
            !out.status.success(),
            "`sigillum {subcmd}` must fail on type error"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !stderr.is_empty(),
            "expected diagnostic output on stderr for `{subcmd}`"
        );
    }
    let _ = std::fs::remove_file(&bad_file);

    // Invalid optimization flag
    let example = workspace_root().join("examples/verified_sum.sgl");
    let bad_opt = Command::new(sigillum_bin())
        .arg("build")
        .arg(&example)
        .arg("--O9")
        .output()
        .expect("failed to invoke sigillum");
    assert!(!bad_opt.status.success());
    assert!(String::from_utf8_lossy(&bad_opt.stderr).contains("unknown option `--O9`"));

    // Missing output path after `-o`
    let missing_o = Command::new(sigillum_bin())
        .arg("build")
        .arg(&example)
        .arg("-o")
        .output()
        .expect("failed to invoke sigillum");
    assert!(!missing_o.status.success());
    assert!(String::from_utf8_lossy(&missing_o.stderr).contains("missing output path after `-o`"));

    // Missing input file
    let missing_file = Command::new(sigillum_bin())
        .args(["check", "/nonexistent/does_not_exist_sigillum.sgl"])
        .output()
        .expect("failed to invoke sigillum");
    assert!(!missing_file.status.success());
    assert!(String::from_utf8_lossy(&missing_file.stderr).contains("failed to read"));
}

#[test]
fn cli_verifies_zero_prefix_and_binary_search_examples() {
    for rel in ["examples/zero_prefix.sgl", "examples/binary_search.sgl"] {
        let path = workspace_root().join(rel);
        let out = Command::new(sigillum_bin())
            .arg("verify")
            .arg(&path)
            .output()
            .expect("failed to invoke sigillum verify");
        assert!(
            out.status.success(),
            "`sigillum verify {rel}` failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("0 failed"),
            "expected `0 failed` for {rel}, got: {stdout}"
        );
    }
}

#[test]
fn cli_verify_interp_and_run_search_result_example() {
    let example = workspace_root().join("examples/search_result.sgl");

    let verify_out = Command::new(sigillum_bin())
        .arg("verify")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum verify");
    assert!(
        verify_out.status.success(),
        "`sigillum verify examples/search_result.sgl` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&verify_out.stdout),
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_stdout = String::from_utf8_lossy(&verify_out.stdout);
    assert!(
        verify_stdout.contains("0 failed"),
        "expected `0 failed` for search_result.sgl, got: {verify_stdout}"
    );

    let interp_out = Command::new(sigillum_bin())
        .arg("interp")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum interp");
    assert!(
        interp_out.status.success(),
        "`sigillum interp examples/search_result.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&interp_out.stderr)
    );
    let interp_stdout = String::from_utf8_lossy(&interp_out.stdout);
    assert!(
        interp_stdout.contains("Int(42)"),
        "expected Int(42) in interp output, got: {interp_stdout}"
    );

    let run_out = Command::new(sigillum_bin())
        .args(["run", "--O2"])
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum run");
    assert_eq!(
        run_out.status.code(),
        Some(42),
        "`sigillum run examples/search_result.sgl` returned unexpected exit code:\nstderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
}

#[test]
fn cli_verify_interp_emit_ir_and_run_bounded_stack_example() {
    let example = workspace_root().join("examples/bounded_stack.sgl");

    let verify_out = Command::new(sigillum_bin())
        .arg("verify")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum verify");
    assert!(
        verify_out.status.success(),
        "`sigillum verify examples/bounded_stack.sgl` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&verify_out.stdout),
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_stdout = String::from_utf8_lossy(&verify_out.stdout);
    assert!(
        verify_stdout.contains("0 failed"),
        "expected `0 failed` for bounded_stack.sgl, got: {verify_stdout}"
    );

    let interp_out = Command::new(sigillum_bin())
        .arg("interp")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum interp");
    assert!(
        interp_out.status.success(),
        "`sigillum interp examples/bounded_stack.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&interp_out.stderr)
    );
    let interp_stdout = String::from_utf8_lossy(&interp_out.stdout);
    assert!(
        interp_stdout.contains("Int(84)"),
        "expected Int(84) in interp output, got: {interp_stdout}"
    );

    let ir_out = Command::new(sigillum_bin())
        .arg("emit-ir")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum emit-ir");
    assert!(
        ir_out.status.success(),
        "`sigillum emit-ir examples/bounded_stack.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&ir_out.stderr)
    );
    let ir_stdout = String::from_utf8_lossy(&ir_out.stdout);
    assert!(
        ir_stdout.contains("%struct.BoundedStack"),
        "expected %struct.BoundedStack in emit-ir output"
    );

    let run_out = Command::new(sigillum_bin())
        .args(["run", "--O2"])
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum run");
    assert_eq!(
        run_out.status.code(),
        Some(84),
        "`sigillum run examples/bounded_stack.sgl` returned unexpected exit code:\nstderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
}

#[test]
fn cli_verify_interp_and_run_recursive_sum_example() {
    let example = workspace_root().join("examples/recursive_sum.sgl");

    let verify_out = Command::new(sigillum_bin())
        .arg("verify")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum verify");
    assert!(
        verify_out.status.success(),
        "`sigillum verify examples/recursive_sum.sgl` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&verify_out.stdout),
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_stdout = String::from_utf8_lossy(&verify_out.stdout);
    assert!(
        verify_stdout.contains("0 failed"),
        "expected `0 failed` for recursive_sum.sgl, got: {verify_stdout}"
    );

    let interp_out = Command::new(sigillum_bin())
        .arg("interp")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum interp");
    assert!(
        interp_out.status.success(),
        "`sigillum interp examples/recursive_sum.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&interp_out.stderr)
    );
    let interp_stdout = String::from_utf8_lossy(&interp_out.stdout);
    assert!(
        interp_stdout.contains("Int(95)"),
        "expected Int(95) in interp output, got: {interp_stdout}"
    );

    let run_out = Command::new(sigillum_bin())
        .args(["run", "--O2"])
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum run");
    assert_eq!(
        run_out.status.code(),
        Some(95),
        "`sigillum run examples/recursive_sum.sgl` returned unexpected exit code:\nstderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
}

#[test]
fn cli_verify_interp_emit_ir_and_run_generic_option_example() {
    let example = workspace_root().join("examples/generic_option.sgl");

    let verify_out = Command::new(sigillum_bin())
        .arg("verify")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum verify");
    assert!(
        verify_out.status.success(),
        "`sigillum verify examples/generic_option.sgl` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&verify_out.stdout),
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_stdout = String::from_utf8_lossy(&verify_out.stdout);
    assert!(
        verify_stdout.contains("0 failed"),
        "expected `0 failed` for generic_option.sgl, got: {verify_stdout}"
    );

    let interp_out = Command::new(sigillum_bin())
        .arg("interp")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum interp");
    assert!(
        interp_out.status.success(),
        "`sigillum interp examples/generic_option.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&interp_out.stderr)
    );
    let interp_stdout = String::from_utf8_lossy(&interp_out.stdout);
    assert!(
        interp_stdout.contains("Int(88)"),
        "expected Int(88) in interp output, got: {interp_stdout}"
    );

    let ir_out = Command::new(sigillum_bin())
        .arg("emit-ir")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum emit-ir");
    assert!(
        ir_out.status.success(),
        "`sigillum emit-ir examples/generic_option.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&ir_out.stderr)
    );
    let ir_stdout = String::from_utf8_lossy(&ir_out.stdout);
    assert!(
        ir_stdout.contains("%enum.Option__u64"),
        "expected %enum.Option__u64 in emit-ir output"
    );

    let run_out = Command::new(sigillum_bin())
        .args(["run", "--O2"])
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum run");
    assert_eq!(
        run_out.status.code(),
        Some(88),
        "`sigillum run examples/generic_option.sgl` returned unexpected exit code:\nstderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
}

#[test]
fn cli_verify_interp_emit_ir_and_run_multi_module_example() {
    let example = workspace_root().join("examples/multi_module/main.sgl");

    let verify_out = Command::new(sigillum_bin())
        .arg("verify")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum verify");
    assert!(
        verify_out.status.success(),
        "`sigillum verify examples/multi_module/main.sgl` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&verify_out.stdout),
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_stdout = String::from_utf8_lossy(&verify_out.stdout);
    assert!(
        verify_stdout.contains("0 failed"),
        "expected `0 failed` for multi_module/main.sgl, got: {verify_stdout}"
    );

    let interp_out = Command::new(sigillum_bin())
        .arg("interp")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum interp");
    assert!(
        interp_out.status.success(),
        "`sigillum interp examples/multi_module/main.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&interp_out.stderr)
    );
    let interp_stdout = String::from_utf8_lossy(&interp_out.stdout);
    assert!(
        interp_stdout.contains("Int(77)"),
        "expected Int(77) in interp output, got: {interp_stdout}"
    );

    let ir_out = Command::new(sigillum_bin())
        .arg("emit-ir")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum emit-ir");
    assert!(
        ir_out.status.success(),
        "`sigillum emit-ir examples/multi_module/main.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&ir_out.stderr)
    );
    let ir_stdout = String::from_utf8_lossy(&ir_out.stdout);
    assert!(
        ir_stdout.contains("%enum.core__option__Option__usize"),
        "expected %enum.core__option__Option__usize in emit-ir output"
    );
    assert!(
        ir_stdout.contains("@sig_search__binary_search"),
        "expected @sig_search__binary_search in emit-ir output"
    );

    let run_out = Command::new(sigillum_bin())
        .args(["run", "--O2"])
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum run");
    assert_eq!(
        run_out.status.code(),
        Some(77),
        "`sigillum run examples/multi_module/main.sgl` returned unexpected exit code:\nstderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
}

#[test]
fn cli_verify_interp_emit_ir_and_run_ring_buffer_example() {
    let example = workspace_root().join("examples/ring_buffer.sgl");

    let verify_out = Command::new(sigillum_bin())
        .arg("verify")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum verify");
    assert!(
        verify_out.status.success(),
        "`sigillum verify examples/ring_buffer.sgl` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&verify_out.stdout),
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_stdout = String::from_utf8_lossy(&verify_out.stdout);
    assert!(
        verify_stdout.contains("0 failed"),
        "expected `0 failed` for ring_buffer.sgl, got: {verify_stdout}"
    );

    let interp_out = Command::new(sigillum_bin())
        .arg("interp")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum interp");
    assert!(
        interp_out.status.success(),
        "`sigillum interp examples/ring_buffer.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&interp_out.stderr)
    );
    let interp_stdout = String::from_utf8_lossy(&interp_out.stdout);
    assert!(
        interp_stdout.contains("Int(96)"),
        "expected Int(96) in interp output, got: {interp_stdout}"
    );

    let ir_out = Command::new(sigillum_bin())
        .arg("emit-ir")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum emit-ir");
    assert!(
        ir_out.status.success(),
        "`sigillum emit-ir examples/ring_buffer.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&ir_out.stderr)
    );
    let ir_stdout = String::from_utf8_lossy(&ir_out.stdout);
    assert!(
        ir_stdout.contains("%struct.RingBuffer__u64__4"),
        "expected %struct.RingBuffer__u64__4 in emit-ir output"
    );
    assert!(
        ir_stdout.contains("@sig_RingBuffer__push__u64__4"),
        "expected @sig_RingBuffer__push__u64__4 in emit-ir output"
    );

    let run_out = Command::new(sigillum_bin())
        .args(["run", "--O2"])
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum run");
    assert_eq!(
        run_out.status.code(),
        Some(96),
        "`sigillum run examples/ring_buffer.sgl` returned unexpected exit code:\nstderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
}

#[test]
fn cli_verify_interp_emit_ir_and_run_generic_sort_example() {
    let example = workspace_root().join("examples/generic_sort.sgl");

    let verify_out = Command::new(sigillum_bin())
        .arg("verify")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum verify");
    assert!(
        verify_out.status.success(),
        "`sigillum verify examples/generic_sort.sgl` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&verify_out.stdout),
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_stdout = String::from_utf8_lossy(&verify_out.stdout);
    assert!(
        verify_stdout.contains("0 failed"),
        "expected `0 failed` for generic_sort.sgl, got: {verify_stdout}"
    );

    let interp_out = Command::new(sigillum_bin())
        .arg("interp")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum interp");
    assert!(
        interp_out.status.success(),
        "`sigillum interp examples/generic_sort.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&interp_out.stderr)
    );
    let interp_stdout = String::from_utf8_lossy(&interp_out.stdout);
    assert!(
        interp_stdout.contains("Int(51)"),
        "expected Int(51) in interp output, got: {interp_stdout}"
    );

    let ir_out = Command::new(sigillum_bin())
        .arg("emit-ir")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum emit-ir");
    assert!(
        ir_out.status.success(),
        "`sigillum emit-ir examples/generic_sort.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&ir_out.stderr)
    );
    let ir_stdout = String::from_utf8_lossy(&ir_out.stdout);
    assert!(
        ir_stdout.contains("@sig_insertion_sort__u64"),
        "expected @sig_insertion_sort__u64 in emit-ir output"
    );
    assert!(
        ir_stdout.contains("@sig_binary_search__PacketKey"),
        "expected @sig_binary_search__PacketKey in emit-ir output"
    );

    let run_out = Command::new(sigillum_bin())
        .args(["run", "--O2"])
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum run");
    assert_eq!(
        run_out.status.code(),
        Some(51),
        "`sigillum run examples/generic_sort.sgl` returned unexpected exit code:\nstderr: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
}

#[test]
fn cli_verify_interp_emit_ir_run_tlv_parser_and_emit_obj_link_c() {
    let example = workspace_root().join("examples/tlv_parser.sgl");

    let verify_out = Command::new(sigillum_bin())
        .arg("verify")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum verify");
    assert!(
        verify_out.status.success(),
        "`sigillum verify examples/tlv_parser.sgl` failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&verify_out.stdout),
        String::from_utf8_lossy(&verify_out.stderr)
    );
    let verify_stdout = String::from_utf8_lossy(&verify_out.stdout);
    assert!(
        verify_stdout.contains("0 failed"),
        "expected `0 failed` for tlv_parser.sgl, got: {verify_stdout}"
    );

    let interp_out = Command::new(sigillum_bin())
        .arg("interp")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum interp");
    assert!(
        interp_out.status.success(),
        "`sigillum interp examples/tlv_parser.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&interp_out.stderr)
    );
    let interp_stdout = String::from_utf8_lossy(&interp_out.stdout);
    assert!(
        interp_stdout.contains("TLV OK\n") && interp_stdout.contains("Int(42)"),
        "expected TLV OK and Int(42) in interp output, got: {interp_stdout}"
    );

    let ir_out = Command::new(sigillum_bin())
        .arg("emit-ir")
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum emit-ir");
    assert!(
        ir_out.status.success(),
        "`sigillum emit-ir examples/tlv_parser.sgl` failed:\nstderr: {}",
        String::from_utf8_lossy(&ir_out.stderr)
    );
    let ir_stdout = String::from_utf8_lossy(&ir_out.stdout);
    assert!(ir_stdout.contains("@__sgl_bytes_"));
    assert!(ir_stdout.contains("declare i64 @write(i32, ptr, i64)"));

    let run_out = Command::new(sigillum_bin())
        .args(["run", "--O2"])
        .arg(&example)
        .output()
        .expect("failed to invoke sigillum run");
    assert_eq!(run_out.status.code(), Some(42));
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "TLV OK\n");

    // Also test `sigillum build --emit-obj` on a library module without `main` + `--link`.
    let tmp = std::env::temp_dir().join(format!("sigillum_cli_ffi_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&tmp);
    let lib_sgl = tmp.join("lib_add.sgl");
    let lib_obj = tmp.join("lib_add.o");
    std::fs::write(
        &lib_sgl,
        "pub sealed fn add_ten(x: u64) -> u64 requires x@ <= 1000 ensures result@ == x@ + 10 { x + 10u64 }\n",
    )
    .unwrap();
    let obj_out = Command::new(sigillum_bin())
        .args(["build", "--emit-obj", "-o"])
        .arg(&lib_obj)
        .arg(&lib_sgl)
        .output()
        .expect("failed to invoke sigillum build --emit-obj");
    assert!(
        obj_out.status.success(),
        "sigillum build --emit-obj failed:\nstderr: {}",
        String::from_utf8_lossy(&obj_out.stderr)
    );
    assert!(lib_obj.exists(), "expected object file to be emitted");

    // Link a C object helper into a Sigillum binary via `sigillum run --link`.
    let c_helper = tmp.join("helper.c");
    let c_obj = tmp.join("helper.o");
    std::fs::write(
        &c_helper,
        "#include <stdint.h>\nuint64_t c_triple(uint64_t x) { return x * 3; }\n",
    )
    .unwrap();
    let clang_status = Command::new("clang")
        .args(["-O2", "-c"])
        .arg(&c_helper)
        .arg("-o")
        .arg(&c_obj)
        .status()
        .expect("clang failed");
    assert!(clang_status.success());

    let caller_sgl = tmp.join("caller.sgl");
    std::fs::write(
        &caller_sgl,
        r#"
extern "C" {
    fn c_triple(x: u64) -> u64
        requires x@ <= 50;
}
pub sealed fn main() -> u64 {
    unsafe { c_triple(21u64) }
}
"#,
    )
    .unwrap();
    let link_run = Command::new(sigillum_bin())
        .args(["run", "--link"])
        .arg(&c_obj)
        .arg(&caller_sgl)
        .output()
        .expect("failed to invoke sigillum run --link");
    assert_eq!(
        link_run.status.code(),
        Some(63),
        "sigillum run --link failed:\nstderr: {}",
        String::from_utf8_lossy(&link_run.stderr)
    );
    let _ = std::fs::remove_dir_all(&tmp);
}
