use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{SystemTime, UNIX_EPOCH};

use sigillum_core::{
    AotOptions, ColorMode, DEFAULT_STEP_BUDGET, DiagnosticRenderer, PtrWidth,
    build_native_file_with_options, check_file, emit_llvm_ir, eval_fn_with_io, lower_to_mir,
    verify_file, version,
};

fn usage() {
    eprintln!(
        "sigillum {v} — Sealed by proof. Built for speed.\n\n\
         USAGE:\n\
         \tsigillum check <file.sgl>                                                    Lex, parse, modal/type & borrow check\n\
         \tsigillum verify <file.sgl>                                                   Check + discharge all VCs with Lean 4\n\
         \tsigillum emit-ir <file.sgl>                                                  Verify, erase proofs, and print LLVM IR\n\
         \tsigillum build <file.sgl> [-o <out>] [--O0..--O3] [--emit-obj] [--link ...]  Verify, erase, and compile native binary or `.o` via Clang\n\
         \tsigillum run <file.sgl> [--O0..--O3] [--link ...] [-l<lib>] [-L<dir>]        Verify, erase, compile AOT, and execute native binary\n\
         \tsigillum interp <file.sgl>                                                   Verify, erase, and run in MIR reference oracle\n\
         \tsigillum --version                                                           Print compiler version",
        v = version()
    );
}

fn parse_opt_flag(arg: &str) -> Option<u8> {
    match arg {
        "--O0" | "-O0" => Some(0),
        "--O1" | "-O1" => Some(1),
        "--O2" | "-O2" => Some(2),
        "--O3" | "-O3" => Some(3),
        _ => None,
    }
}

fn report_diags(unit: &sigillum_core::CheckedUnit) -> bool {
    if !unit.diags.is_empty() {
        let renderer = DiagnosticRenderer::new(&unit.source_map, ColorMode::Auto);
        eprint!("{}", renderer.render_all(unit.diags.as_slice()));
    }
    unit.diags.has_errors()
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
        return ExitCode::SUCCESS;
    }

    match args[0].as_str() {
        "-V" | "--version" => {
            println!("sigillum {}", version());
            ExitCode::SUCCESS
        }
        "-h" | "--help" => {
            usage();
            ExitCode::SUCCESS
        }
        "check" => {
            let Some(path) = args.get(1) else {
                eprintln!("error: missing input file for `check`");
                return ExitCode::FAILURE;
            };
            let unit = match check_file(Path::new(path)) {
                Ok(u) => u,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::FAILURE;
                }
            };
            if report_diags(&unit) {
                return ExitCode::FAILURE;
            }
            println!("ok: `{path}` passed lexer, parser, modal, and affine borrow checks");
            ExitCode::SUCCESS
        }
        "verify" => {
            let Some(path) = args.get(1) else {
                eprintln!("error: missing input file for `verify`");
                return ExitCode::FAILURE;
            };
            match verify_file(Path::new(path), PtrWidth::W64) {
                Ok((unit, summary)) => {
                    if report_diags(&unit) {
                        return ExitCode::FAILURE;
                    }
                    println!(
                        "sealed: `{path}` ({}/{} Lean 4 VCs proved, 0 failed)",
                        summary.proved_vcs, summary.total_vcs
                    );
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "emit-ir" => {
            let Some(path) = args.get(1) else {
                eprintln!("error: missing input file for `emit-ir`");
                return ExitCode::FAILURE;
            };
            match verify_file(Path::new(path), PtrWidth::W64) {
                Ok((unit, _)) => {
                    if report_diags(&unit) {
                        return ExitCode::FAILURE;
                    }
                    let mir = lower_to_mir(&unit, PtrWidth::W64);
                    print!("{}", emit_llvm_ir(&mir));
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "build" => {
            let mut input_path: Option<String> = None;
            let mut out_path: Option<PathBuf> = None;
            let mut opt_level: u8 = 2;
            let mut emit_obj = false;
            let mut link_args: Vec<String> = Vec::new();

            let mut i = 1;
            while i < args.len() {
                let arg = args[i].as_str();
                if arg == "-o" {
                    let Some(p) = args.get(i + 1) else {
                        eprintln!("error: missing output path after `-o`");
                        return ExitCode::FAILURE;
                    };
                    out_path = Some(PathBuf::from(p));
                    i += 2;
                } else if arg == "--emit-obj" {
                    emit_obj = true;
                    i += 1;
                } else if arg == "--link" {
                    let Some(link) = args.get(i + 1) else {
                        eprintln!("error: missing link argument after `--link`");
                        return ExitCode::FAILURE;
                    };
                    link_args.push(link.clone());
                    i += 2;
                } else if arg == "-l" || arg == "-L" {
                    let Some(val) = args.get(i + 1) else {
                        eprintln!("error: missing argument after `{arg}`");
                        return ExitCode::FAILURE;
                    };
                    link_args.push(format!("{arg}{val}"));
                    i += 2;
                } else if (arg.starts_with("-l") || arg.starts_with("-L")) && arg.len() > 2 {
                    link_args.push(arg.to_string());
                    i += 1;
                } else if let Some(level) = parse_opt_flag(arg) {
                    opt_level = level;
                    i += 1;
                } else if arg.starts_with('-') {
                    eprintln!("error: unknown option `{arg}` for `build`");
                    return ExitCode::FAILURE;
                } else if input_path.is_none() {
                    input_path = Some(args[i].clone());
                    i += 1;
                } else {
                    eprintln!("error: unexpected extra argument `{arg}` for `build`");
                    return ExitCode::FAILURE;
                }
            }

            let Some(path) = input_path else {
                eprintln!("error: missing input file for `build`");
                return ExitCode::FAILURE;
            };
            let out_path = out_path.unwrap_or_else(|| {
                if emit_obj {
                    PathBuf::from(&path).with_extension("o")
                } else {
                    let default_out = PathBuf::from(&path).with_extension("");
                    if default_out.as_os_str() == path.as_str() {
                        PathBuf::from("a.out")
                    } else {
                        default_out
                    }
                }
            });

            let opts = AotOptions {
                opt_level,
                emit_obj,
                link_args,
            };
            match build_native_file_with_options(Path::new(&path), &out_path, &opts) {
                Ok((unit, summary, _)) => {
                    if report_diags(&unit) {
                        return ExitCode::FAILURE;
                    }
                    println!(
                        "sealed & built `{}` (-O{}, {}/{} VCs proved, zero runtime proof overhead)",
                        out_path.display(),
                        opt_level,
                        summary.proved_vcs,
                        summary.total_vcs
                    );
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "run" => {
            let mut input_path: Option<String> = None;
            let mut opt_level: u8 = 2;
            let mut link_args: Vec<String> = Vec::new();

            let mut i = 1;
            while i < args.len() {
                let arg = args[i].as_str();
                if arg == "--link" {
                    let Some(link) = args.get(i + 1) else {
                        eprintln!("error: missing link argument after `--link`");
                        return ExitCode::FAILURE;
                    };
                    link_args.push(link.clone());
                    i += 2;
                } else if arg == "-l" || arg == "-L" {
                    let Some(val) = args.get(i + 1) else {
                        eprintln!("error: missing argument after `{arg}`");
                        return ExitCode::FAILURE;
                    };
                    link_args.push(format!("{arg}{val}"));
                    i += 2;
                } else if (arg.starts_with("-l") || arg.starts_with("-L")) && arg.len() > 2 {
                    link_args.push(arg.to_string());
                    i += 1;
                } else if let Some(level) = parse_opt_flag(arg) {
                    opt_level = level;
                    i += 1;
                } else if arg.starts_with('-') {
                    eprintln!("error: unknown option `{arg}` for `run`");
                    return ExitCode::FAILURE;
                } else if input_path.is_none() {
                    input_path = Some(args[i].clone());
                    i += 1;
                } else {
                    eprintln!("error: unexpected extra argument `{arg}` for `run`");
                    return ExitCode::FAILURE;
                }
            }

            let Some(path) = input_path else {
                eprintln!("error: missing input file for `run`");
                return ExitCode::FAILURE;
            };
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let tmp_bin =
                std::env::temp_dir().join(format!("sigillum_run_{}_{}", std::process::id(), nanos));
            let opts = AotOptions {
                opt_level,
                emit_obj: false,
                link_args,
            };
            match build_native_file_with_options(Path::new(&path), &tmp_bin, &opts) {
                Ok((unit, _, _)) => {
                    if report_diags(&unit) {
                        let _ = std::fs::remove_file(&tmp_bin);
                        return ExitCode::FAILURE;
                    }
                    let status = Command::new(&tmp_bin).status();
                    let _ = std::fs::remove_file(&tmp_bin);
                    match status {
                        Ok(s) => {
                            let code = s.code().unwrap_or(1) as u8;
                            ExitCode::from(code)
                        }
                        Err(e) => {
                            eprintln!("error: failed to execute compiled binary: {e}");
                            ExitCode::FAILURE
                        }
                    }
                }
                Err(e) => {
                    let _ = std::fs::remove_file(&tmp_bin);
                    eprintln!("error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "interp" => {
            let Some(path) = args.get(1) else {
                eprintln!("error: missing input file for `interp`");
                return ExitCode::FAILURE;
            };
            match verify_file(Path::new(path), PtrWidth::W64) {
                Ok((unit, summary)) => {
                    if report_diags(&unit) {
                        return ExitCode::FAILURE;
                    }
                    let mir = lower_to_mir(&unit, PtrWidth::W64);
                    if !mir.functions.iter().any(|f| f.name == "main") {
                        eprintln!(
                            "error: cannot interpret `{path}`: no `fn main()` entry point defined"
                        );
                        return ExitCode::FAILURE;
                    }
                    match eval_fn_with_io(&mir, "main", &[], DEFAULT_STEP_BUDGET) {
                        Ok((val, io_out)) => {
                            if !io_out.is_empty() {
                                let mut stdout = std::io::stdout().lock();
                                let _ = stdout.write_all(&io_out);
                                let _ = stdout.flush();
                            }
                            println!(
                                "mir oracle ({}/{} VCs proved): main() => {:?}",
                                summary.proved_vcs, summary.total_vcs, val
                            );
                            ExitCode::SUCCESS
                        }
                        Err(e) => {
                            eprintln!("error: {e}");
                            ExitCode::FAILURE
                        }
                    }
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        other => {
            eprintln!("error: unknown subcommand `{other}`");
            usage();
            ExitCode::FAILURE
        }
    }
}
