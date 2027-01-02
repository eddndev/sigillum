//! Embedded verified `core` standard library sources (`core::{option, results, seqs}`).

pub const CORE_MOD_PATH: &str = "<core>/mod.sgl";
pub const CORE_MOD: &str = include_str!("../stdlib/core/mod.sgl");

pub const CORE_OPTION_PATH: &str = "<core>/option.sgl";
pub const CORE_OPTION: &str = include_str!("../stdlib/core/option.sgl");

pub const CORE_ORD_PATH: &str = "<core>/ord.sgl";
pub const CORE_ORD: &str = include_str!("../stdlib/core/ord.sgl");

pub const CORE_RESULTS_PATH: &str = "<core>/results.sgl";
pub const CORE_RESULTS: &str = include_str!("../stdlib/core/results.sgl");

pub const CORE_SEQS_PATH: &str = "<core>/seqs.sgl";
pub const CORE_SEQS: &str = include_str!("../stdlib/core/seqs.sgl");

/// Look up an embedded `core` submodule by name, returning `(virtual_path, source)`.
pub fn core_submodule_source(name: &str) -> Option<(&'static str, &'static str)> {
    match name {
        "option" => Some((CORE_OPTION_PATH, CORE_OPTION)),
        "ord" => Some((CORE_ORD_PATH, CORE_ORD)),
        "results" => Some((CORE_RESULTS_PATH, CORE_RESULTS)),
        "seqs" => Some((CORE_SEQS_PATH, CORE_SEQS)),
        _ => None,
    }
}
