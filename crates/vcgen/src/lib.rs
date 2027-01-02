//! Verification Condition Generator and live Lean 4 proof discharger for Sigillum v0.

pub mod cache;
pub mod emit;
pub mod lean;

pub use emit::{LeanDecl, Vc, VcKind, generate_vcs};
pub use lean::{
    DischargeReport, DischargeSummary, RenderedLeanModule, UnitReport, UnitStatus, VerifyOptions,
    discharge_with_lean, discharge_with_lean_options, render_lean_module,
};
