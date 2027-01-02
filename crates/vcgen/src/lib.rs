//! Verification Condition Generator and live Lean 4 proof discharger for Sigillum v0.

pub mod emit;
pub mod lean;

pub use emit::{LeanDecl, Vc, VcKind, generate_vcs};
pub use lean::{DischargeSummary, RenderedLeanModule, discharge_with_lean, render_lean_module};
