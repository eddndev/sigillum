//! Bare-metal LLVM IR emitter and Clang AOT backend for Sigillum v0.

pub mod aot;
pub mod llvm;

pub use aot::{AotOptions, compile_aot, compile_aot_with_options};
pub use llvm::{TargetSpec, emit_llvm_ir, emit_llvm_ir_for_target, host_target_spec};
