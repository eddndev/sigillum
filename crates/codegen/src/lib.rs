//! Bare-metal LLVM IR emitter and Clang AOT backend for Sigillum v0.

pub mod aot;
pub mod llvm;

pub use aot::compile_aot;
pub use llvm::emit_llvm_ir;
