//! Zero-dependency diagnostic infrastructure for Sigillum.
//!
//! Provides compact source spans ([`FileId`], [`Span`]), lazy line/column lookup
//! across multiple files ([`SourceMap`], [`SourceFile`], [`LineCol`]), structured
//! diagnostics ([`Diagnostic`], [`DiagnosticBag`], [`Label`], [`Suggestion`]),
//! and a rustc-style renderer ([`DiagnosticRenderer`]) with optional ANSI colors.

pub mod diagnostic;
pub mod error;
pub mod render;
pub mod source_map;
pub mod span;

pub use diagnostic::{Diagnostic, DiagnosticBag, Label, LabelStyle, Severity, Suggestion};
pub use error::ParseError;
pub use render::{ColorMode, DiagnosticRenderer, atty_stderr};
pub use source_map::{LineCol, ResolvedSpan, SourceFile, SourceMap, SourceProvider};
pub use span::{FileId, Span};
