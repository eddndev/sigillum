//! Zero-dependency diagnostic infrastructure for Sigillum.
//!
//! Provides compact source spans ([`FileId`], [`Span`]) and lazy line/column
//! lookup across multiple files ([`SourceMap`], [`SourceFile`], [`LineCol`]).

pub mod source_map;
pub mod span;

pub use source_map::{LineCol, ResolvedSpan, SourceFile, SourceMap};
pub use span::{FileId, Span};
