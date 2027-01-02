use std::fmt;
use std::path::Path;

use crate::span::{FileId, Span};

/// 1-based line and Unicode scalar column position within a source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LineCol {
    /// 1-based line number.
    pub line: usize,
    /// 1-based column number measured in Unicode scalar values (`char`s).
    pub col: usize,
}

impl fmt::Display for LineCol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// A resolved source span with file name and 1-based start/end line and column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResolvedSpan<'a> {
    pub file_name: &'a str,
    pub start: LineCol,
    pub end: LineCol,
}

impl fmt::Display for ResolvedSpan<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.file_name, self.start)?;
        if self.end != self.start {
            write!(f, "-{}", self.end)?;
        }
        Ok(())
    }
}

/// A single source file stored in a [`SourceMap`] with a precomputed line index.
#[derive(Clone, Debug)]
pub struct SourceFile {
    id: FileId,
    name: String,
    source: String,
    line_starts: Vec<u32>,
}

impl SourceFile {
    fn new(id: FileId, name: String, source: String) -> Self {
        let mut line_starts = vec![0u32];
        for (idx, byte) in source.bytes().enumerate() {
            if byte == b'\n' {
                let next = u32::try_from(idx + 1).expect("source file exceeds 4 GiB");
                line_starts.push(next);
            }
        }
        Self {
            id,
            name,
            source,
            line_starts,
        }
    }

    #[inline]
    pub fn id(&self) -> FileId {
        self.id
    }

    #[inline]
    pub fn name(&self) -> &str {
        &self.name
    }

    #[inline]
    pub fn source(&self) -> &str {
        &self.source
    }

    /// Total number of logical lines in the file (at least 1).
    #[inline]
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    /// Clamp a byte offset to the nearest valid UTF-8 char boundary <= `offset`.
    fn clamp_char_boundary(&self, byte_offset: u32) -> usize {
        let mut offset = (byte_offset as usize).min(self.source.len());
        while offset > 0 && !self.source.is_char_boundary(offset) {
            offset -= 1;
        }
        offset
    }

    /// Compute the 1-based [`LineCol`] for a byte offset in `O(log L)` time.
    ///
    /// Out-of-bounds or mid-codepoint offsets are clamped safely and never panic.
    pub fn line_col(&self, byte_offset: u32) -> LineCol {
        let offset = self.clamp_char_boundary(byte_offset);
        let line_idx = self
            .line_starts
            .partition_point(|&start| (start as usize) <= offset)
            .saturating_sub(1);
        let line_start = self.line_starts[line_idx] as usize;
        let col = self.source[line_start..offset].chars().count() + 1;
        LineCol {
            line: line_idx + 1,
            col,
        }
    }

    /// Return the text of a 1-based line without trailing `\n` or `\r\n`.
    pub fn line_str(&self, line_1based: usize) -> Option<&str> {
        if line_1based == 0 || line_1based > self.line_starts.len() {
            return None;
        }
        let idx = line_1based - 1;
        let start = self.line_starts[idx] as usize;
        let end = self
            .line_starts
            .get(idx + 1)
            .map(|&b| b as usize)
            .unwrap_or(self.source.len());
        let raw = &self.source[start..end];
        let trimmed = raw.strip_suffix('\n').unwrap_or(raw);
        Some(trimmed.strip_suffix('\r').unwrap_or(trimmed))
    }

    /// Return the source slice covered by `span`, safely clamped to UTF-8 boundaries.
    pub fn slice(&self, span: Span) -> &str {
        let start = self.clamp_char_boundary(span.start);
        let end = self.clamp_char_boundary(span.end).max(start);
        &self.source[start..end]
    }
}

/// Registry of all source files participating in a compilation session.
#[derive(Clone, Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register a source buffer under `name` and return its [`FileId`].
    pub fn add_file(&mut self, name: impl Into<String>, source: impl Into<String>) -> FileId {
        let id = FileId(u32::try_from(self.files.len()).expect("too many source files"));
        assert!(
            !id.is_synthetic(),
            "source map exceeded maximum number of files"
        );
        self.files
            .push(SourceFile::new(id, name.into(), source.into()));
        id
    }

    /// Register a source buffer using a filesystem [`Path`].
    pub fn add_path(&mut self, path: &Path, source: impl Into<String>) -> FileId {
        self.add_file(path.display().to_string(), source)
    }

    /// Look up a [`SourceFile`] by its [`FileId`].
    pub fn get(&self, id: FileId) -> Option<&SourceFile> {
        if id.is_synthetic() {
            return None;
        }
        self.files.get(id.index())
    }

    /// Number of registered source files.
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// Returns `true` if no files have been added.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// Resolve a [`Span`] into its file name and 1-based start/end line and column.
    pub fn lookup_span(&self, span: Span) -> Option<ResolvedSpan<'_>> {
        let file = self.get(span.file)?;
        Some(ResolvedSpan {
            file_name: file.name(),
            start: file.line_col(span.start),
            end: file.line_col(span.end),
        })
    }

    /// Return the source text covered by `span`, if its file is registered.
    pub fn slice(&self, span: Span) -> Option<&str> {
        Some(self.get(span.file)?.slice(span))
    }
}

/// Read-only source text lookup by [`Span`], implemented for single buffers
/// (`str`, `String`) and multi-file [`SourceMap`] registries.
pub trait SourceProvider {
    fn slice_span(&self, span: Span) -> &str;
}

impl SourceProvider for str {
    #[inline]
    fn slice_span(&self, span: Span) -> &str {
        let mut start = (span.start as usize).min(self.len());
        while start > 0 && !self.is_char_boundary(start) {
            start -= 1;
        }
        let mut end = (span.end as usize).min(self.len());
        while end > 0 && !self.is_char_boundary(end) {
            end -= 1;
        }
        let end = end.max(start);
        &self[start..end]
    }
}

impl SourceProvider for String {
    #[inline]
    fn slice_span(&self, span: Span) -> &str {
        self.as_str().slice_span(span)
    }
}

impl SourceProvider for SourceMap {
    #[inline]
    fn slice_span(&self, span: Span) -> &str {
        self.slice(span).unwrap_or("")
    }
}

impl<T: SourceProvider + ?Sized> SourceProvider for &T {
    #[inline]
    fn slice_span(&self, span: Span) -> &str {
        (**self).slice_span(span)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ascii_and_crlf_line_lookup() {
        let mut sm = SourceMap::new();
        let f = sm.add_file("test.sgl", "fn main() {\r\n    let x = 1;\n}\n");
        let file = sm.get(f).unwrap();

        assert_eq!(file.line_str(1), Some("fn main() {"));
        assert_eq!(file.line_str(2), Some("    let x = 1;"));
        assert_eq!(file.line_str(3), Some("}"));
        assert_eq!(file.line_str(4), Some(""));
        assert_eq!(file.line_str(0), None);
        assert_eq!(file.line_str(5), None);

        assert_eq!(file.line_col(0), LineCol { line: 1, col: 1 });
        // 'l' in "let" is at byte 13 + 4 = 17
        assert_eq!(file.line_col(17), LineCol { line: 2, col: 5 });
    }

    #[test]
    fn unicode_columns_are_char_based() {
        let mut sm = SourceMap::new();
        // '∀' is 3 bytes, 'ℕ' is 3 bytes, '→' is 3 bytes
        let src = "∀ x : ℕ, x → x";
        let f = sm.add_file("proof.sgl", src);
        let file = sm.get(f).unwrap();

        let arrow_byte = src.find('→').unwrap() as u32;
        assert_eq!(file.line_col(arrow_byte), LineCol { line: 1, col: 12 });

        let span = Span::new(f, arrow_byte, arrow_byte + '→'.len_utf8() as u32);
        assert_eq!(sm.slice(span), Some("→"));
        let resolved = sm.lookup_span(span).unwrap();
        assert_eq!(resolved.start, LineCol { line: 1, col: 12 });
        assert_eq!(resolved.end, LineCol { line: 1, col: 13 });
        assert_eq!(resolved.to_string(), "proof.sgl:1:12-1:13");
    }

    #[test]
    fn out_of_bounds_and_mid_utf8_never_panic() {
        let mut sm = SourceMap::new();
        let f = sm.add_file("u.sgl", "∀");
        let file = sm.get(f).unwrap();
        // Mid-codepoint byte 1 clamps back to byte 0
        assert_eq!(file.line_col(1), LineCol { line: 1, col: 1 });
        // Past EOF clamps to end of file
        assert_eq!(file.line_col(999), LineCol { line: 1, col: 2 });
        assert_eq!(file.slice(Span::new(f, 1, 999)), "∀");
    }
}
