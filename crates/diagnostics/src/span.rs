use std::ops::Range;

/// Compact identifier for a source file registered in a [`crate::SourceMap`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FileId(pub u32);

impl FileId {
    /// Sentinel file ID for compiler-synthesized spans without a backing file.
    pub const SYNTHETIC: Self = Self(u32::MAX);

    /// Returns `true` if this file ID is the synthetic sentinel.
    #[inline]
    pub const fn is_synthetic(self) -> bool {
        self.0 == Self::SYNTHETIC.0
    }

    /// Returns the underlying `usize` index for indexing into a [`crate::SourceMap`].
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Compact byte-offset span within a single source file (12 bytes, `Copy`).
///
/// Line and column numbers are computed lazily through [`crate::SourceMap`],
/// keeping AST nodes small and cache-friendly.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    /// Create a span covering `[start, end)` in `file`.
    ///
    /// If `start > end`, the bounds are clamped so `end = start`.
    #[inline]
    pub const fn new(file: FileId, start: u32, end: u32) -> Self {
        let end = if end < start { start } else { end };
        Self { file, start, end }
    }

    /// Create a zero-width point span at `offset` in `file`.
    #[inline]
    pub const fn point(file: FileId, offset: u32) -> Self {
        Self {
            file,
            start: offset,
            end: offset,
        }
    }

    /// Create a synthetic span not associated with any source file.
    #[inline]
    pub const fn synthetic() -> Self {
        Self {
            file: FileId::SYNTHETIC,
            start: 0,
            end: 0,
        }
    }

    /// Returns `true` if this span is compiler-synthesized.
    #[inline]
    pub const fn is_synthetic(self) -> bool {
        self.file.is_synthetic()
    }

    /// Returns `true` if `start == end`.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.start == self.end
    }

    /// Byte length of the span.
    #[inline]
    pub const fn len(self) -> u32 {
        self.end - self.start
    }

    /// Convert to a `Range<usize>` suitable for slicing a source string.
    #[inline]
    pub const fn range(self) -> Range<usize> {
        (self.start as usize)..(self.end as usize)
    }

    /// Create a span covering from the start of `start` to the end of `end`.
    ///
    /// If either span is synthetic or they belong to different files, returns
    /// the non-synthetic span (preferring `start`).
    #[inline]
    pub const fn from_to(start: Span, end: Span) -> Self {
        if start.is_synthetic() {
            return end;
        }
        if end.is_synthetic() || start.file.0 != end.file.0 {
            return start;
        }
        let s = if start.start <= end.start {
            start.start
        } else {
            end.start
        };
        let e = if end.end >= start.end {
            end.end
        } else {
            start.end
        };
        Self {
            file: start.file,
            start: s,
            end: e,
        }
    }

    /// Merge two spans in the same file into the minimal enclosing span.
    #[inline]
    pub const fn merge(self, other: Span) -> Span {
        Self::from_to(self, other)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn span_is_compact_and_copy() {
        assert_eq!(std::mem::size_of::<FileId>(), 4);
        assert_eq!(std::mem::size_of::<Span>(), 12);

        let f = FileId(0);
        let s = Span::new(f, 4, 10);
        let copy = s;
        assert_eq!(s, copy);
        assert_eq!(s.len(), 6);
        assert_eq!(s.range(), 4..10);
        assert!(!s.is_empty());
        assert!(!s.is_synthetic());
    }

    #[test]
    fn span_from_to_and_merge() {
        let f = FileId(1);
        let a = Span::new(f, 2, 5);
        let b = Span::new(f, 8, 12);
        assert_eq!(Span::from_to(a, b), Span::new(f, 2, 12));
        assert_eq!(b.merge(a), Span::new(f, 2, 12));

        let syn = Span::synthetic();
        assert!(syn.is_synthetic());
        assert_eq!(Span::from_to(syn, b), b);
        assert_eq!(Span::from_to(a, syn), a);
    }

    #[test]
    fn inverted_span_clamps_end() {
        let s = Span::new(FileId(0), 10, 4);
        assert_eq!(s.start, 10);
        assert_eq!(s.end, 10);
        assert!(s.is_empty());
    }
}
