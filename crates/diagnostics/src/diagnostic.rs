use std::fmt;

use crate::span::Span;

/// Severity level for a diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    Help,
    Note,
    Warning,
    Error,
}

impl fmt::Display for Severity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Severity::Error => write!(f, "error"),
            Severity::Warning => write!(f, "warning"),
            Severity::Note => write!(f, "note"),
            Severity::Help => write!(f, "help"),
        }
    }
}

/// Visual emphasis of a diagnostic label.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LabelStyle {
    /// Primary offending span (underlined with `^^^`).
    Primary,
    /// Secondary/contextual span (underlined with `---`).
    Secondary,
}

/// A labeled span attached to a diagnostic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub span: Span,
    pub message: String,
    pub style: LabelStyle,
}

impl Label {
    pub fn primary(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
            style: LabelStyle::Primary,
        }
    }

    pub fn secondary(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
            style: LabelStyle::Secondary,
        }
    }
}

/// A suggested code replacement attached to a diagnostic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Suggestion {
    pub span: Span,
    pub replacement: String,
    pub message: String,
}

/// A unified diagnostic produced by any compilation or verification phase.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: Severity,
    pub message: String,
    pub code: Option<String>,
    pub primary_span: Option<Span>,
    pub primary_label: Option<String>,
    pub labels: Vec<Label>,
    pub suggestions: Vec<Suggestion>,
    pub notes: Vec<String>,
}

impl Diagnostic {
    /// Create an error diagnostic anchored at `span`.
    pub fn error(message: impl Into<String>, span: Span) -> Self {
        Self::new(Severity::Error, message, Some(span))
    }

    /// Create a warning diagnostic anchored at `span`.
    pub fn warning(message: impl Into<String>, span: Span) -> Self {
        Self::new(Severity::Warning, message, Some(span))
    }

    /// Create a note diagnostic anchored at `span`.
    pub fn note(message: impl Into<String>, span: Span) -> Self {
        Self::new(Severity::Note, message, Some(span))
    }

    /// Create a help diagnostic anchored at `span`.
    pub fn help(message: impl Into<String>, span: Span) -> Self {
        Self::new(Severity::Help, message, Some(span))
    }

    /// Create a global error diagnostic with no source span (e.g. CLI or linker error).
    pub fn global_error(message: impl Into<String>) -> Self {
        Self::new(Severity::Error, message, None)
    }

    /// Create a global warning diagnostic with no source span.
    pub fn global_warning(message: impl Into<String>) -> Self {
        Self::new(Severity::Warning, message, None)
    }

    fn new(severity: Severity, message: impl Into<String>, primary_span: Option<Span>) -> Self {
        Self {
            severity,
            message: message.into(),
            code: None,
            primary_span,
            primary_label: None,
            labels: Vec::new(),
            suggestions: Vec::new(),
            notes: Vec::new(),
        }
    }

    /// Attach a diagnostic code (e.g. `"E0001"`, `"P0012"`).
    pub fn with_code(mut self, code: impl Into<String>) -> Self {
        self.code = Some(code.into());
        self
    }

    /// Attach an inline message directly beside the primary underline (`^^^ msg`).
    pub fn with_primary_label(mut self, message: impl Into<String>) -> Self {
        self.primary_label = Some(message.into());
        self
    }

    /// Attach a secondary contextual label (`--- msg`) pointing to a related span.
    pub fn with_label(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label::secondary(span, message));
        self
    }

    /// Attach a label with an explicit [`LabelStyle`].
    pub fn with_styled_label(
        mut self,
        span: Span,
        message: impl Into<String>,
        style: LabelStyle,
    ) -> Self {
        self.labels.push(Label {
            span,
            message: message.into(),
            style,
        });
        self
    }

    /// Attach a suggested code replacement.
    pub fn with_suggestion(
        mut self,
        span: Span,
        replacement: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        self.suggestions.push(Suggestion {
            span,
            replacement: replacement.into(),
            message: message.into(),
        });
        self
    }

    /// Attach a footer note.
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Returns `true` if this diagnostic has [`Severity::Error`].
    #[inline]
    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.severity)?;
        if let Some(code) = &self.code {
            write!(f, "[{code}]")?;
        }
        write!(f, ": {}", self.message)?;
        if let Some(label) = &self.primary_label {
            write!(f, " ({label})")?;
        }
        for note in &self.notes {
            write!(f, "\n  = note: {note}")?;
        }
        for suggestion in &self.suggestions {
            if suggestion.replacement.is_empty() {
                write!(f, "\n  = help: {}", suggestion.message)?;
            } else {
                write!(
                    f,
                    "\n  = help: {}: `{}`",
                    suggestion.message, suggestion.replacement
                )?;
            }
        }
        Ok(())
    }
}

/// Accumulator for diagnostics across compilation phases.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DiagnosticBag {
    items: Vec<Diagnostic>,
}

impl DiagnosticBag {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, diag: Diagnostic) {
        self.items.push(diag);
    }

    pub fn extend(&mut self, diags: impl IntoIterator<Item = Diagnostic>) {
        self.items.extend(diags);
    }

    pub fn has_errors(&self) -> bool {
        self.items.iter().any(Diagnostic::is_error)
    }

    pub fn error_count(&self) -> usize {
        self.items.iter().filter(|d| d.is_error()).count()
    }

    pub fn warning_count(&self) -> usize {
        self.items
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count()
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn as_slice(&self) -> &[Diagnostic] {
        &self.items
    }

    pub fn iter(&self) -> std::slice::Iter<'_, Diagnostic> {
        self.items.iter()
    }

    pub fn into_vec(self) -> Vec<Diagnostic> {
        self.items
    }
}

impl IntoIterator for DiagnosticBag {
    type Item = Diagnostic;
    type IntoIter = std::vec::IntoIter<Diagnostic>;

    fn into_iter(self) -> Self::IntoIter {
        self.items.into_iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::FileId;

    #[test]
    fn diagnostic_bag_tracks_counts() {
        let f = FileId(0);
        let mut bag = DiagnosticBag::new();
        assert!(bag.is_empty());
        assert!(!bag.has_errors());

        bag.push(Diagnostic::warning(
            "unused proof witness",
            Span::new(f, 0, 1),
        ));
        assert!(!bag.has_errors());
        assert_eq!(bag.warning_count(), 1);
        assert_eq!(bag.error_count(), 0);

        bag.push(
            Diagnostic::error("cannot prove termination", Span::new(f, 2, 5)).with_code("P0001"),
        );
        assert!(bag.has_errors());
        assert_eq!(bag.error_count(), 1);
        assert_eq!(bag.len(), 2);
    }
}
