use std::fmt;

use crate::diagnostic::Diagnostic;
use crate::span::Span;

/// Parse error carrying a full source [`Span`] and optional error code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub message: String,
    pub span: Span,
    pub code: Option<String>,
}

impl ParseError {
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            message: message.into(),
            span,
            code: None,
        }
    }

    pub fn with_code(message: impl Into<String>, code: impl Into<String>, span: Span) -> Self {
        Self {
            message: message.into(),
            span,
            code: Some(code.into()),
        }
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "parse error ({}..{}): {}",
            self.span.start, self.span.end, self.message
        )
    }
}

impl std::error::Error for ParseError {}

impl From<ParseError> for Diagnostic {
    fn from(err: ParseError) -> Self {
        let diag = Diagnostic::error(err.message, err.span);
        match err.code {
            Some(code) => diag.with_code(code),
            None => diag,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::FileId;

    #[test]
    fn parse_error_preserves_full_span_and_code() {
        let span = Span::new(FileId(0), 12, 18);
        let err = ParseError::with_code("unexpected token", "E0002", span);
        let diag: Diagnostic = err.into();

        assert_eq!(diag.primary_span, Some(span));
        assert_eq!(diag.code.as_deref(), Some("E0002"));
        assert_eq!(diag.message, "unexpected token");
    }
}
