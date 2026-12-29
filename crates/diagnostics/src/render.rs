use crate::diagnostic::{Diagnostic, LabelStyle, Severity};
use crate::source_map::{SourceFile, SourceMap};
use crate::span::Span;

/// Maximum lines rendered verbatim in a single multi-line snippet before eliding
/// middle lines with `...`.
const MAX_MULTILINE_LINES: usize = 8;

/// ANSI color escape codes.
mod ansi {
    pub const RESET: &str = "\x1b[0m";
    pub const BOLD: &str = "\x1b[1m";
    pub const RED: &str = "\x1b[31m";
    pub const YELLOW: &str = "\x1b[33m";
    pub const BLUE: &str = "\x1b[34m";
    pub const CYAN: &str = "\x1b[36m";
}

/// Controls whether ANSI color codes are emitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColorMode {
    Always,
    Never,
    Auto,
}

impl ColorMode {
    /// Resolve to a concrete yes/no based on `NO_COLOR` and TTY detection.
    fn use_color(self) -> bool {
        match self {
            ColorMode::Always => true,
            ColorMode::Never => false,
            ColorMode::Auto => std::env::var_os("NO_COLOR").is_none() && atty_stderr(),
        }
    }
}

/// Check if stderr is a TTY (without external crate dependencies).
pub fn atty_stderr() -> bool {
    #[cfg(unix)]
    {
        unsafe extern "C" {
            fn isatty(fd: std::ffi::c_int) -> std::ffi::c_int;
        }
        // SAFETY: `isatty(2)` only queries file descriptor 2 (stderr).
        unsafe { isatty(2) != 0 }
    }
    #[cfg(not(unix))]
    {
        false
    }
}

/// Renders diagnostics with rustc-style multi-file source snippets and optional ANSI colors.
pub struct DiagnosticRenderer<'a> {
    source_map: &'a SourceMap,
    color: bool,
}

impl<'a> DiagnosticRenderer<'a> {
    pub fn new(source_map: &'a SourceMap, color_mode: ColorMode) -> Self {
        Self {
            source_map,
            color: color_mode.use_color(),
        }
    }

    /// Access the backing [`SourceMap`].
    pub fn source_map(&self) -> &'a SourceMap {
        self.source_map
    }

    /// Render a single diagnostic into a newly allocated `String`.
    pub fn render(&self, diag: &Diagnostic) -> String {
        let mut out = String::new();
        self.render_to(&mut out, diag);
        out
    }

    /// Render a slice of diagnostics separated by blank lines.
    pub fn render_all(&self, diags: &[Diagnostic]) -> String {
        let mut out = String::new();
        for (i, diag) in diags.iter().enumerate() {
            if i > 0 {
                out.push('\n');
            }
            self.render_to(&mut out, diag);
        }
        out
    }

    /// Render a compact single-line summary (`file:line:col: error[E0001]: msg`).
    pub fn render_short(&self, diag: &Diagnostic) -> String {
        let mut out = String::new();
        if let Some(span) = diag.primary_span
            && let Some(resolved) = self.source_map.lookup_span(span)
        {
            out.push_str(resolved.file_name);
            out.push(':');
            out.push_str(&resolved.start.to_string());
            out.push_str(": ");
        }
        out.push_str(&diag.severity.to_string());
        if let Some(code) = &diag.code {
            out.push('[');
            out.push_str(code);
            out.push(']');
        }
        out.push_str(": ");
        out.push_str(&diag.message);
        out
    }

    /// Render a diagnostic, appending to `out`.
    pub fn render_to(&self, out: &mut String, diag: &Diagnostic) {
        let margin_width = self.margin_width(diag);

        // Header: error[E0001]: message
        self.write_header(out, diag);

        let primary_file = diag
            .primary_span
            .filter(|s| !s.is_synthetic())
            .and_then(|s| self.source_map.get(s.file));

        let mut wrote_snippet = false;

        if let (Some(span), Some(file)) = (diag.primary_span, primary_file) {
            let start = file.line_col(span.start);
            self.write_location(out, "-->", file.name(), start.line, start.col, margin_width);
            self.write_margin(out, None, margin_width);
            out.push('\n');

            self.write_span_snippet(
                out,
                file,
                span,
                diag.primary_label.as_deref(),
                LabelStyle::Primary,
                diag.severity,
                margin_width,
            );
            wrote_snippet = true;
        }

        // Additional labels (including labels located in other files).
        let mut last_file_id = primary_file.map(SourceFile::id);
        for label in &diag.labels {
            let Some(file) = self.source_map.get(label.span.file) else {
                continue;
            };

            if last_file_id != Some(file.id()) {
                let start = file.line_col(label.span.start);
                let arrow = if wrote_snippet { ":::" } else { "-->" };
                self.write_location(out, arrow, file.name(), start.line, start.col, margin_width);
                last_file_id = Some(file.id());
            }

            self.write_margin(out, None, margin_width);
            out.push('\n');

            let label_severity = match label.style {
                LabelStyle::Primary => diag.severity,
                LabelStyle::Secondary => Severity::Note,
            };
            self.write_span_snippet(
                out,
                file,
                label.span,
                Some(&label.message),
                label.style,
                label_severity,
                margin_width,
            );
            wrote_snippet = true;
        }

        if wrote_snippet {
            self.write_margin(out, None, margin_width);
            out.push('\n');
        }

        // Notes
        for note in &diag.notes {
            self.write_footer_line(out, "note", note, margin_width);
        }

        // Suggestions
        for suggestion in &diag.suggestions {
            if suggestion.replacement.is_empty() {
                self.write_footer_line(out, "help", &suggestion.message, margin_width);
            } else {
                let text = format!("{}: `{}`", suggestion.message, suggestion.replacement);
                self.write_footer_line(out, "help", &text, margin_width);
            }
        }
    }

    fn write_header(&self, out: &mut String, diag: &Diagnostic) {
        let (color, reset, bold) = if self.color {
            (self.severity_color(diag.severity), ansi::RESET, ansi::BOLD)
        } else {
            ("", "", "")
        };

        out.push_str(bold);
        out.push_str(color);
        out.push_str(&diag.severity.to_string());
        if let Some(code) = &diag.code {
            out.push('[');
            out.push_str(code);
            out.push(']');
        }
        out.push_str(": ");
        out.push_str(reset);
        out.push_str(bold);
        out.push_str(&diag.message);
        out.push_str(reset);
        out.push('\n');
    }

    fn write_location(
        &self,
        out: &mut String,
        arrow: &str,
        file_name: &str,
        line: usize,
        col: usize,
        margin_width: usize,
    ) {
        let (blue, reset) = if self.color {
            (ansi::BLUE, ansi::RESET)
        } else {
            ("", "")
        };

        for _ in 0..margin_width {
            out.push(' ');
        }
        out.push_str(blue);
        out.push(' ');
        out.push_str(arrow);
        out.push(' ');
        out.push_str(reset);
        out.push_str(file_name);
        out.push(':');
        out.push_str(&line.to_string());
        out.push(':');
        out.push_str(&col.to_string());
        out.push('\n');
    }

    fn write_margin(&self, out: &mut String, line_num: Option<usize>, margin_width: usize) {
        let (blue, reset) = if self.color {
            (ansi::BLUE, ansi::RESET)
        } else {
            ("", "")
        };

        out.push_str(blue);
        match line_num {
            Some(n) => {
                let s = n.to_string();
                for _ in 0..margin_width.saturating_sub(s.len()) {
                    out.push(' ');
                }
                out.push_str(&s);
                out.push_str(" | ");
            }
            None => {
                for _ in 0..margin_width {
                    out.push(' ');
                }
                out.push_str(" | ");
            }
        }
        out.push_str(reset);
    }

    #[allow(clippy::too_many_arguments)]
    fn write_span_snippet(
        &self,
        out: &mut String,
        file: &SourceFile,
        span: Span,
        label_msg: Option<&str>,
        style: LabelStyle,
        severity: Severity,
        margin_width: usize,
    ) {
        let start = file.line_col(span.start);
        let end = file.line_col(span.end);

        let underline_char = match style {
            LabelStyle::Primary => '^',
            LabelStyle::Secondary => '-',
        };

        let (color, reset, bold) = if self.color {
            (self.severity_color(severity), ansi::RESET, ansi::BOLD)
        } else {
            ("", "", "")
        };

        if start.line == end.line {
            let line = file.line_str(start.line).unwrap_or("");
            self.write_margin(out, Some(start.line), margin_width);
            out.push_str(line);
            out.push('\n');

            self.write_margin(out, None, margin_width);
            let col_start = start.col.saturating_sub(1);
            let span_len = end.col.saturating_sub(start.col).max(1);

            write_aligned_padding(out, line, col_start);
            out.push_str(bold);
            out.push_str(color);
            for _ in 0..span_len {
                out.push(underline_char);
            }
            if let Some(msg) = label_msg {
                out.push(' ');
                out.push_str(msg);
            }
            out.push_str(reset);
            out.push('\n');
        } else {
            let total_lines = end.line - start.line + 1;
            let elide = total_lines > MAX_MULTILINE_LINES;

            for line_num in start.line..=end.line {
                if elide && line_num > start.line + 1 && line_num < end.line - 1 {
                    if line_num == start.line + 2 {
                        let (blue, reset) = if self.color {
                            (ansi::BLUE, ansi::RESET)
                        } else {
                            ("", "")
                        };
                        out.push_str(blue);
                        out.push_str("...");
                        out.push_str(reset);
                        out.push('\n');
                    }
                    continue;
                }

                let line = file.line_str(line_num).unwrap_or("");
                self.write_margin(out, Some(line_num), margin_width);
                out.push_str(line);
                out.push('\n');

                if line_num == start.line {
                    self.write_margin(out, None, margin_width);
                    let col_start = start.col.saturating_sub(1);
                    let line_chars = line.chars().count();
                    let underline_len = line_chars.saturating_sub(col_start).max(1);

                    write_aligned_padding(out, line, col_start);
                    out.push_str(bold);
                    out.push_str(color);
                    for _ in 0..underline_len {
                        out.push(underline_char);
                    }
                    out.push_str(reset);
                    out.push('\n');
                } else if line_num == end.line {
                    self.write_margin(out, None, margin_width);
                    let underline_len = if end.col > 1 { end.col - 1 } else { 1 };
                    out.push_str(bold);
                    out.push_str(color);
                    for _ in 0..underline_len {
                        out.push(underline_char);
                    }
                    if let Some(msg) = label_msg {
                        out.push(' ');
                        out.push_str(msg);
                    }
                    out.push_str(reset);
                    out.push('\n');
                }
            }
        }
    }

    fn write_footer_line(&self, out: &mut String, kind: &str, message: &str, margin_width: usize) {
        let (color, reset, bold) = if self.color {
            let c = match kind {
                "note" => ansi::BLUE,
                "help" => ansi::CYAN,
                _ => "",
            };
            (c, ansi::RESET, ansi::BOLD)
        } else {
            ("", "", "")
        };

        for _ in 0..margin_width {
            out.push(' ');
        }
        out.push_str(" = ");
        out.push_str(bold);
        out.push_str(color);
        out.push_str(kind);
        out.push_str(": ");
        out.push_str(reset);
        out.push_str(message);
        out.push('\n');
    }

    fn severity_color(&self, severity: Severity) -> &'static str {
        match severity {
            Severity::Error => ansi::RED,
            Severity::Warning => ansi::YELLOW,
            Severity::Note => ansi::BLUE,
            Severity::Help => ansi::CYAN,
        }
    }

    /// Calculate gutter width (enough digits for the largest line number displayed).
    fn margin_width(&self, diag: &Diagnostic) -> usize {
        let mut max_line = 1usize;

        if let Some(span) = diag.primary_span
            && let Some(file) = self.source_map.get(span.file)
        {
            max_line = max_line.max(file.line_col(span.end).line);
        }
        for label in &diag.labels {
            if let Some(file) = self.source_map.get(label.span.file) {
                max_line = max_line.max(file.line_col(label.span.end).line);
            }
        }

        max_line.to_string().len()
    }
}

/// Emit horizontal padding matching `col_start` Unicode chars of `line`,
/// preserving `\t` characters so carets align properly on tabbed lines.
fn write_aligned_padding(out: &mut String, line: &str, col_start: usize) {
    let mut chars = line.chars();
    for _ in 0..col_start {
        match chars.next() {
            Some('\t') => out.push('\t'),
            _ => out.push(' '),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::Span;

    fn render_plain(sm: &SourceMap, diag: &Diagnostic) -> String {
        DiagnosticRenderer::new(sm, ColorMode::Never).render(diag)
    }

    #[test]
    fn single_line_error_with_primary_label() {
        let mut sm = SourceMap::new();
        let f = sm.add_file("main.sgl", "let x = 1 ++ 2");
        let diag = Diagnostic::error("unexpected operator", Span::new(f, 10, 12))
            .with_code("E0001")
            .with_primary_label("unknown binary operator `++`");

        let output = render_plain(&sm, &diag);
        assert!(output.contains("error[E0001]: unexpected operator"));
        assert!(output.contains("--> main.sgl:1:11"));
        assert!(output.contains("let x = 1 ++ 2"));
        assert!(output.contains("          ^^ unknown binary operator `++`"));
    }

    #[test]
    fn unicode_caret_alignment() {
        let mut sm = SourceMap::new();
        let src = "theorem id : ∀ x : ℕ, x = y";
        let f = sm.add_file("proof.sgl", src);
        let y_pos = src.rfind('y').unwrap() as u32;
        let diag = Diagnostic::error("unknown identifier `y`", Span::new(f, y_pos, y_pos + 1));

        let output = render_plain(&sm, &diag);
        let lines: Vec<&str> = output.lines().collect();
        let src_line = lines.iter().find(|l| l.contains("theorem id")).unwrap();
        let caret_line = lines.iter().find(|l| l.contains('^')).unwrap();

        let y_char_col = src_line.chars().position(|c| c == 'y').unwrap();
        let caret_char_col = caret_line.chars().position(|c| c == '^').unwrap();
        assert_eq!(y_char_col, caret_char_col);
    }

    #[test]
    fn multi_file_cross_reference_rendering() {
        let mut sm = SourceMap::new();
        let f_def = sm.add_file("math.sgl", "fn sealed_get(n: usize) -> usize { n }");
        let f_use = sm.add_file("main.sgl", "let r = sealed_get(true);");

        let arg_start = "let r = sealed_get(".len() as u32;
        let def_start = "fn sealed_get(".len() as u32;

        let diag = Diagnostic::error("type mismatch", Span::new(f_use, arg_start, arg_start + 4))
            .with_code("E0100")
            .with_primary_label("expected `usize`, found `bool`")
            .with_label(
                Span::new(f_def, def_start, def_start + 8),
                "parameter declared here",
            )
            .with_note("implicit bool-to-usize coercion is forbidden")
            .with_suggestion(
                Span::new(f_use, arg_start, arg_start + 4),
                "1usize",
                "pass an explicit `usize`",
            );

        let output = render_plain(&sm, &diag);
        assert!(output.contains("--> main.sgl:1:20"));
        assert!(output.contains("^^^^ expected `usize`, found `bool`"));
        assert!(output.contains("::: math.sgl:1:15"));
        assert!(output.contains("-------- parameter declared here"));
        assert!(output.contains("= note: implicit bool-to-usize coercion is forbidden"));
        assert!(output.contains("= help: pass an explicit `usize`: `1usize`"));
    }

    #[test]
    fn multiline_span_and_elision() {
        let mut sm = SourceMap::new();
        let src = (1..=12)
            .map(|i| format!("line_{i}()"))
            .collect::<Vec<_>>()
            .join("\n");
        let f = sm.add_file("long.sgl", &src);
        let diag = Diagnostic::error("block too long", Span::new(f, 0, src.len() as u32));

        let output = render_plain(&sm, &diag);
        assert!(output.contains("..."));
        assert!(output.contains("line_1()"));
        assert!(output.contains("line_12()"));
    }

    #[test]
    fn point_span_and_eof_rendering() {
        let mut sm = SourceMap::new();
        let src = "let x = ";
        let f = sm.add_file("eof.sgl", src);
        let diag = Diagnostic::error("expected expression", Span::point(f, src.len() as u32));

        let output = render_plain(&sm, &diag);
        let caret_line = output.lines().find(|l| l.contains('^')).unwrap();
        assert_eq!(caret_line.matches('^').count(), 1);
    }

    #[test]
    fn global_error_without_span_and_short_format() {
        let mut sm = SourceMap::new();
        let f = sm.add_file("a.sgl", "fn f() {}");
        let global = Diagnostic::global_error("no input files provided").with_code("E0000");

        let renderer = DiagnosticRenderer::new(&sm, ColorMode::Never);
        assert_eq!(
            renderer.render(&global),
            "error[E0000]: no input files provided\n"
        );
        assert_eq!(
            renderer.render_short(&global),
            "error[E0000]: no input files provided"
        );

        let anchored = Diagnostic::warning("empty body", Span::new(f, 7, 9)).with_code("W0001");
        assert_eq!(
            renderer.render_short(&anchored),
            "a.sgl:1:8: warning[W0001]: empty body"
        );
    }

    #[test]
    fn ansi_color_output_emits_escape_codes() {
        let mut sm = SourceMap::new();
        let f = sm.add_file("c.sgl", "x");
        let diag = Diagnostic::error("boom", Span::new(f, 0, 1));
        let output = DiagnosticRenderer::new(&sm, ColorMode::Always).render(&diag);
        assert!(output.contains("\x1b[31m"));
        assert!(output.contains("\x1b[0m"));
    }
}
