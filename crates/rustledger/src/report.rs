//! Error reporting with beautiful diagnostics.
//!
//! Uses miette for pretty-printed error messages with source context.
//! Respects TTY detection and `NO_COLOR` environment variable.

use miette::{
    GraphicalReportHandler, GraphicalTheme, LabeledSpan, MietteError, MietteSpanContents, Severity,
    SourceCode, SourceSpan, SpanContents,
};
use rustledger_loader::{LedgerError, SourceMap};
use rustledger_parser::ParseError;
use rustledger_plugin::{escape_untrusted_line, escape_untrusted_text};
use std::collections::HashMap;
use std::io::{IsTerminal, Write};
use std::path::Path;

/// Determine if colors should be used for output.
///
/// Returns `true` if:
/// - stdout is a TTY (terminal)
/// - `NO_COLOR` environment variable is not set
///
/// See <https://no-color.org/> for the `NO_COLOR` standard.
pub fn should_use_color() -> bool {
    if std::env::var_os("NO_COLOR").is_some() {
        return false;
    }
    std::io::stdout().is_terminal()
}

/// The most bytes of one source line a snippet shows. A longer line is shown
/// as a window of this many bytes around the span, with `…` marking each
/// side that was cut.
///
/// miette pads the caret line with `format!("{:width$}")`, and a width past
/// `u16::MAX` panics inside it ("Formatting argument out of range"), so an
/// error past column ~65,535 used to abort `check` with exit 101. It also
/// copies and measures every line it shows, so an unbounded line made each
/// diagnostic cost the length of its line: 16,000 errors on one 64 KB line
/// took 35 s. A bounded window fixes both: no column miette sees exceeds a
/// few thousand (four per byte at most, for tabs), and a diagnostic costs
/// the same however long its line is. Lines at or under the limit are shown
/// whole, byte for byte as before.
const SNIPPET_LINE_MAX: usize = 512;

/// How many bytes before the span a clipped line keeps, so the text leading
/// up to the error stays readable.
const SNIPPET_LEAD: usize = 128;

/// Marks the side of a clipped line that was cut.
const CLIP_MARK: &str = "…";

/// Context lines shown around a span: miette's default, set explicitly
/// because [`Snippet`] is cut to it.
const CONTEXT_LINES: usize = 1;

/// A named source file with an index of its line starts, so a snippet is
/// cut in time proportional to the snippet rather than to the file (#2604).
///
/// miette's own `SourceCode` for text (`<[u8] as SourceCode>::read_span`)
/// counts lines from byte 0 on every call, because the span it is given is a
/// byte offset and the snippet needs line numbers. One call per rendered
/// error makes `check` O(errors x file size): a 1,000-lot ledger whose
/// accounts were opened after its transactions drew 2,666 errors and spent
/// 96% of 9.75G instructions there, which read as a booking quadratic.
///
/// So miette never sees this file: each diagnostic gets its own [`Snippet`],
/// a copy of just the lines it shows, with any line longer than
/// [`SNIPPET_LINE_MAX`] cut down to a window around the span.
///
/// The source is shown ESCAPED: a control character in a ledger (a narration
/// carrying an ANSI sequence, from a shared or imported file) would otherwise
/// reach the terminal raw in the snippet (#2538). Escaping lengthens the
/// text, so a span into the file goes through [`Self::offset`] first.
#[derive(Debug)]
struct IndexedSource {
    name: String,
    /// The escaped source, and where each byte of the file landed in it.
    escaped: rustledger_plugin::EscapedSource<'static>,
    /// Byte offset of the start of every line: 0, then the offset just past
    /// each line terminator. Lines are split exactly as miette splits them
    /// (`\n`, `\r\n`, or a lone `\r`).
    line_starts: Vec<usize>,
}

impl IndexedSource {
    fn new(name: &str, source: &str) -> Self {
        let name = rustledger_plugin::escape_untrusted_line(name).into_owned();
        let escaped = rustledger_plugin::escape_untrusted_source(source).into_owned();
        let bytes = escaped.text.as_bytes();
        let mut line_starts = vec![0];
        let mut i = 0;
        while i < bytes.len() {
            match bytes[i] {
                b'\n' => line_starts.push(i + 1),
                b'\r' => {
                    // `\r\n` is one terminator, as in miette.
                    if bytes.get(i + 1) == Some(&b'\n') {
                        i += 1;
                    }
                    line_starts.push(i + 1);
                }
                _ => {}
            }
            i += 1;
        }
        Self {
            name,
            escaped,
            line_starts,
        }
    }

    /// The offset in the shown source of byte `offset` of the file.
    fn offset(&self, offset: usize) -> usize {
        self.escaped.offset(offset)
    }

    /// The line holding byte `offset` of the shown source. An offset past
    /// the end lands on the last line.
    fn line_of(&self, offset: usize) -> usize {
        self.line_starts
            .partition_point(|&start| start <= offset)
            .saturating_sub(1)
    }

    /// The snippet for a label over bytes `start..end` of the file, and the
    /// label placed in it.
    fn snippet(&self, start: usize, end: usize, text: impl Into<String>) -> (Snippet, LabeledSpan) {
        let start = self.offset(start);
        let end = self.offset(end).max(start);
        let snippet = self.snippet_around(start, end, CONTEXT_LINES);
        let local_start = snippet.local(start);
        let local_end = snippet.local(end).max(local_start);
        (
            snippet,
            LabeledSpan::at(local_start..local_end, text.into()),
        )
    }

    /// The lines around shown-source bytes `start..end`, with `context`
    /// lines of context on each side, long lines cut down.
    ///
    /// The window starts one line more than the context needs, and that
    /// line is load-bearing. miette computes the span's end as
    /// `(offset + len).saturating_sub(1)`, which clamps when a zero-length
    /// span sits at the very start of its input, so a window that began
    /// exactly at the span's line would see `"\n\n\n"`'s empty span at byte
    /// 1 as a different span than the whole file does. Starting a whole line
    /// earlier keeps the local offset at 1 or more, or the window at byte 0,
    /// where local and global agree. It ends one line past the context
    /// after, so miette stops reading at the same terminator it would stop
    /// at in the whole file. Both extra lines are dropped like any line
    /// outside the context. `snippet_read_matches_miettes_whole_file_read`
    /// pins that.
    fn snippet_around(&self, start: usize, end: usize, context: usize) -> Snippet {
        let text: &str = &self.escaped.text;
        let last = self.line_starts.len() - 1;
        let start_line = self.line_of(start);
        let end_line = self.line_of(end);
        let first_line = start_line.saturating_sub(context.saturating_add(1));
        let last_line = end_line.saturating_add(context).saturating_add(1).min(last);

        let mut shown = String::new();
        let mut lines = Vec::with_capacity(last_line - first_line + 1);
        for line in first_line..=last_line {
            let line_start = self.line_starts[line];
            let next = self
                .line_starts
                .get(line + 1)
                .copied()
                .unwrap_or(text.len());
            let content_end = if line == last {
                next
            } else if text[..next].ends_with("\r\n") {
                next - 2
            } else {
                next - 1
            };
            let (kept_start, kept_end) = if content_end - line_start <= SNIPPET_LINE_MAX {
                (line_start, content_end)
            } else {
                let clamp = |offset: usize| offset.clamp(line_start, content_end);
                let kept_start = if line == start_line {
                    clamp(start).saturating_sub(SNIPPET_LEAD)
                } else if line == end_line {
                    // Only the label's end is here: show what leads up to it.
                    clamp(end).saturating_sub(SNIPPET_LINE_MAX - SNIPPET_LEAD)
                } else {
                    line_start
                };
                let kept_start = floor_char_boundary(text, kept_start.max(line_start));
                let kept_end = floor_char_boundary(
                    text,
                    kept_start.saturating_add(SNIPPET_LINE_MAX).min(content_end),
                );
                (kept_start, kept_end)
            };
            let prefix = if kept_start > line_start {
                shown.push_str(CLIP_MARK);
                CLIP_MARK.len()
            } else {
                0
            };
            let at = shown.len();
            shown.push_str(&text[kept_start..kept_end]);
            let clipped_end = kept_end < content_end;
            if clipped_end {
                shown.push_str(CLIP_MARK);
            }
            shown.push_str(&text[content_end..next]);
            lines.push(SnippetLine {
                line_start,
                kept_start,
                kept_end,
                clipped_end,
                at,
                prefix,
            });
        }
        Snippet {
            name: self.name.clone(),
            text: shown,
            first_line,
            lines,
        }
    }
}

/// The largest char boundary of `text` at or before `offset`.
fn floor_char_boundary(text: &str, mut offset: usize) -> usize {
    offset = offset.min(text.len());
    while !text.is_char_boundary(offset) {
        offset -= 1;
    }
    offset
}

/// One line of a [`Snippet`]: which bytes of the shown source it keeps, and
/// where they landed in the snippet.
#[derive(Debug)]
struct SnippetLine {
    /// Where the line starts in the shown source.
    line_start: usize,
    /// The bytes of the line kept, in the shown source.
    kept_start: usize,
    kept_end: usize,
    /// Whether the line was cut after `kept_end`.
    clipped_end: bool,
    /// Where `kept_start` landed in the snippet.
    at: usize,
    /// Bytes of clip mark before `at` on this line.
    prefix: usize,
}

/// The few lines one diagnostic shows, copied out of an [`IndexedSource`]
/// with long lines cut down, so what miette reads, measures, and pads is
/// bounded whatever the file holds.
///
/// Its spans are offsets into the snippet; the line numbers and the column
/// it reports are the file's.
#[derive(Debug)]
struct Snippet {
    name: String,
    text: String,
    /// The file line the snippet's first line is.
    first_line: usize,
    lines: Vec<SnippetLine>,
}

impl Snippet {
    /// Where shown-source byte `offset` landed in the snippet. A byte cut
    /// from its line lands on the nearest kept byte of that line.
    fn local(&self, offset: usize) -> usize {
        let index = self
            .lines
            .partition_point(|line| line.line_start <= offset)
            .saturating_sub(1);
        let line = &self.lines[index];
        if offset <= line.kept_start {
            line.at
        } else if line.clipped_end {
            line.at + (offset.min(line.kept_end) - line.kept_start)
        } else {
            // The terminator, or past the end of the file on the last line,
            // as in the whole file.
            line.at + (offset - line.kept_start)
        }
    }
}

impl SourceCode for Snippet {
    fn read_span<'a>(
        &'a self,
        span: &SourceSpan,
        context_lines_before: usize,
        context_lines_after: usize,
    ) -> Result<Box<dyn SpanContents<'a> + 'a>, MietteError> {
        let contents =
            self.text
                .as_bytes()
                .read_span(span, context_lines_before, context_lines_after)?;
        // A column is only reported without context before, and is the
        // span's byte column on its line: in the file, that is the column
        // in the snippet less the clip mark, plus the bytes cut before it.
        let column = match self.lines.get(contents.line()) {
            Some(line) if contents.column() > 0 => {
                contents.column() - line.prefix.min(contents.column()) + line.kept_start
                    - line.line_start
            }
            _ => contents.column(),
        };
        Ok(Box::new(MietteSpanContents::new_named(
            self.name.clone(),
            contents.data(),
            *contents.span(),
            // `first_line` terminators precede the snippet, and the routine
            // counts lines (and its running line count) from the snippet.
            contents.line() + self.first_line,
            column,
            contents.line_count() + self.first_line,
        )))
    }
}

/// Build a miette report handler with the given color settings.
fn build_handler(use_color: bool) -> GraphicalReportHandler {
    let handler = if use_color {
        GraphicalReportHandler::new()
    } else {
        GraphicalReportHandler::new_themed(GraphicalTheme::none())
    };
    handler.with_context_lines(CONTEXT_LINES)
}

/// Report parse errors to the given writer.
///
/// If `use_color` is false, ANSI color codes are disabled.
pub fn report_parse_errors<W: Write>(
    errors: &[ParseError],
    source_path: &Path,
    source: &str,
    writer: &mut W,
    use_color: bool,
) -> std::io::Result<usize> {
    let path_str = source_path.display().to_string();
    let error_count = errors.len();
    let handler = build_handler(use_color);
    let indexed = IndexedSource::new(&path_str, source);

    for error in errors {
        let (start, end) = error.span();
        let (snippet, label) = indexed.snippet(start, end, escape_untrusted_text(error.label()));

        // The message and hint can quote the ledger's text, so they are
        // escaped like the snippet (#2538).
        let diagnostic = miette::MietteDiagnostic {
            message: escape_untrusted_text(&error.message()).into_owned(),
            code: Some(format!("P{:04}", error.kind_code())),
            severity: Some(Severity::Error),
            help: error
                .hint
                .as_ref()
                .map(|hint| escape_untrusted_text(hint).into_owned()),
            url: None,
            labels: Some(vec![label]),
        };

        let report = miette::Report::new(diagnostic).with_source_code(snippet);

        // Render to string then write
        let mut rendered = String::new();
        handler
            .render_report(&mut rendered, report.as_ref())
            .map_err(|e| std::io::Error::other(e.to_string()))?;
        write!(writer, "{rendered}")?;
    }

    Ok(error_count)
}

/// Stateful renderer for a stream of [`LedgerError`]s (issue #901).
///
/// Builds the miette [`GraphicalReportHandler`] once and caches an indexed
/// source per `file_id` so repeated errors against the same
/// source file don't re-clone the file contents or re-initialize the handler
/// on every call. Intended usage is: create one renderer per `rledger check`
/// invocation and call [`LedgerErrorRenderer::render`] per error.
///
/// # Lifetime / caching
///
/// The source cache is never evicted. That's fine for a short-lived CLI
/// process that renders a bounded stream of errors for a single ledger
/// tree. Long-running consumers (e.g. an LSP server that wants to reuse
/// one renderer across sessions) should instead create a fresh renderer
/// per request to avoid unbounded growth.
pub struct LedgerErrorRenderer {
    handler: GraphicalReportHandler,
    /// Per-`file_id` cache keyed by the u16 index into the source map.
    /// miette is handed a per-diagnostic [`Snippet`] cut from it, never the
    /// whole file.
    sources: HashMap<u16, IndexedSource>,
}

impl LedgerErrorRenderer {
    /// Create a renderer with the given color preference.
    #[must_use]
    pub fn new(use_color: bool) -> Self {
        Self {
            handler: build_handler(use_color),
            sources: HashMap::new(),
        }
    }

    /// Render a single [`LedgerError`], writing the result to `writer`.
    ///
    /// When `err.source_span` and `err.file_id` both resolve to a file in
    /// `source_map`, the error is rendered with a miette source snippet
    /// (line numbers + a caret under the offending span). Otherwise a
    /// compact `file:line:col: error[CODE]: message` header is written
    /// (or `<unknown>: error[CODE]: message` if no location is available
    /// at all — which only happens for errors with no path through the
    /// pipeline, e.g. some plugin errors).
    pub fn render<W: Write>(
        &mut self,
        err: &LedgerError,
        source_map: &SourceMap,
        writer: &mut W,
    ) -> std::io::Result<()> {
        // Rich path: we have a span AND we can resolve the source file.
        if let (Some((span_start, span_end)), Some(file_id)) = (err.source_span, err.file_id)
            && let Some(source_file) = source_map.get(file_id as usize)
        {
            // Populate the cache lazily — the String clone from `Arc<str>`
            // happens at most once per file_id per renderer lifetime.
            let indexed = self.sources.entry(file_id).or_insert_with(|| {
                IndexedSource::new(
                    &source_file.path.display().to_string(),
                    source_file.source.as_ref(),
                )
            });
            let (snippet, label) = indexed.snippet(span_start, span_end, "here");
            let miette_severity = match err.severity {
                rustledger_loader::ErrorSeverity::Error => Severity::Error,
                rustledger_loader::ErrorSeverity::Warning => Severity::Warning,
            };

            // The message and hint can quote the ledger's text (a document
            // path, a metadata value), so they are escaped like the snippet
            // (#2538).
            let diagnostic = miette::MietteDiagnostic {
                message: escape_untrusted_text(&err.message).into_owned(),
                code: Some(err.code.clone()),
                severity: Some(miette_severity),
                help: err
                    .hint
                    .as_ref()
                    .map(|hint| escape_untrusted_text(hint).into_owned()),
                url: None,
                labels: Some(vec![label]),
            };
            let report = miette::Report::new(diagnostic).with_source_code(snippet);

            let mut rendered = String::new();
            self.handler
                .render_report(&mut rendered, report.as_ref())
                .map_err(|e| std::io::Error::other(e.to_string()))?;
            write!(writer, "{rendered}")?;
            return Ok(());
        }

        // Fallback: compact header when no snippet can be rendered.
        let severity_label = match err.severity {
            rustledger_loader::ErrorSeverity::Error => "error",
            rustledger_loader::ErrorSeverity::Warning => "warning",
        };
        let message = escape_untrusted_text(&err.message);
        if let Some(loc) = &err.location {
            // A placeholder location (`<check_closing>:0`, #2713) has no
            // column; it prints as `bean-check` prints it.
            let column = if loc.column == 0 {
                String::new()
            } else {
                format!(":{}", loc.column)
            };
            writeln!(
                writer,
                "{}:{}{column}: {}[{}]: {}",
                escape_untrusted_line(&loc.file.display().to_string()),
                loc.line,
                severity_label,
                err.code,
                message,
            )?;
        } else {
            writeln!(
                writer,
                "<unknown>: {}[{}]: {}",
                severity_label, err.code, message,
            )?;
        }
        if let Some(hint) = &err.hint {
            writeln!(writer, "  help: {}", escape_untrusted_text(hint))?;
        }
        Ok(())
    }
}

/// Print a summary of errors and warnings.
///
/// If `use_color` is false, ANSI color codes are disabled.
pub fn print_summary<W: Write>(
    errors: usize,
    warnings: usize,
    writer: &mut W,
    use_color: bool,
) -> std::io::Result<()> {
    let (green, red, yellow, reset) = if use_color {
        ("\x1b[32m", "\x1b[31m", "\x1b[33m", "\x1b[0m")
    } else {
        ("", "", "", "")
    };

    if errors == 0 && warnings == 0 {
        writeln!(writer, "{green}\u{2713}{reset} No errors found")?;
    } else {
        let error_text = if errors == 1 { "error" } else { "errors" };
        let warning_text = if warnings == 1 { "warning" } else { "warnings" };

        if errors > 0 && warnings > 0 {
            writeln!(
                writer,
                "{red}\u{2717}{reset} {errors} {error_text}, {warnings} {warning_text}"
            )?;
        } else if errors > 0 {
            writeln!(writer, "{red}\u{2717}{reset} {errors} {error_text}")?;
        } else {
            writeln!(writer, "{yellow}\u{26A0}{reset} {warnings} {warning_text}")?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every field of a [`Snippet`]'s read must equal miette's whole-file
    /// read, for every span and context size, over sources mixing all three
    /// line terminators (#2604), once the snippet's offsets are rebased onto
    /// the file. Byte-identical `check` output for lines no longer than
    /// [`SNIPPET_LINE_MAX`] rests on this.
    #[test]
    fn snippet_read_matches_miettes_whole_file_read() {
        // xorshift: deterministic, so a failure reproduces.
        let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut sources: Vec<String> = [
            "",
            "a",
            "\n",
            "\r",
            "\r\n",
            "\n\n\n",
            "\r\r\n\n\r",
            "ab\ncd\r\nef\rgh",
            "2024-01-01 open Assets:Cash\n\n2024-01-02 * \"x\"\n  Assets:Cash  1 USD\n",
        ]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
        for _ in 0..300 {
            let len = (next() % 40) as usize;
            sources.push(
                (0..len)
                    .map(|_| ['a', 'b', ' ', '\n', '\r'][(next() % 5) as usize])
                    .collect(),
            );
        }

        let mut compared = 0usize;
        for source in &sources {
            let indexed = IndexedSource::new("f.beancount", source);
            let whole = miette::NamedSource::new("f.beancount", source.clone());
            // Every span a ledger error can carry starts inside the file (or
            // at its end); a length past the end is miette's `OutOfBounds`,
            // which both must report. A START past the end panics inside
            // miette itself, so it is not compared.
            for offset in 0..=source.len() {
                // Lengths that stay inside a line, cross a few lines, and run
                // past the end; a transaction's span covers several lines.
                for len in [0, 1, 2, 3, 9, 40] {
                    // Before and after apart: the window depends only on the
                    // context BEFORE the span.
                    for before in 0..4 {
                        for after in 0..3 {
                            let at =
                                format!("{source:?} span {offset}+{len} context {before}/{after}");
                            let snippet =
                                indexed.snippet_around(offset, offset + len, before.max(after));
                            // No line is clipped, so the snippet is the file
                            // from its first line on, cut short.
                            let base = snippet.lines[0].line_start;
                            assert_eq!(snippet.local(offset), offset - base, "{at}");
                            assert_eq!(snippet.local(offset + len), offset + len - base, "{at}");
                            let span = SourceSpan::new(offset.into(), len);
                            let local = SourceSpan::new((offset - base).into(), len);
                            let read = |src: &dyn SourceCode, span: &SourceSpan, base: usize| {
                                src.read_span(span, before, after).map(|c| {
                                    (
                                        c.data().to_vec(),
                                        c.span().offset() + base,
                                        c.span().len(),
                                        c.line(),
                                        c.column(),
                                        c.line_count(),
                                        c.name().map(str::to_string),
                                    )
                                })
                            };
                            match (read(&snippet, &local, base), read(&whole, &span, 0)) {
                                (Ok(got), Ok(want)) => assert_eq!(got, want, "{at}"),
                                (Err(_), Err(_)) => {}
                                (got, want) => panic!(
                                    "{at}: snippet ok={} whole ok={}",
                                    got.is_ok(),
                                    want.is_ok()
                                ),
                            }
                            compared += 1;
                        }
                    }
                }
            }
        }
        assert!(compared > 200_000, "compared only {compared} reads");
    }

    /// An error past column 65,535 must render, not panic: miette pads the
    /// caret line with a `{:width$}` that panics past `u16::MAX`, which made
    /// `check` exit 101 on such a file. The snippet shows a window of the
    /// line, and the header still gives the error's real line and column.
    #[test]
    fn test_report_parse_errors_wide_column_no_panic() {
        use rustledger_parser::parse;

        let source = format!("2024-01-01 open Assets:A{}$x\n", " ".repeat(66_000));
        let result = parse(&source);
        assert!(!result.errors.is_empty());

        let mut output = Vec::new();
        let path = Path::new("wide.beancount");
        let count = report_parse_errors(&result.errors, path, &source, &mut output, false).unwrap();
        assert_eq!(count, result.errors.len());

        let output = String::from_utf8(output).unwrap();
        let (start, _) = result.errors[0].span();
        assert!(
            output.contains(&format!("[wide.beancount:1:{}]", start + 1)),
            "header must give the real column {}: {output}",
            start + 1
        );
        assert!(output.contains(CLIP_MARK), "the line is clipped: {output}");
        let widest = output.lines().map(str::len).max().unwrap_or(0);
        assert!(
            widest < 2 * SNIPPET_LINE_MAX,
            "no rendered line may approach the source line's width, got {widest}"
        );
    }

    /// Long lines, clipped at every position, with tabs, wide and multi-byte
    /// characters, escaped control characters and all three terminators,
    /// under spans of every shape (inside a line, across lines, empty, past
    /// the end): rendering must never panic, no rendered line may grow with
    /// the source line, and the reported line and column must be the
    /// file's.
    #[test]
    fn test_snippet_clipped_lines_render_and_locate() {
        let mut state: u64 = 0x2545_F491_4F6C_DD1D;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let handlers = [build_handler(false), build_handler(true)];
        let mut rendered = 0usize;
        for round in 0..300 {
            let len = (next() % (4 * SNIPPET_LINE_MAX as u64)) as usize;
            // Mostly line content, so most lines are long.
            let source: String = (0..len)
                .map(|_| match next() % 64 {
                    0 => '\n',
                    1 => '\r',
                    2 => '\t',
                    3 => 'い',
                    4 => '\u{1b}',
                    5 => '\u{1F600}',
                    _ => 'a',
                })
                .collect();
            let indexed = IndexedSource::new("f.beancount", &source);
            let whole = indexed.escaped.text.clone();
            for _ in 0..20 {
                let floor = |offset: usize| floor_char_boundary(&source, offset);
                let start = floor((next() as usize) % (source.len() + 1));
                let end = match next() % 3 {
                    0 => start,
                    1 => floor(start + (next() as usize) % 64),
                    _ => floor(start + (next() as usize) % (source.len() + 1 - start + 8)),
                }
                .max(start);
                let at = format!("round {round} span {start}..{end}");

                let (snippet, label) = indexed.snippet(start, end, "here");
                // The header's line and column come from a read without
                // context, and must be the whole file's.
                let global = SourceSpan::new(
                    indexed.offset(start).into(),
                    indexed.offset(end) - indexed.offset(start),
                );
                if let (Ok(want), Ok(got)) = (
                    whole.as_bytes().read_span(&global, 0, 0),
                    snippet.read_span(label.inner(), 0, 0),
                ) {
                    assert_eq!(
                        (got.line(), got.column()),
                        (want.line(), want.column()),
                        "{at}"
                    );
                }

                let diagnostic = miette::MietteDiagnostic {
                    message: "m".to_string(),
                    code: None,
                    severity: Some(Severity::Error),
                    help: None,
                    url: None,
                    labels: Some(vec![label]),
                };
                let report = miette::Report::new(diagnostic).with_source_code(snippet);
                for handler in &handlers {
                    let mut out = String::new();
                    handler
                        .render_report(&mut out, report.as_ref())
                        .unwrap_or_else(|e| panic!("{at}: {e}"));
                    let widest = out.lines().map(|l| l.chars().count()).max().unwrap_or(0);
                    assert!(
                        widest < 4 * SNIPPET_LINE_MAX + 200,
                        "{at}: a rendered line is {widest} chars"
                    );
                    rendered += 1;
                }
            }
        }
        assert!(rendered > 10_000, "rendered only {rendered}");
    }

    #[test]
    fn test_ledger_error_renderer_fallback_no_location() {
        // An error with neither `source_span`/`file_id` nor `location` must
        // still render to a single line with `<unknown>` as the path so the
        // user knows the diagnostic is tied to *something* but the origin
        // couldn't be resolved.
        let err = rustledger_loader::LedgerError::error("E0001", "something went wrong")
            .with_phase("plugin");

        let mut output = Vec::new();
        let source_map = SourceMap::default();
        let mut renderer = LedgerErrorRenderer::new(false);
        renderer.render(&err, &source_map, &mut output).unwrap();

        let output_str = String::from_utf8(output).unwrap();
        assert!(
            output_str.starts_with("<unknown>: "),
            "fallback header should start with '<unknown>: ', got: {output_str}",
        );
        assert!(
            output_str.contains("error[E0001]"),
            "fallback header should include error code tag, got: {output_str}",
        );
        assert!(
            output_str.contains("something went wrong"),
            "fallback header should include message, got: {output_str}",
        );
    }

    #[test]
    fn test_ledger_error_renderer_fallback_with_location_no_span() {
        // When a LedgerError has a `location` but no `source_span`, the
        // renderer falls back to a `file:line:col: error[CODE]: message`
        // header without a miette snippet.
        let err = rustledger_loader::LedgerError::error("E0002", "imperfect info")
            .with_location(rustledger_loader::ErrorLocation {
                file: std::path::PathBuf::from("example.beancount"),
                line: 7,
                column: 3,
            })
            .with_phase("validate");

        let mut output = Vec::new();
        let source_map = SourceMap::default();
        let mut renderer = LedgerErrorRenderer::new(false);
        renderer.render(&err, &source_map, &mut output).unwrap();

        let output_str = String::from_utf8(output).unwrap();
        assert!(
            output_str.contains("example.beancount:7:3: error[E0002]: imperfect info"),
            "expected 'file:line:col: error[CODE]: message' single-line header, got: {output_str}",
        );
    }

    #[test]
    fn test_report_parse_errors_renders() {
        use rustledger_parser::parse;

        let source = "INVALID GARBAGE\n";
        let result = parse(source);
        assert!(!result.errors.is_empty());

        let mut output = Vec::new();
        let path = Path::new("test.beancount");
        report_parse_errors(&result.errors, path, source, &mut output, false).unwrap();

        let output_str = String::from_utf8(output).unwrap();
        assert!(!output_str.is_empty(), "Should produce output");
        assert!(
            output_str.contains("P0012") || output_str.contains("parse error"),
            "Should contain error code or message: {output_str}"
        );
    }

    #[test]
    fn test_report_parse_errors_cjk_no_panic() {
        use rustledger_parser::parse;

        // CJK characters in narration followed by a parse error.
        // This must not panic or produce garbled output — the motivation
        // for migrating from ariadne to miette (#728).
        let source = "2026-01-04 * \"いろは\"\n  GARBAGE\n";
        let result = parse(source);
        assert!(!result.errors.is_empty());

        let mut output = Vec::new();
        let path = Path::new("test.beancount");
        report_parse_errors(&result.errors, path, source, &mut output, false).unwrap();

        let output_str = String::from_utf8(output).unwrap();
        assert!(
            !output_str.is_empty(),
            "Should produce output for CJK source"
        );
    }
}
