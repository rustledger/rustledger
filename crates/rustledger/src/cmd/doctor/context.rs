use anyhow::{Context, Result};
use rustledger_core::format::{FormatConfig, format_directives};
use rustledger_core::{Directive, Spanned};
use rustledger_loader::{LineIndex, Loader};
use std::fs;
use std::io::Write;
use std::path::PathBuf;

/// The 1-based first and last lines a directive spanning `start..end`
/// occupies. The span runs to the directive's trailing newline, which must
/// not count as the next line: counted, asking for the line after a
/// directive answered with that directive rather than the one on the line.
///
/// The lines come from `index`, built once for the file: every directive is
/// looked up, and `line_col_in` rescanned the file from its first byte for
/// each, which made `doctor context` quadratic (minutes on a 100K-transaction
/// ledger). [`LineIndex`] answers exactly as `line_col_in` does.
fn span_lines(source: &str, index: &LineIndex<'_>, start: usize, end: usize) -> (usize, usize) {
    let text = source
        .as_bytes()
        .get(start..end.min(source.len()))
        .unwrap_or_default();
    let trimmed = text
        .iter()
        .rposition(|b| !b.is_ascii_whitespace())
        .unwrap_or(0);
    (index.line_col(start).0, index.line_col(start + trimmed).0)
}

/// The first of the file's own `directives` whose lines hold `line`, with
/// its first and last line. Only the file's own: file 0 is the root, and an
/// included file's byte offsets say nothing about this file's lines.
fn directive_at<'a>(
    source: &str,
    directives: &'a [Spanned<Directive>],
    line: usize,
) -> Option<(&'a Spanned<Directive>, (usize, usize))> {
    let index = LineIndex::new(source);
    directives
        .iter()
        .filter(|spanned| spanned.file_id == 0)
        .map(|spanned| {
            let lines = span_lines(source, &index, spanned.span.start(), spanned.span.end());
            (spanned, lines)
        })
        .find(|(_, (first, last))| *first <= line && line <= *last)
}

pub(super) fn cmd_context<W: Write>(file: &PathBuf, line: usize, writer: &mut W) -> Result<()> {
    let mut loader = Loader::new();
    let load_result = loader
        .load(file)
        .with_context(|| format!("failed to load {}", file.display()))?;

    // Find the directive at or near the specified line
    let source = fs::read_to_string(file)?;
    let lines: Vec<&str> = source.lines().collect();

    writeln!(writer, "Context at {}:{}", file.display(), line)?;
    writeln!(writer, "{}", "=".repeat(60))?;
    writeln!(writer)?;

    // Show surrounding lines
    let start = line.saturating_sub(3);
    let end = (line + 3).min(lines.len());

    for (i, src_line) in lines.iter().enumerate().skip(start).take(end - start) {
        let line_num = i + 1;
        let marker = if line_num == line { ">>>" } else { "   " };
        writeln!(writer, "{marker} {line_num:4} | {src_line}")?;
    }

    writeln!(writer)?;
    match directive_at(&source, &load_result.directives, line) {
        Some((spanned, (first, last))) => {
            let range = if first == last {
                format!("line {first}")
            } else {
                format!("lines {first}-{last}")
            };
            // The directive as beancount text (it was Rust's `Debug` dump).
            writeln!(writer, "Directive at this location ({range}):")?;
            write!(
                writer,
                "{}",
                format_directives([&spanned.value], &FormatConfig::default())
            )?;
        }
        None => writeln!(writer, "No directive at this location.")?,
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn context_at(source: &str, line: usize) -> String {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("ledger.beancount");
        std::fs::write(&path, source).unwrap();
        let mut out = Vec::new();
        cmd_context(&path, line, &mut out).unwrap();
        String::from_utf8(out).unwrap()
    }

    const LEDGER: &str = "2024-01-01 open Assets:Bank USD\n\
                          2024-01-01 open Expenses:Food USD\n\
                          2024-01-02 * \"Lunch\"\n  \
                          Assets:Bank -5 USD\n  \
                          Expenses:Food\n";

    /// The part of the output after the source excerpt.
    fn directive_part(out: &str) -> &str {
        out.split_once("\n\n")
            .and_then(|(_, rest)| rest.split_once("\n\n"))
            .map_or("", |(_, rest)| rest)
    }

    #[test]
    fn test_cmd_context_prints_the_directive_as_beancount() {
        let out = context_at(LEDGER, 4);
        let part = directive_part(&out);
        assert!(
            part.starts_with("Directive at this location (lines 3-5):\n2024-01-02 * \"Lunch\"\n"),
            "{out}"
        );
        assert!(part.contains("Assets:Bank"), "{out}");
        // Not Rust's Debug dump.
        assert!(!out.contains("Transaction {"), "{out}");
        assert!(!out.contains("InternedStr"), "{out}");
    }

    #[test]
    fn test_cmd_context_line_after_a_directive_is_not_that_directive() {
        // Line 3 is the transaction; the `open` on line 2 ends with a newline
        // that once counted as line 3.
        let out = context_at(LEDGER, 3);
        let part = directive_part(&out);
        assert!(part.contains("(lines 3-5)"), "{out}");
        assert!(!part.contains("open"), "{out}");
    }

    #[test]
    fn test_cmd_context_single_line_directive() {
        let out = context_at(LEDGER, 2);
        let part = directive_part(&out);
        assert!(
            part.starts_with("Directive at this location (line 2):\n2024-01-01 open Expenses:Food"),
            "{out}"
        );
    }

    #[test]
    fn test_cmd_context_blank_line_has_no_directive() {
        let out = context_at(
            "2024-01-01 open Assets:Bank USD\n\n\n2024-01-02 open Assets:Cash\n",
            2,
        );
        assert!(out.contains("No directive at this location."), "{out}");
    }

    /// Finding the directive must stay linear in the file: every directive
    /// before the asked line is located, and locating each by rescanning
    /// the file from its first byte made `doctor context` quadratic (7 s on
    /// a 10K-transaction ledger, over 600 s on 100K). 4x the transactions
    /// must cost about 4x, where the rescan cost 16x. The last line is asked
    /// for, so every directive is looked at; only the search is timed, not
    /// the parse.
    #[test]
    fn test_directive_at_scales_linearly_in_the_directives() {
        use std::fmt::Write as _;
        use std::time::{Duration, Instant};

        let time = |n: usize| {
            let mut source = String::from("2020-01-01 open Assets:Bank\n");
            for i in 0..n {
                writeln!(
                    source,
                    "2020-01-02 * \"Lunch {i}\"\n  Assets:Bank  -5.00 USD\n  Expenses:Food\n"
                )
                .unwrap();
            }
            let directives = rustledger_parser::parse(&source).directives;
            let last = source.lines().count() - 1;
            let mut fastest = Duration::MAX;
            for _ in 0..3 {
                let started = Instant::now();
                let found = directive_at(&source, &directives, last);
                fastest = fastest.min(started.elapsed());
                let (_, lines) = found.expect("the last transaction");
                assert_eq!(lines, (last - 2, last));
            }
            fastest
        };

        // Linear is ~4x and quadratic ~16x; retried, so one slow sample on a
        // loaded machine does not fail it.
        let mut samples = Vec::new();
        for _ in 0..3 {
            let small = time(2_000);
            let large = time(8_000);
            if large < 9 * small + Duration::from_millis(20) {
                return;
            }
            samples.push((small, large));
        }
        panic!("4x the transactions cost far more than 4x: {samples:?}");
    }
}
