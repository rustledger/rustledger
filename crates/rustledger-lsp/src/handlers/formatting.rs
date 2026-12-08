//! Document formatting handler for Beancount files.
//!
//! Two independent edit pipelines live here:
//!
//! * [`format_document`] returns *canonical* edits — the result of running
//!   [`rustledger_parser::format::format_source`] (the same path the `rledger
//!   format` CLI takes) and emitting the byte-level diff. It returns
//!   `None` when the parse has errors or when the document is already
//!   canonical. This is the path range-formatting, align-amounts, and the
//!   `textDocument/formatting` happy path all share.
//!
//! * [`surface_cleanup_edits`] returns *surface* edits — per-line
//!   trailing-whitespace strip (preserving CR, so CRLF files stay CRLF)
//!   and leading-tab → two-space-indent conversion. It is parser-
//!   independent and safe to apply on a broken file. Only
//!   [`handle_formatting`] opts into this fallback so that
//!   `format-on-save` still does *something* useful while the user is
//!   editing through a parse error. Alignment-named commands deliberately
//!   skip it.
//!
//! Edits are emitted in the LSP position encoding negotiated with the
//! client (UTF-16 by spec default; UTF-8 when modern editors negotiate).
//! The per-hunk algorithm in `minimal_diff_edits` emits one edit per
//! maximal run of differing lines (driven by
//! `similar::TextDiff::from_lines`), preserving the editor's cursor
//! and undo granularity across unchanged blocks.

use lsp_types::{DocumentFormattingParams, Position, Range, TextEdit};
use rustledger_parser::ParseResult;
#[cfg(test)]
use rustledger_parser::format::format_source;
use rustledger_parser::format::{
    FormatOptions, GroupingStyle, LineEnding, format_parsed_with_options,
};

use super::utils::{LineIndex, PositionEncoding};

/// Handle a `textDocument/formatting` request.
///
/// On a clean parse this returns the canonical reformat. On a parse error
/// it falls back to [`surface_cleanup_edits`] so the editor's
/// format-on-save still makes mechanical progress (tabs, trailing
/// whitespace) while the parse is broken.
pub fn handle_formatting(
    _params: &DocumentFormattingParams,
    source: &str,
    parse_result: &ParseResult,
    encoding: PositionEncoding,
    style: GroupingStyle<'_>,
) -> Option<Vec<TextEdit>> {
    if let Some(edits) = format_document(source, parse_result, encoding, style) {
        return Some(edits);
    }
    // Parse error or already canonical. The "already canonical" case
    // doesn't need cleanup either; surface_cleanup_edits is gated on
    // parse_result.errors so it only runs when canonical formatting
    // couldn't.
    if !parse_result.errors.is_empty() {
        return surface_cleanup_edits(source, encoding);
    }
    None
}

/// Compute the canonical document-format edits.
///
/// Returns `Some(edits)` when the parse is clean and the canonical
/// `format_source` would change the source; `None` when there are parse
/// errors or no canonical change is needed. The caller decides whether
/// to fall back to surface cleanup (the document-format request does,
/// alignment-named commands do not).
///
/// **CRLF preservation.** `format_source` emits LF; when the source uses
/// CRLF, the formatter is asked to write CRLF (`LineEnding::Crlf`) so
/// the diff only fires on ACTUAL canonical-form changes (alignment,
/// blank-line collapse, comment normalization). Without this, every
/// line on a CRLF file would diff (because of the `\r` removal),
/// which makes range-formatting on a single-line selection silently
/// no-op — every emitted edit would be multi-line by construction.
///
/// Whole-document formatting still produces LF output if the user
/// requests it explicitly via the CLI / FFI / WASM `format_source`
/// entry; this preservation is local to the LSP edits path.
pub fn format_document(
    source: &str,
    parse_result: &ParseResult,
    encoding: PositionEncoding,
    style: GroupingStyle<'_>,
) -> Option<Vec<TextEdit>> {
    let formatted = canonical_text(source, parse_result, style)?;
    edits_to_canonical(source, &formatted, encoding)
}

/// The edits that turn `source` into `formatted`, its [`canonical_text`];
/// `None` when it is already canonical. The second half of
/// [`format_document`], for a caller that keeps the canonical text too.
pub(crate) fn edits_to_canonical(
    source: &str,
    formatted: &str,
    encoding: PositionEncoding,
) -> Option<Vec<TextEdit>> {
    if formatted == source {
        return None;
    }
    Some(minimal_diff_edits(source, formatted, encoding))
}

/// The canonical form of a clean `source`, written with CRLF on a CRLF
/// document; `None` when the parse has errors. What [`format_document`]
/// diffs against.
pub(crate) fn canonical_text(
    source: &str,
    parse_result: &ParseResult,
    style: GroupingStyle<'_>,
) -> Option<String> {
    if !parse_result.errors.is_empty() {
        return None;
    }
    // Reuse the cached parse via `format_source_with_parsed_grouped`
    // instead of re-parsing `source`. On the format-on-save path this
    // saves an entire `parse_via_cst` per request. Output is byte-identical
    // to `format_source_grouped(source, style)`, certified the same way
    // (ADR 0009); pinned by `format_source_with_parsed_matches_format_source`
    // in the parser crate's tests. (The alignment cached on `ParseResult` is
    // measured ungrouped; the function re-measures under a grouping style.)
    // On a CRLF document the formatter writes CRLF itself (the line endings
    // it owns; text it copies keeps its own), and certifies what it wrote.
    Some(format_parsed_with_options(
        parse_result,
        source,
        options_for(source, style),
    ))
}

/// The formatter options for `source`: its ledger's grouping `style`, and
/// CRLF line endings when the document has them, so the edits only fire on
/// canonical-form changes.
pub(crate) fn options_for<'a>(source: &str, style: GroupingStyle<'a>) -> FormatOptions<'a> {
    FormatOptions {
        grouping: style,
        line_ending: if source.contains("\r\n") {
            LineEnding::Crlf
        } else {
            LineEnding::Lf
        },
    }
}

/// `source` with `edits` applied, as a client applies them (every range
/// refers to the original text); `None` if an edit is out of bounds or two
/// overlap.
pub(crate) fn apply_edits(
    source: &str,
    edits: &[TextEdit],
    encoding: PositionEncoding,
) -> Option<String> {
    let index = LineIndex::new(source, encoding);
    let mut spans = Vec::with_capacity(edits.len());
    for e in edits {
        let start = index.position_to_offset(e.range.start.line, e.range.start.character)?;
        let end = index.position_to_offset(e.range.end.line, e.range.end.character)?;
        if end < start {
            return None;
        }
        spans.push((start, end, e.new_text.as_str()));
    }
    spans.sort_by_key(|&(s, e, _)| (s, e));
    if spans.windows(2).any(|w| w[0].1 > w[1].0) {
        return None;
    }
    let mut out = source.to_string();
    for (start, end, text) in spans.into_iter().rev() {
        out.replace_range(start..end, text);
    }
    Some(out)
}

/// Per-line cleanup pass: strip trailing space/tab from every line, and
/// convert the leading run of tabs on each line to two-space indent. CR
/// (`\r`) is preserved so CRLF-encoded files keep their line endings;
/// tabs inside string literals, comments, or anywhere past the leading
/// whitespace are preserved so we never silently mutate content.
///
/// `encoding` is the negotiated LSP wire encoding; the emitted line-end
/// column is computed accordingly (UTF-8 bytes vs. UTF-16 code units).
///
/// Returns `None` when no line needs changing.
#[must_use]
pub fn surface_cleanup_edits(source: &str, encoding: PositionEncoding) -> Option<Vec<TextEdit>> {
    // The string literals, as the lexer reads them, in `source`'s frame. A
    // line that starts or ends inside one is part of a multi-line string's
    // value: its leading tabs and trailing blanks are data, not layout, and
    // rewriting them changed a narration, note or metadata string.
    let bom = if source.starts_with('\u{FEFF}') { 3 } else { 0 };
    let strings: Vec<(usize, usize)> =
        rustledger_parser::logos_lexer::tokenize_lossless(&source[bom..])
            .into_iter()
            .filter(|(t, _)| matches!(t, rustledger_parser::logos_lexer::Token::String(_)))
            .map(|(_, s)| (s.start + bom, s.end + bom))
            .collect();
    let inside = |at: usize| {
        let i = strings.partition_point(|&(_, end)| end <= at);
        strings.get(i).is_some_and(|&(start, _)| start < at)
    };
    let mut edits = Vec::new();
    let mut line_start = 0;
    for (line_num, line) in source.split('\n').enumerate() {
        let line_num = line_num as u32;
        let (start, end) = (line_start, line_start + line.len());
        line_start = end + 1;
        if inside(start) || inside(end) {
            continue;
        }
        let cleaned = clean_line(line, end < source.len());
        if cleaned == line {
            continue;
        }
        let line_end_col: u32 = match encoding {
            PositionEncoding::Utf8 => line.len() as u32,
            PositionEncoding::Utf16 => line.encode_utf16().count() as u32,
        };
        edits.push(TextEdit {
            range: Range {
                start: Position::new(line_num, 0),
                end: Position::new(line_num, line_end_col),
            },
            new_text: cleaned,
        });
    }
    if edits.is_empty() { None } else { Some(edits) }
}

/// Surface-cleanup transformation for one line. Used by
/// [`surface_cleanup_edits`]; isolated so the policy is testable on its
/// own. `before_newline`: a `\n` follows the line (it is not the end of
/// the file).
fn clean_line(line: &str, before_newline: bool) -> String {
    // CRLF-encoded files split on '\n' yield segments terminated with
    // '\r'. Detect a single trailing '\r' and re-attach it after
    // trimming. We deliberately strip EXACTLY one CR (via
    // `strip_suffix`), preserving any preceding stray CRs in the body —
    // surface cleanup must be byte-conservative on parse-error files so
    // a paste-in-progress with `...\r\r\n` doesn't get silently
    // normalized while the user is still editing.
    let (body, cr) = match line.strip_suffix('\r') {
        Some(b) => (b, true),
        None => (line, false),
    };

    // Leading tabs → two-space indent. Walk only the leading run of
    // whitespace; once we hit any non-whitespace character we stop, so
    // tabs inside string literals or comments are preserved.
    let mut out = String::with_capacity(body.len());
    let mut leading = true;
    for c in body.chars() {
        if leading {
            if c == '\t' {
                out.push_str("  ");
                continue;
            }
            if c == ' ' {
                out.push(' ');
                continue;
            }
            leading = false;
        }
        out.push(c);
    }
    // Strip ONLY trailing ASCII space/tab — never CR, since the body's
    // own trailing CR (if any) was already lifted off into the `cr`
    // flag and a body-internal stray CR is part of the user's content.
    // `trim_end_matches` + `truncate` is O(n); the previous
    // `chars().next_back()` loop was O(n²) on long whitespace runs.
    let trimmed_len = out.trim_end_matches([' ', '\t']).len();
    let trimmed = trimmed_len < out.len();
    out.truncate(trimmed_len);
    // A lone capital (a one-letter currency, `0 G`) is a token only before
    // a space, a tab or a `\n` (`rustledger_parser::logos_lexer::
    // is_lone_capital_text`): before a CRLF's `\r` or the end of the file
    // it is an invalid token. Keep one blank after a line-final capital
    // there; a capital that ends a longer word keeps it too, which is
    // harmless (cleanup only ever keeps bytes it would have dropped).
    if trimmed && (cr || !before_newline) && out.ends_with(|c: char| c.is_ascii_uppercase()) {
        out.push(' ');
    }
    // A lone column-0 marker with whitespace after it (`# `, `*\t`) is a
    // line beancount ignores, and the lone marker left by the trim is a
    // bare-marker error there. Keep one space so the line stays ignored
    // (#2779). A leading BOM (the file's first line) is not part of the
    // line to the parser, which strips it, so it is left out of the check
    // and kept in the output.
    if rustledger_parser::logos_lexer::beancount_ignores_line(without_bom(body))
        && !rustledger_parser::logos_lexer::beancount_ignores_line(without_bom(&out))
    {
        out.push(' ');
    }
    if cr {
        out.push('\r');
    }
    out
}

/// `s` without a leading BOM.
fn without_bom(s: &str) -> &str {
    s.strip_prefix('\u{FEFF}').unwrap_or(s)
}

/// Produce a list of byte-correct `TextEdit`s that transform `source`
/// into `formatted` using a line-based diff.
///
/// Uses [`similar::TextDiff::from_lines`] and the structured `DiffOp`
/// API: every operation carries explicit `old_range` (source line index
/// range) and `new_range` (formatted line index range), so each
/// non-Equal op becomes one `TextEdit`. No state machine, no implicit
/// cursor — the previous review confirmed a state-machine implementation
/// corrupted the buffer on pure insertions.
///
/// A line index resolves to a byte offset through a table built from the
/// diff's own line slices, so the line breaks are similar's by
/// construction (LF, CRLF, bare CR), not a second tokenizer's. Edit offsets become LSP positions through
/// a [`ForwardPositions`] cursor, which the ops' ascending order lets walk
/// the source once.
fn minimal_diff_edits(source: &str, formatted: &str, encoding: PositionEncoding) -> Vec<TextEdit> {
    use similar::{DiffTag, TextDiff};

    let diff = TextDiff::from_lines(source, formatted);
    let src_lines = line_starts(diff.iter_old_slices());
    let fmt_lines = line_starts(diff.iter_new_slices());
    let mut positions = ForwardPositions::new(source, encoding);
    let mut edits: Vec<TextEdit> = Vec::new();

    for op in diff.ops() {
        match op.tag() {
            DiffTag::Equal => {}
            DiffTag::Delete | DiffTag::Insert | DiffTag::Replace => {
                let old = op.old_range();
                let new = op.new_range();
                let src_start = src_lines[old.start];
                let src_end = src_lines[old.end];
                let fmt_start = fmt_lines[new.start];
                let fmt_end = fmt_lines[new.end];
                let src_slice = &source[src_start..src_end];
                let fmt_slice = &formatted[fmt_start..fmt_end];

                // Sub-line precision for single-line replacements:
                // strip the longest common UTF-8 prefix and suffix so
                // editor cursor and inline decoration positions outside
                // the actually-changed bytes are preserved. Only fires
                // when the operation is contained in a single source
                // and single formatted line — for multi-line ops the
                // full line-granular edit is correct.
                let (sub_start, sub_end, sub_new) =
                    narrow_single_line_replace(src_slice, fmt_slice);
                // Skip no-op edits (zero-width range + empty new_text).
                // similar's compact pass can emit a Replace whose
                // slices become byte-identical after the
                // common-prefix/suffix strip; pushing that as a
                // TextEdit pollutes clients that count any returned
                // edit as a dirty-document signal.
                if sub_start == sub_end && sub_new.is_empty() {
                    continue;
                }
                let start = positions.position(src_start + sub_start);
                let end = positions.position(src_start + sub_end);
                edits.push(TextEdit {
                    range: Range { start, end },
                    new_text: sub_new.to_string(),
                });
            }
        }
    }

    edits
}

/// The byte offset at which each of `lines` starts, followed by the end of
/// the last (so index `lines.len()`, one past the last line, is the text's
/// end): the lines of a text, in order, partition it (similar's line
/// tokens are consecutive slices of its input), so line `i` starts at the
/// sum of the lengths before it.
fn line_starts<'a>(lines: impl Iterator<Item = &'a str>) -> Vec<usize> {
    let mut starts = vec![0];
    let mut at = 0;
    for line in lines {
        at += line.len();
        starts.push(at);
    }
    starts
}

/// Byte offsets to LSP positions, for offsets visited in ascending order.
/// The answers are [`LineIndex::offset_to_position`]'s (lines broken at
/// `\n` only, columns in the negotiated encoding), but each call scans only
/// the bytes since the previous one, so all of a document's edits cost one
/// pass over it instead of a rope lookup each.
struct ForwardPositions<'a> {
    text: &'a str,
    encoding: PositionEncoding,
    /// The last offset resolved, and its line and column.
    offset: usize,
    line: u32,
    col: u32,
}

impl<'a> ForwardPositions<'a> {
    fn new(text: &'a str, encoding: PositionEncoding) -> Self {
        Self {
            text,
            encoding,
            offset: 0,
            line: 0,
            col: 0,
        }
    }

    /// The position of `offset`, a char boundary at or after the previous
    /// call's.
    fn position(&mut self, offset: usize) -> Position {
        debug_assert!(offset >= self.offset, "offsets must ascend");
        let skipped = &self.text[self.offset..offset];
        // The column restarts after the last `\n` skipped, if any.
        let tail = match skipped.rfind('\n') {
            Some(nl) => {
                self.line += skipped.bytes().filter(|&b| b == b'\n').count() as u32;
                self.col = 0;
                &skipped[nl + 1..]
            }
            None => skipped,
        };
        self.col += match self.encoding {
            PositionEncoding::Utf8 => tail.len() as u32,
            PositionEncoding::Utf16 => utf16_len(tail) as u32,
        };
        self.offset = offset;
        Position::new(self.line, self.col)
    }
}

/// The length of `s` in UTF-16 code units.
fn utf16_len(s: &str) -> usize {
    if s.is_ascii() {
        s.len()
    } else {
        s.chars().map(char::len_utf16).sum()
    }
}

/// Strip the longest common UTF-8 prefix and suffix between `src_slice`
/// (a source line region) and `fmt_slice` (the corresponding formatted
/// region), returning the byte offsets into `src_slice` that need
/// replacement and the replacement bytes from `fmt_slice`. Cursor and
/// inline-decoration positions outside the changed bytes survive the
/// format.
///
/// Skips the optimization when either slice spans multiple logical
/// lines (more than one `\n`); a single trailing `\n` (line terminator,
/// always present in `from_lines` output for non-tail ops) is peeled
/// off before computing prefix/suffix so it doesn't fool the
/// single-line check.
fn narrow_single_line_replace<'a>(src_slice: &str, fmt_slice: &'a str) -> (usize, usize, &'a str) {
    // Only narrow Replace ops on a single line. The sub-line
    // optimization needs BOTH slices to share the same terminator
    // shape: either both have a trailing '\n' (the common case
    // for line-replace) or both don't (a tail-of-file edit). Anything
    // else — including pure Insert (src_slice empty) and pure Delete
    // (fmt_slice empty) — falls through to the line-granular emit
    // because peeling an asymmetric terminator would either drop the
    // inserted line's '\n' or invent one on the source side.
    let src_terminated = src_slice.ends_with('\n');
    let fmt_terminated = fmt_slice.ends_with('\n');
    if src_slice.is_empty() || fmt_slice.is_empty() || src_terminated != fmt_terminated {
        return (0, src_slice.len(), fmt_slice);
    }
    let src_body = src_slice.strip_suffix('\n').unwrap_or(src_slice);
    let fmt_body = fmt_slice.strip_suffix('\n').unwrap_or(fmt_slice);
    // Multi-line after peeling: don't narrow.
    if src_body.contains('\n') || fmt_body.contains('\n') {
        return (0, src_slice.len(), fmt_slice);
    }
    let s = src_body.as_bytes();
    let f = fmt_body.as_bytes();
    let mut prefix = 0;
    let max_prefix = s.len().min(f.len());
    while prefix < max_prefix && s[prefix] == f[prefix] {
        prefix += 1;
    }
    while prefix > 0 && (!src_body.is_char_boundary(prefix) || !fmt_body.is_char_boundary(prefix)) {
        prefix -= 1;
    }
    let mut suffix = 0;
    let max_suffix = (s.len() - prefix).min(f.len() - prefix);
    while suffix < max_suffix && s[s.len() - 1 - suffix] == f[f.len() - 1 - suffix] {
        suffix += 1;
    }
    while suffix > 0
        && (!src_body.is_char_boundary(src_body.len() - suffix)
            || !fmt_body.is_char_boundary(fmt_body.len() - suffix))
    {
        suffix -= 1;
    }
    // No actual change after stripping common prefix/suffix? Return the
    // (zero-width, empty) shape — the caller's edit collection should
    // skip it. With Equal ops already filtered, this only fires when
    // similar emitted a Replace that turned out byte-identical (rare
    // but possible with whitespace normalization at the line ends).
    (
        prefix,
        s.len() - suffix,
        &fmt_body[prefix..f.len() - suffix],
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::handlers::utils::LineIndex;
    use rustledger_parser::parse;

    fn apply(source: &str, edits: &[TextEdit]) -> String {
        let mut sorted: Vec<&TextEdit> = edits.iter().collect();
        sorted.sort_by(|a, b| {
            b.range
                .start
                .line
                .cmp(&a.range.start.line)
                .then(b.range.start.character.cmp(&a.range.start.character))
        });
        let mut out = source.to_string();
        for edit in sorted {
            // Build a fresh LineIndex per edit because the buffer
            // mutates between edits; production handlers apply edits
            // client-side, so this O(edits * source.len()) cost is
            // test-only.
            let idx = LineIndex::new(&out, PositionEncoding::Utf16);
            let start = idx
                .position_to_offset(edit.range.start.line, edit.range.start.character)
                .expect("edit start in bounds");
            let end = idx
                .position_to_offset(edit.range.end.line, edit.range.end.character)
                .expect("edit end in bounds");
            out.replace_range(start..end, &edit.new_text);
        }
        out
    }

    fn params() -> DocumentFormattingParams {
        DocumentFormattingParams {
            text_document: lsp_types::TextDocumentIdentifier {
                uri: "file:///test.beancount".parse().unwrap(),
            },
            options: Default::default(),
            work_done_progress_params: Default::default(),
        }
    }

    fn assert_well_formed(edits: &[TextEdit]) {
        for edit in edits {
            let s = edit.range.start;
            let e = edit.range.end;
            assert!(
                (e.line, e.character) >= (s.line, s.character),
                "malformed range: end {e:?} < start {s:?} for edit {edit:?}"
            );
        }
    }

    #[test]
    fn removes_trailing_whitespace() {
        let source = "2024-01-01 open Assets:Bank USD   \n";
        let result = parse(source);
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("expected edits");
        assert_well_formed(&edits);
        let after = apply(source, &edits);
        assert_eq!(after, "2024-01-01 open Assets:Bank USD\n");
    }

    /// The same on a file's first line after a BOM: the BOM is kept, and the
    /// marker keeps its space (#2779).
    #[test]
    fn surface_cleanup_keeps_whitespace_marker_line_after_bom_ignored() {
        for marker in ['#', '!', '&', '?', ':', '%', '*'] {
            for ws in [" ", "\t"] {
                let source = format!("\u{FEFF}{marker}{ws}\n2024-01-01 open Assets:A\n@@@ junk\n");
                let result = parse(&source);
                assert_eq!(result.errors.len(), 2, "{source:?}: {:?}", result.errors);
                let edits = handle_formatting(
                    &params(),
                    &source,
                    &result,
                    PositionEncoding::Utf16,
                    GroupingStyle::default(),
                );
                let after = edits.map_or_else(|| source.clone(), |e| apply(&source, &e));
                assert!(
                    after.starts_with(&format!("\u{FEFF}{marker} \n")),
                    "{source:?} became {after:?}"
                );
                assert_eq!(parse(&after).errors.len(), 2, "{after:?}");
            }
        }
    }

    /// Surface cleanup (the parse-error fallback) keeps a line beancount
    /// ignores ignored: a lone column-0 marker with whitespace after it
    /// keeps one space, since a bare marker is an error (#2779). A bare
    /// marker that already was an error is left alone. The `@@@ junk` line is two
    /// errors, as in beancount: the grammar fails at the `@@`, and `junk` is an
    /// invalid token.
    #[test]
    fn surface_cleanup_keeps_whitespace_marker_lines_ignored() {
        for marker in ['#', '!', '&', '?', ':', '%', '*'] {
            for ws in [" ", "\t", "  \t"] {
                for eol in ["\n", "\r\n"] {
                    let source = format!(
                        "2024-01-01 open Assets:A{eol}{marker}{ws}{eol}\
                         2024-01-02 open Assets:B{eol}@@@ junk{eol}"
                    );
                    let result = parse(&source);
                    let before = result.errors.len();
                    assert_eq!(before, 2, "{source:?}: {:?}", result.errors);
                    let edits = handle_formatting(
                        &params(),
                        &source,
                        &result,
                        PositionEncoding::Utf16,
                        GroupingStyle::default(),
                    );
                    let after = edits.map_or_else(|| source.clone(), |e| apply(&source, &e));
                    assert!(
                        after.contains(&format!("\n{marker} {eol}")),
                        "{source:?} became {after:?}"
                    );
                    assert_eq!(parse(&after).errors.len(), before, "{after:?}");
                }
            }
            let source = format!("2024-01-01 open Assets:A\n{marker}\n@@@ junk\n");
            assert_eq!(clean_line(&marker.to_string(), true), marker.to_string());
            // bean-check 3.2.3: the marker line and the invalid token; the
            // `@@@` before it is discarded by its error recovery (#2993).
            assert_eq!(parse(&source).errors.len(), 2, "{source:?}");
        }
    }

    #[test]
    fn converts_tabs_to_spaces() {
        let source = "2024-01-15 * \"Test\"\n\tAssets:Bank  -5.00 USD\n\tExpenses:Food\n";
        let result = parse(source);
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("expected edits");
        assert_well_formed(&edits);
        let after = apply(source, &edits);
        assert!(!after.contains('\t'), "got {after:?}");
    }

    #[test]
    fn preserves_interleaved_metadata_1142() {
        let source = "\
2024-01-15 * \"Test\"
  Assets:Bank  -50.00 USD
    effective_date: 2024-01-20
  Expenses:Food  50.00 USD
    effective_date: 2024-01-21
";
        let result = parse(source);
        assert!(
            result.errors.is_empty(),
            "parse errors: {:?}",
            result.errors
        );

        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("expected edits");
        assert_well_formed(&edits);
        let after = apply(source, &edits);

        let after_lines: Vec<&str> = after.lines().collect();
        assert_eq!(
            after_lines.get(2).copied(),
            Some("    effective_date: 2024-01-20"),
        );
        assert_eq!(
            after_lines.get(4).copied(),
            Some("    effective_date: 2024-01-21"),
        );

        let bank_line = after.lines().find(|l| l.contains("Assets:Bank")).unwrap();
        let food_line = after.lines().find(|l| l.contains("Expenses:Food")).unwrap();
        assert_eq!(
            bank_line.find("USD"),
            food_line.find("USD"),
            "amounts must align: {bank_line:?} / {food_line:?}"
        );
    }

    #[test]
    fn preserves_trailing_comment_on_posting() {
        let source = "\
2024-01-15 * \"Coffee\"
    Assets:Bank  -5.00 USD ; my comment
    Expenses:Food
";
        let result = parse(source);
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("expected edits");
        assert_well_formed(&edits);
        let after = apply(source, &edits);
        assert!(after.contains("; my comment"), "got {after:?}");
    }

    /// #3046: the LSP formatter shares the CLI's directive emitter, which
    /// spliced a trailing comment before the first `\n` of the directive,
    /// inside a multi-line narration. The comment must stay after the
    /// closing quote, with LF and with CRLF line endings.
    #[test]
    fn test_handle_formatting_trailing_comment_after_multiline_string() {
        for nl in ["\n", "\r\n"] {
            let source = "2020-01-01 open Assets:A EUR\n2020-01-02 * \"multi\nline narration\"  ; note\n  Assets:A  1 EUR\n  Assets:A  -1 EUR\n"
                .replace('\n', nl);
            let expected = "2020-01-01 open Assets:A EUR\n2020-01-02 * \"multi\nline narration\" ; note\n  Assets:A   1 EUR\n  Assets:A  -1 EUR\n"
                .replace('\n', nl);
            let result = parse(&source);
            let edits = handle_formatting(
                &params(),
                &source,
                &result,
                PositionEncoding::Utf16,
                GroupingStyle::default(),
            )
            .expect("expected edits");
            assert_well_formed(&edits);
            assert_eq!(apply(&source, &edits), expected, "line ending {nl:?}");
        }
    }

    #[test]
    fn lsp_matches_format_source() {
        let source = "\
2024-01-01 open Assets:Bank
2024-01-15 * \"Coffee\"
    Assets:Bank  -5.00 USD
  Expenses:Food
";
        let result = parse(source);
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("expected edits");
        assert_well_formed(&edits);
        let after = apply(source, &edits);
        let cli = format_source(source);
        assert_eq!(after, cli);
    }

    #[test]
    fn source_without_trailing_newline_gets_one() {
        let source = "; comment";
        let result = parse(source);
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("expected edits");
        assert_well_formed(&edits);
        let after = apply(source, &edits);
        assert_eq!(after, "; comment\n");
    }

    #[test]
    fn blank_only_file_is_left_alone() {
        // A file of blank lines is already formatted: bean-format leaves it
        // byte-identical, and so does `rledger format` since #2506 (it used
        // to collapse the run to a single newline). The LSP must agree with
        // `format_source` and offer no edit.
        let source = "\n\n\n\n";
        let result = parse(source);
        assert_eq!(format_source(source), source);
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        );
        assert!(edits.is_none(), "no edit for a blank-only file: {edits:?}");
    }

    #[test]
    fn non_ascii_payee_roundtrips() {
        let source = "2024-01-15 * \"Café\"\n    Assets:Bank  -1.00 USD\n  Expenses:Food\n";
        let result = parse(source);
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("expected edits");
        assert_well_formed(&edits);
        let after = apply(source, &edits);
        let cli = format_source(source);
        assert_eq!(after, cli);
    }

    #[test]
    fn emits_per_hunk_edits_for_far_apart_changes() {
        let source = "\
2024-01-15 * \"A\"
    Assets:Bank  -5.00 USD
  Expenses:Food

; unchanged separator block
; ----------------------------------
; (these lines must not appear in any edit's range)

2024-02-15 * \"B\"
    Assets:Bank  -7.00 USD
  Expenses:Coffee
";
        let result = parse(source);
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("expected edits");
        assert_well_formed(&edits);
        let after = apply(source, &edits);
        let cli = format_source(source);
        assert_eq!(after, cli);
        assert!(edits.len() >= 2, "per-hunk failed, got {edits:#?}");
        for edit in &edits {
            assert!(edit.range.end.line - edit.range.start.line < 8);
        }
    }

    /// Parse-error fallback via handle_formatting still emits surface
    /// cleanup so format-on-save makes mechanical progress.
    #[test]
    fn parse_errors_get_surface_cleanup_via_handle_formatting() {
        let source = "2024-01-01 open Assets:Bank   \n2024-01-02 not_a_directive\n\tAssets:Bank\n";
        let result = parse(source);
        assert!(!result.errors.is_empty());
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("expected cleanup edits");
        assert_well_formed(&edits);
        let after = apply(source, &edits);
        assert!(!after.contains('\t'));
        assert!(after.contains("not_a_directive"));
    }

    /// format_document itself is canonical-only: parse errors return None.
    #[test]
    fn format_document_returns_none_on_parse_errors() {
        let source = "2024-01-01 not_a_directive\n";
        let result = parse(source);
        assert!(!result.errors.is_empty());
        assert!(
            format_document(
                source,
                &result,
                PositionEncoding::Utf16,
                GroupingStyle::default()
            )
            .is_none()
        );
    }

    // --- surface_cleanup_edits regression tests -----------------------

    /// CRLF line endings must survive surface cleanup verbatim — only
    /// trailing ASCII space/tab is stripped, never '\r'.
    #[test]
    fn surface_cleanup_preserves_crlf() {
        let source = "first\r\nsecond  \r\nthird\t\r\n";
        let edits = surface_cleanup_edits(source, PositionEncoding::Utf16)
            .expect("trailing whitespace requires edits");
        let after = apply(source, &edits);
        assert!(after.contains("first\r\n"), "first CRLF gone: {after:?}");
        assert!(after.contains("second\r\n"), "second CRLF gone: {after:?}");
        assert!(after.contains("third\r\n"), "third CRLF gone: {after:?}");
        assert!(!after.contains("  \r\n"));
        assert!(!after.contains("\t\r\n"));
    }

    /// A one-letter currency is a token only before a space, a tab or a
    /// `\n`: trimming the blank between it and a CRLF's `\r` (or the end of
    /// the file) made it an invalid token. One blank is kept there; before a
    /// plain `\n` the trim is unchanged.
    #[test]
    fn test_surface_cleanup_keeps_a_blank_after_a_line_final_lone_capital() {
        let cases = [
            (
                "@@@ junk\n  Assets:A  0 G  \r\n",
                "@@@ junk\n  Assets:A  0 G \r\n",
            ),
            ("@@@ junk\n  Assets:A  0 G\t", "@@@ junk\n  Assets:A  0 G "),
            (
                "@@@ junk\n  Assets:A  0 G  \n",
                "@@@ junk\n  Assets:A  0 G\n",
            ),
        ];
        for (source, want) in cases {
            let edits = surface_cleanup_edits(source, PositionEncoding::Utf16)
                .expect("trailing blanks require an edit");
            let after = apply(source, &edits);
            assert_eq!(after, want, "{source:?}");
            assert_eq!(
                parse(&after).errors.len(),
                parse(source).errors.len(),
                "{after:?}"
            );
        }
    }

    /// A valid CRLF document whose lines end in a one-letter currency
    /// (`G \r\n`; `G\r\n` is an invalid token, here as in bean-check 3.2.3)
    /// formats to its canonical form, CRLF and the blank before each `\r`
    /// kept. The formatter, asked for CRLF, wrote `G\r\n`, its certifier
    /// found the output broken, and kept the whole document as written: a
    /// format request on it returned no edits at all.
    #[test]
    fn test_handle_formatting_crlf_keeps_a_blank_after_a_one_letter_currency() {
        let source = "2024-01-01 open  Assets:Cash  G \r\n\
                      2024-01-01 open Assets:Broker\r\n\
                      2024-01-01 commodity G \r\n\
                      \r\n\
                      2024-01-02 * \"buy\"\r\n\
                      \x20 Assets:Broker 1 X {1 G , 2024-01-01}\r\n\
                      \x20 Assets:Cash   -1 G \r\n";
        let result = parse(source);
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        let edits = handle_formatting(
            &params(),
            source,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("the misaligned document must be formatted");
        assert_well_formed(&edits);
        let after = apply(source, &edits);
        assert_eq!(
            after,
            "2024-01-01 open Assets:Cash G \r\n\
             2024-01-01 open Assets:Broker\r\n\
             2024-01-01 commodity G \r\n\
             \r\n\
             2024-01-02 * \"buy\"\r\n\
             \x20 Assets:Broker   1 X {1 G , 2024-01-01}\r\n\
             \x20 Assets:Cash    -1 G \r\n"
        );
        let reparsed = parse(&after);
        assert!(reparsed.errors.is_empty(), "{:?}", reparsed.errors);
        // A fixed point: formatting the result changes nothing.
        assert!(
            handle_formatting(
                &params(),
                &after,
                &reparsed,
                PositionEncoding::Utf16,
                GroupingStyle::default(),
            )
            .is_none()
        );
    }

    /// Tabs inside string literals (i.e., NOT in the leading indent) must
    /// not be touched.
    #[test]
    fn surface_cleanup_only_replaces_leading_tabs() {
        let source = "\t2024-01-01 open Assets:Bank \"col1\tcol2\"\n";
        let edits = surface_cleanup_edits(source, PositionEncoding::Utf16)
            .expect("leading tab requires an edit");
        let after = apply(source, &edits);
        assert!(!after.starts_with('\t'));
        assert!(after.starts_with("  "));
        assert!(
            after.contains("col1\tcol2"),
            "tab inside string literal was clobbered: {after:?}"
        );
    }

    #[test]
    fn surface_cleanup_noop_on_canonical_input() {
        let source = "2024-01-01 open Assets:Bank USD\n";
        assert!(surface_cleanup_edits(source, PositionEncoding::Utf16).is_none());
    }

    /// Regression for the deep-review finding: the previous
    /// state-machine implementation of minimal_diff_edits anchored
    /// pure-insert hunks at a stale byte cursor, so a formatter that
    /// inserts a line between two unchanged lines (e.g., a blank
    /// separator, an appended directive, a trailing newline) corrupted
    /// the buffer. This test pins the byte-correctness of pure
    /// insertions via similar's DiffOp byte ranges.
    #[test]
    fn pure_insert_between_unchanged_lines_lands_at_correct_byte() {
        let source = "a\nb\n";
        let formatted = "a\nX\nb\n";
        let edits = minimal_diff_edits(source, formatted, PositionEncoding::Utf16);
        let after = apply(source, &edits);
        assert_eq!(
            after, formatted,
            "pure insert anchored at wrong byte: {edits:?}"
        );
    }

    #[test]
    fn pure_insert_at_eof_lands_at_correct_byte() {
        let source = "a\nb\n";
        let formatted = "a\nb\nc\n";
        let edits = minimal_diff_edits(source, formatted, PositionEncoding::Utf16);
        let after = apply(source, &edits);
        assert_eq!(
            after, formatted,
            "EOF insert anchored at wrong byte: {edits:?}"
        );
    }

    #[test]
    fn two_separate_inserts_each_at_correct_byte() {
        let source = "a\nb\nc\n";
        let formatted = "a\nX\nb\nY\nc\n";
        let edits = minimal_diff_edits(source, formatted, PositionEncoding::Utf16);
        let after = apply(source, &edits);
        assert_eq!(after, formatted, "multi-insert anchored wrong: {edits:?}");
    }

    /// Sub-line precision: when a single byte changes inside one line,
    /// the emitted edit is narrowed to that byte range only — cursors,
    /// inline diagnostics, and CodeLens positions outside the changed
    /// bytes survive the format.
    #[test]
    fn sub_line_precision_for_single_byte_change() {
        let source = "  Assets:Bank  -5.00 USD\n";
        let formatted = "  Assets:Bank  -6.00 USD\n";
        let edits = minimal_diff_edits(source, formatted, PositionEncoding::Utf16);
        assert_eq!(edits.len(), 1, "{edits:?}");
        let edit = &edits[0];
        assert_eq!(
            edit.new_text, "6",
            "should narrow to the changed digit, got new_text={:?}",
            edit.new_text
        );
        // The replaced range must be exactly the one byte at "5".
        assert_eq!(edit.range.start.line, 0);
        assert_eq!(edit.range.end.line, 0);
        assert_eq!(edit.range.end.character - edit.range.start.character, 1);
        let after = apply(source, &edits);
        assert_eq!(after, formatted);
    }

    /// Regression for the deep-review finding (#15): pin similar's
    /// granularity assumption. A line replacement should produce ONE
    /// edit, not Delete+Insert. If a future similar bump changes the
    /// compact pass, this test surfaces the regression so the consumer
    /// can adapt rather than silently double the per-hunk edit count.
    #[test]
    fn similar_compact_pass_keeps_replacements_atomic() {
        // Source and formatted differ only on one line out of three;
        // similar's compact pass should emit one DiffOp::Replace, not
        // a Delete+Insert pair.
        use similar::{DiffTag, TextDiff};
        let source = "alpha\nbeta\ngamma\n";
        let formatted = "alpha\nBETA\ngamma\n";
        let diff = TextDiff::from_lines(source, formatted);
        let non_equal: Vec<_> = diff
            .ops()
            .iter()
            .filter(|op| op.tag() != DiffTag::Equal)
            .collect();
        assert_eq!(
            non_equal.len(),
            1,
            "expected exactly one non-Equal op; similar's compact pass changed semantics: {non_equal:?}"
        );
        assert_eq!(non_equal[0].tag(), DiffTag::Replace);
    }
}

#[cfg(test)]
mod grouping_tests {
    use super::*;
    use rustledger_core::DisplayContext;
    use rustledger_parser::parse;

    fn params() -> DocumentFormattingParams {
        serde_json::from_value(serde_json::json!({
            "textDocument": { "uri": "file:///t.beancount" },
            "options": { "tabSize": 2, "insertSpaces": true }
        }))
        .expect("params")
    }

    fn apply(source: &str, edits: &[TextEdit]) -> String {
        let mut out = source.to_string();
        let mut sorted = edits.to_vec();
        sorted.sort_by_key(|e| (e.range.start.line, e.range.start.character));
        for edit in sorted.iter().rev() {
            let idx = |line: u32, ch: u32| -> usize {
                let mut off = 0usize;
                for (n, l) in out.split('\n').enumerate() {
                    if n as u32 == line {
                        return off + ch as usize;
                    }
                    off += l.len() + 1;
                }
                out.len()
            };
            let s = idx(edit.range.start.line, edit.range.start.character);
            let e = idx(edit.range.end.line, edit.range.end.character);
            out.replace_range(s..e, &edit.new_text);
        }
        out
    }

    const SOURCE: &str = "2020-01-02 * \"x\"\n  Assets:Local  1234567.89 IQD\n  Equity:Opening\n";

    /// Format-on-save honors the ledger's `render_commas`.
    ///
    /// The #1892 reporter edits in VS Code, so the CLI's `--ledger` flag alone
    /// would not have reached them: format-on-save kept stripping the
    /// separators they had typed.
    #[test]
    fn format_on_save_groups_when_the_ledger_asks() {
        let mut ctx = DisplayContext::new();
        ctx.set_render_commas(true);
        let style = GroupingStyle::from_context(&ctx);

        let result = parse(SOURCE);
        let edits = handle_formatting(&params(), SOURCE, &result, PositionEncoding::Utf16, style)
            .expect("grouping changes the buffer, so there must be edits");
        let after = apply(SOURCE, &edits);
        assert!(
            after.contains("1,234,567.89 IQD"),
            "expected grouped output, got:\n{after}"
        );
        // Idempotent: formatting the grouped buffer again is a no-op.
        let reparsed = parse(&after);
        assert!(
            handle_formatting(&params(), &after, &reparsed, PositionEncoding::Utf16, style)
                .is_none(),
            "grouped output must already be canonical under the same style"
        );
    }

    /// The default style is unchanged — separators are stripped, exactly as
    /// before this feature existed.
    #[test]
    fn the_default_style_still_strips_separators() {
        let grouped = "2020-01-02 * \"x\"\n  Assets:Local  1,234,567.89 IQD\n  Equity:Opening\n";
        let result = parse(grouped);
        let edits = handle_formatting(
            &params(),
            grouped,
            &result,
            PositionEncoding::Utf16,
            GroupingStyle::default(),
        )
        .expect("stripping changes the buffer");
        let after = apply(grouped, &edits);
        assert!(
            after.contains("1234567.89 IQD") && !after.contains(','),
            "default style strips: {after}"
        );
    }

    /// Grouped output must still align its currency column.
    ///
    /// `format_document`'s fast path reuses the alignment cached on
    /// `ParseResult`, which was measured UNGROUPED. Reusing it here would put
    /// the currency column three characters off per separator.
    #[test]
    fn grouped_output_is_still_aligned() {
        let source =
            "2020-01-02 * \"x\"\n  Assets:Local  1234567.89 IQD\n  Assets:Other  1.00 IQD\n";
        let mut ctx = DisplayContext::new();
        ctx.set_render_commas(true);
        let style = GroupingStyle::from_context(&ctx);

        let result = parse(source);
        let edits = handle_formatting(&params(), source, &result, PositionEncoding::Utf16, style)
            .expect("edits");
        let after = apply(source, &edits);

        let cols: Vec<usize> = after
            .lines()
            .filter(|l| l.contains("IQD"))
            .map(|l| l.find("IQD").expect("IQD"))
            .collect();
        assert_eq!(cols.len(), 2, "two posting lines: {after}");
        assert_eq!(
            cols[0], cols[1],
            "currency column must line up under grouping:\n{after}"
        );
    }

    /// `minimal_diff_edits` as it was before it dropped its ropes: line
    /// offsets from a `ropey::Rope` per text (`cr_lines`, so the same line
    /// breaks as similar's), positions from a `LineIndex`. The oracle the
    /// current implementation must match edit for edit.
    fn minimal_diff_edits_with_ropes(
        source: &str,
        formatted: &str,
        encoding: PositionEncoding,
    ) -> Vec<TextEdit> {
        use similar::{DiffTag, TextDiff};

        fn line_idx_to_byte(rope: &ropey::Rope, line: usize) -> usize {
            if line >= rope.len_lines() {
                rope.len_bytes()
            } else {
                rope.line_to_byte(line)
            }
        }

        let src_rope = ropey::Rope::from_str(source);
        let fmt_rope = ropey::Rope::from_str(formatted);
        let diff = TextDiff::from_lines(source, formatted);
        let src_index = LineIndex::new(source, encoding);
        let mut edits = Vec::new();
        for op in diff.ops() {
            if op.tag() == DiffTag::Equal {
                continue;
            }
            let old = op.old_range();
            let new = op.new_range();
            let src_start = line_idx_to_byte(&src_rope, old.start);
            let src_end = line_idx_to_byte(&src_rope, old.end);
            let fmt_start = line_idx_to_byte(&fmt_rope, new.start);
            let fmt_end = line_idx_to_byte(&fmt_rope, new.end);
            let (sub_start, sub_end, sub_new) = narrow_single_line_replace(
                &source[src_start..src_end],
                &formatted[fmt_start..fmt_end],
            );
            if sub_start == sub_end && sub_new.is_empty() {
                continue;
            }
            let (sl, sc) = src_index.offset_to_position(src_start + sub_start);
            let (el, ec) = src_index.offset_to_position(src_start + sub_end);
            edits.push(TextEdit {
                range: Range {
                    start: Position::new(sl, sc),
                    end: Position::new(el, ec),
                },
                new_text: sub_new.to_string(),
            });
        }
        edits
    }

    /// A text of lines drawn from a small alphabet (so two of them share
    /// lines and the diff has Equal runs to skip), with every line break
    /// similar and `LineIndex` handle differently (LF, CRLF, bare CR, none
    /// at the end), non-ASCII text (2-, 3- and 4-byte UTF-8; a surrogate
    /// pair in UTF-16), a BOM, and the empty text.
    fn diff_text() -> impl proptest::strategy::Strategy<Value = String> {
        use proptest::prelude::*;
        let line = prop::sample::select(vec![
            "",
            "2024-01-01 open Assets:Bank",
            "  Assets:Bank  1.00 USD",
            "  Assets:Bank    1.00 USD",
            "  Expenses:Café  -1.00 USD",
            "  Expenses:Café -1.00 USD",
            "; 生活 🍕 note",
            ";  生活 🍕 note ",
            "\u{FEFF}2024-01-01 * \"x\"",
            "2024-01-01 * \"x\"",
            "\t",
        ]);
        let eol = prop::sample::select(vec!["\n", "\n", "\r\n", "\r", ""]);
        prop::collection::vec((line, eol), 0..24)
            .prop_map(|parts| parts.into_iter().map(|(l, e)| format!("{l}{e}")).collect())
    }

    proptest::proptest! {
        #![proptest_config(rustledger_proptest::config!(512))]

        /// The rope-free diff emits exactly the edits the rope-based one
        /// did, in both encodings, and they turn `source` into `formatted`.
        #[test]
        fn minimal_diff_edits_match_the_rope_oracle(
            source in diff_text(),
            formatted in diff_text(),
        ) {
            for encoding in [PositionEncoding::Utf16, PositionEncoding::Utf8] {
                let edits = minimal_diff_edits(&source, &formatted, encoding);
                proptest::prop_assert_eq!(
                    &edits,
                    &minimal_diff_edits_with_ropes(&source, &formatted, encoding)
                );
                let applied = apply_edits(&source, &edits, encoding);
                proptest::prop_assert_eq!(applied.as_deref(), Some(formatted.as_str()));
            }
        }
    }
}
