//! rledger's deliberate parse-error differences from beancount 3.2.3, as
//! [`DeviationOverlay`]s over the beancount reference oracle.
//!
//! Each overlay is documented in `docs/reference/compatibility.md`, under
//! "Parse-Error Differences", in the section its
//! [`compatibility_section`](DeviationOverlay::compatibility_section) names.
//! None changes what rledger reports by itself: each says where the
//! reference's verdict does not apply, so that the reconciler keeps rledger's
//! behavior there.

use std::cell::{Cell, RefCell};

use super::lexer::Lexeme;
use crate::ParseError;
use crate::cst::oracle::{DeviationOverlay, LineIndex, Reference, SlotKind};

/// The UTF-8 encoding of U+FEFF.
const BOM: &[u8] = b"\xEF\xBB\xBF";

/// rledger strips a UTF-8 BOM at byte 0 and accepts the file; beancount reads
/// it as the start of an invalid token. The reference starts reading after
/// it.
pub(super) struct ByteZeroBom;

impl DeviationOverlay<Lexeme> for ByteZeroBom {
    fn name(&self) -> &'static str {
        "byte-0-bom"
    }
    fn compatibility_section(&self) -> &'static str {
        "p1-a-bom-at-the-start-of-the-file"
    }
    fn input_start(&self, src: &str) -> usize {
        if src.as_bytes().starts_with(BOM) {
            BOM.len()
        } else {
            0
        }
    }
}

/// beancount reports a syntax error whose lookahead is an end of line on the
/// line after it (bison takes the lexer's line, which has counted the `\n`);
/// rledger reports it on the line whose statement fails there (#2993).
pub(super) struct EolErrorOnFailingLine;

impl DeviationOverlay<Lexeme> for EolErrorOnFailingLine {
    fn name(&self) -> &'static str {
        "eol-error-on-failing-line"
    }
    fn compatibility_section(&self) -> &'static str {
        "p2-an-error-at-the-end-of-a-line"
    }
    fn transform_reference(&self, src: &str, reference: &mut Reference) {
        for slot in &mut reference.slots {
            if slot.kind == SlotKind::Syntax
                && src.as_bytes().get(slot.span.start) == Some(&b'\n')
                && slot.span.len() == 1
            {
                // An EOL token carries the number of the line after it.
                slot.line = slot.line.saturating_sub(1).max(1);
            }
        }
    }
}

/// beancount's builder reports a tag or link line after a transaction's first
/// posting on the transaction's header line; rledger reports it on the tag
/// line, where the mistake is (#2575). It is no syntax error to the
/// reference, so the diagnostic stands as rledger's own.
pub(super) struct TagsAfterFirstPosting;

impl DeviationOverlay<Lexeme> for TagsAfterFirstPosting {
    fn name(&self) -> &'static str {
        "tags-after-first-posting"
    }
    fn compatibility_section(&self) -> &'static str {
        "p4-a-tag-line-after-the-first-posting"
    }
    fn claim_own_errors(
        &self,
        _src: &str,
        errors: &[ParseError],
        _reference: &Reference,
        own: &mut [bool],
    ) {
        for (e, own) in errors.iter().zip(own.iter_mut()) {
            if e.check == Some(crate::EntryCheck::TagsAfterFirstPosting) {
                *own = true;
            }
        }
    }
}

/// rledger reads a line of blanks and a `;` comment after a gap (a blank
/// line, a column-0 comment or a line beancount's lexer skips, or the top of
/// the file; other such lines between) as a comment; beancount reports
/// `unexpected INDENT` there. rledger does not report that error, but follows
/// beancount's recovery from it (`  ; c` then `  $x` is one error, on the `$x`
/// line), so the overlay drops the slot and keeps the recovery.
#[derive(Default)]
pub(super) struct IndentedCommentAfterGap {
    /// The start of the last line found to follow a gap, and the answer: the
    /// walks back over consecutive indented comments stop there, so they stay
    /// linear over a whole file.
    last: Cell<Option<(usize, bool)>>,
}

impl IndentedCommentAfterGap {
    /// Whether `line` (without its `\n`) is a gap.
    fn is_gap(line: &[u8]) -> bool {
        if line.iter().all(|&c| matches!(c, b' ' | b'\t' | b'\r')) || line.first() == Some(&b';') {
            return true;
        }
        let tag = |c: u8| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_' | b'/' | b'.');
        match line {
            [b'#', second, ..] => !tag(*second),
            [first, _, ..] => matches!(first, b'*' | b':' | b'!' | b'&' | b'?' | b'%'),
            _ => false,
        }
    }

    /// Whether the line starting at `start` is blanks then a `;` comment.
    fn is_indented_comment(b: &[u8], start: usize) -> bool {
        let rest = b.get(start..).unwrap_or_default();
        let n = rest
            .iter()
            .take_while(|&&c| matches!(c, b' ' | b'\t'))
            .count();
        n > 0 && rest.get(n) == Some(&b';')
    }

    /// Whether the line starting at `start` follows a gap, walking back over
    /// indented comment lines.
    fn after_gap(&self, b: &[u8], start: usize) -> bool {
        let mut at = start;
        let answer = loop {
            if at == 0 {
                break true;
            }
            if let Some((line, gap)) = self.last.get()
                && line == at
                && at != start
            {
                break gap;
            }
            let prev_end = at - 1;
            let prev_start = b[..prev_end]
                .iter()
                .rposition(|&c| c == b'\n')
                .map_or(0, |i| i + 1);
            if !Self::is_indented_comment(b, prev_start) {
                break Self::is_gap(&b[prev_start..prev_end]);
            }
            at = prev_start;
        };
        self.last.set(Some((start, answer)));
        answer
    }
}

impl DeviationOverlay<Lexeme> for IndentedCommentAfterGap {
    fn name(&self) -> &'static str {
        "indented-comment-after-gap"
    }
    fn compatibility_section(&self) -> &'static str {
        "p5-an-indented-comment-after-a-gap"
    }
    fn transform_reference(&self, src: &str, reference: &mut Reference) {
        let b = src.as_bytes();
        reference.slots.retain(|s| {
            let at_line_start = s.span.start == 0 || b.get(s.span.start - 1) == Some(&b'\n');
            !(s.kind == SlotKind::Syntax
                && at_line_start
                && s.span.start < s.span.end
                && Self::is_indented_comment(b, s.span.start)
                && self.after_gap(b, s.span.start))
        });
    }
}

/// On an indented line no entry continues (an orphan, after a gap), beancount
/// reports its indent and then each invalid token; where the line's first
/// token is an invalid one holding a BOM, rledger's BOM diagnostic (`P0026`)
/// names that token and stands for both, so the overlay drops the indent's
/// slot and keeps the token's, which `P0026` fills. The rest of the line is
/// held to the reference as any line is (#3233: the overlay used to claim the
/// whole line, so every other diagnostic of rledger's there stood too, an
/// invalid token beancount reads as a blank or an account it reads as one).
/// After a directive that takes no indented lines (`option`, `pushtag`),
/// rledger reports both, as beancount does, and the slot stays.
///
/// The parity harness (`scripts/compat-parse-error-parity.py`,
/// `bom_orphan_lines`) drops the same indent error from beancount's side,
/// from beancount's own output: the two must agree, or the harness reports
/// the line.
pub(super) struct BomOrphanLine;

impl BomOrphanLine {
    /// The indices in `reference.slots` (over `src`, which the reference
    /// read whole) of an orphan line's indent error followed right away by an
    /// invalid token holding a BOM.
    fn indent_slots(src: &str, reference: &Reference) -> Vec<usize> {
        let b = src.as_bytes();
        let holds_bom = |r: &std::ops::Range<usize>| {
            b.get(r.clone())
                .is_some_and(|t| t.windows(BOM.len()).any(|w| w == BOM))
        };
        let gaps = IndentedCommentAfterGap::default();
        let mut out = Vec::new();
        for (i, s) in reference.slots.iter().enumerate() {
            let at_indent = s.kind == SlotKind::Syntax
                && s.span.start < s.span.end
                && (s.span.start == 0 || b.get(s.span.start - 1) == Some(&b'\n'))
                && matches!(b.get(s.span.start), Some(b' ' | b'\t'));
            if at_indent
                && let Some(next) = reference.slots.get(i + 1)
                && next.line == s.line
                && next.kind == SlotKind::Lexical
                && next.span.start == s.span.end
                && holds_bom(&next.span)
                && gaps.after_gap(b, s.span.start)
            {
                out.push(i);
            }
        }
        out
    }

    /// The 1-based lines of those indent errors.
    #[cfg(test)]
    fn lines(src: &str, reference: &Reference) -> Vec<u32> {
        Self::indent_slots(src, reference)
            .into_iter()
            .map(|i| reference.slots[i].line)
            .collect()
    }
}

impl DeviationOverlay<Lexeme> for BomOrphanLine {
    fn name(&self) -> &'static str {
        "bom-orphan-line"
    }
    fn compatibility_section(&self) -> &'static str {
        "p6-a-bom-on-an-orphan-indented-line"
    }
    fn transform_reference(&self, src: &str, reference: &mut Reference) {
        let drop = Self::indent_slots(src, reference);
        if drop.is_empty() {
            return;
        }
        let mut k = 0;
        let mut i = 0;
        reference.slots.retain(|_| {
            let keep = drop.get(k) != Some(&i);
            k += usize::from(!keep);
            i += 1;
            keep
        });
    }
}

/// beancount's lexer reads a word holding a BOM, with a `:` in it, as an
/// account (`LEXICAL.md` rule 11 takes any UTF-8 character, a BOM included):
/// its parser reports nothing there, and its builder's `Invalid account name`
/// (a root holding a BOM is no account type) is a load-time error to rledger.
/// rledger reports the mid-file BOM (`P0026`) once on such a line, however
/// many BOMs or accounts it holds. On a line the reference reports nothing
/// on, the first account its parser reads (shifts, not discards) holding a
/// BOM gets a stand-in slot: rledger's BOM diagnostic there stands, and the
/// line's other syntax diagnostics go.
#[derive(Default)]
pub(super) struct BomInAccount {
    /// What [`DeviationOverlay::observe_token`] recorded of the reference's
    /// token stream, for `transform_reference`.
    observed: RefCell<Observed>,
}

/// The reference's tokens [`BomInAccount`] reads, recorded as it lexed.
#[derive(Default)]
enum Observed {
    /// No stream was observed: `transform_reference` lexes the text itself.
    #[default]
    Nothing,
    /// The text holds no BOM, so no account does.
    NoBom,
    /// The accounts holding a BOM, in order.
    Accounts(Vec<Lexeme>),
}

impl BomInAccount {
    /// Whether `l` is an account token holding a BOM.
    fn holds_bom(b: &[u8], l: Lexeme) -> bool {
        l.tok == super::tables::Tok::Account
            && b.get(l.start as usize..l.end as usize)
                .is_some_and(|t| t.windows(BOM.len()).any(|w| w == BOM))
    }
}

impl DeviationOverlay<Lexeme> for BomInAccount {
    fn name(&self) -> &'static str {
        "bom-in-account"
    }
    fn compatibility_section(&self) -> &'static str {
        "p11-a-bom-in-an-account"
    }
    fn observes_tokens(&self, src: &str) -> bool {
        let holds = src.as_bytes().windows(BOM.len()).any(|w| w == BOM);
        *self.observed.borrow_mut() = if holds {
            Observed::Accounts(Vec::new())
        } else {
            Observed::NoBom
        };
        holds
    }
    fn observe_token(&self, src: &str, token: &Lexeme) {
        if Self::holds_bom(src.as_bytes(), *token)
            && let Observed::Accounts(accounts) = &mut *self.observed.borrow_mut()
        {
            accounts.push(*token);
        }
    }
    fn transform_reference(&self, src: &str, reference: &mut Reference) {
        let b = src.as_bytes();
        // The reference's own token stream, recorded as it lexed (the same
        // a fresh lexer over `src` yields); lexed here only if it was not.
        let accounts = match std::mem::take(&mut *self.observed.borrow_mut()) {
            Observed::Accounts(accounts) => accounts,
            Observed::NoBom => return,
            Observed::Nothing => {
                if !b.windows(BOM.len()).any(|w| w == BOM) {
                    return;
                }
                super::lexer::Lexer::new(b)
                    .filter(|l| Self::holds_bom(b, *l))
                    .collect()
            }
        };
        if accounts.is_empty() {
            return;
        }
        let mut lines_with_slots: Vec<u32> = reference.slots.iter().map(|s| s.line).collect();
        lines_with_slots.sort_unstable();
        // A line the reference's recovery consumed something on, or that a
        // statement its recovery started holds, takes its verdict, as every
        // quiet line does.
        let quiet = reference.quiet_lines(reference.line_index(src));
        let discarded = &reference.discarded;
        let mut added = Vec::new();
        let mut last_line = 0;
        for l in accounts {
            if l.line == last_line {
                continue;
            }
            let span = l.start as usize..l.end as usize;
            // Discarded ranges are sorted and merged: a token is wholly in
            // one or in none.
            let k = discarded.partition_point(|r| r.end <= span.start);
            let read = discarded.get(k).is_none_or(|r| r.start > span.start);
            if read
                && lines_with_slots.binary_search(&l.line).is_err()
                && quiet.binary_search(&l.line).is_err()
            {
                last_line = l.line;
                added.push(crate::cst::oracle::Slot {
                    span,
                    line: l.line,
                    kind: SlotKind::StandIn,
                    message: "a mid-file BOM in an account".to_string(),
                });
            }
        }
        if !added.is_empty() {
            reference.slots.extend(added);
            reference.slots.sort_by_key(|s| s.span.start);
        }
    }
}

/// beancount drops an entry whose next column-0 line starts with an invalid
/// token (its parser still waits for the entry's indented lines there), or
/// whose own lines hold a syntax error, and with it the builder's errors;
/// rledger keeps the entry under error recovery (#2932), and those errors
/// with it. In the reduction trace, an entry of the first kind counts as
/// built (its push or pop takes effect). The builder's errors themselves
/// stand whatever the reference says, on either kind of entry: `classify`
/// makes them [`ErrorClass::Other`](crate::cst::oracle::ErrorClass::Other).
/// The parity harness leaves them out on an entry beancount drops
/// (`keep_rledger_errors` in `scripts/compat-parse-error-parity.py`).
pub(super) struct KeptEntries;

impl DeviationOverlay<Lexeme> for KeptEntries {
    fn name(&self) -> &'static str {
        "kept-entries"
    }
    fn compatibility_section(&self) -> &'static str {
        "p7-an-entry-beancount-drops-for-a-syntax-error"
    }
    fn transform_reference(&self, src: &str, reference: &mut Reference) {
        let b = src.as_bytes();
        for s in &mut reference.statements {
            let at = s.end;
            let at_column_0 = at > 0
                && b.get(at - 1) == Some(&b'\n')
                && b.get(at).is_some_and(|c| !matches!(c, b' ' | b'\t'));
            if !s.built && at_column_0 {
                s.built = true;
            }
        }
    }
}

/// rledger supports cost merging (`{*}`), which beancount's builder refuses
/// ("Cost merging is not supported yet"). That is no syntax error to the
/// reference either (its grammar takes `*` in a cost), so this overlay has no
/// hook: it keeps the list of deviations complete, and its test pins that the
/// reference reports nothing there.
pub(super) struct CostMerge;

impl DeviationOverlay<Lexeme> for CostMerge {
    fn name(&self) -> &'static str {
        "cost-merge"
    }
    fn compatibility_section(&self) -> &'static str {
        "p8-cost-merging"
    }
}

/// An arithmetic expression that cannot be evaluated (a division by zero,
/// an overflow) is rledger's own error, reported where it is. beancount
/// crashes or garbles its token stream there (a division by zero replaces the
/// next token with a lexer error), a bug rledger does not copy (Python
/// compatibility policy: fixable). rledger words a malformed expression the
/// same way; that one is a syntax error to the reference too, so only an
/// expression on a line the reference reads without a syntax error is
/// claimed. Told by its `number_error`, never by its wording.
pub(super) struct DivideByZero;

impl DeviationOverlay<Lexeme> for DivideByZero {
    fn name(&self) -> &'static str {
        "divide-by-zero"
    }
    fn compatibility_section(&self) -> &'static str {
        "p9-an-expression-that-cannot-be-evaluated"
    }
    fn claim_own_errors(
        &self,
        src: &str,
        errors: &[ParseError],
        reference: &Reference,
        own: &mut [bool],
    ) {
        // The line index, the quiet lines and the lines with syntax slots
        // (sorted), built once on the first such error.
        let mut index: Option<(&LineIndex, Vec<u32>, Vec<u32>)> = None;
        for (e, own) in errors.iter().zip(own.iter_mut()) {
            if e.number_error == Some(crate::NumberError::UnevaluableExpression) {
                let (lines, quiet, syntax) = index.get_or_insert_with(|| {
                    let lines = reference.line_index(src);
                    let quiet = reference.quiet_lines(lines);
                    let mut syntax: Vec<u32> = reference
                        .slots
                        .iter()
                        .filter(|s| s.kind == SlotKind::Syntax)
                        .map(|s| s.line)
                        .collect();
                    syntax.sort_unstable();
                    (lines, quiet, syntax)
                });
                let line = lines.line_of(e.span.start());
                // Not in beancount's recovery either: it evaluates nothing
                // there.
                *own = quiet.binary_search(&line).is_err() && syntax.binary_search(&line).is_err();
            }
        }
    }
}

/// A number beyond the ~28 significant digits rledger's decimal type holds is
/// rledger's own error (beancount's decimals are arbitrary precision), in
/// every place a number stands: an amount, a price, a cost, a balance and its
/// tolerance, a metadata, `custom` or `pushmeta` value. Told by its
/// `number_error`, never by its wording.
///
/// Claimed only on a line beancount reads and reports nothing on. On a line
/// beancount reports, its errors there are the line's, and the reconciler
/// pairs them with rledger's diagnostics on their tokens (an invalid token
/// after the number keeps its name); on a line its recovery skips, it reads
/// no number either.
pub(super) struct DecimalPrecision;

impl DeviationOverlay<Lexeme> for DecimalPrecision {
    fn name(&self) -> &'static str {
        "decimal-precision"
    }
    fn compatibility_section(&self) -> &'static str {
        "p10-numbers-beyond-28-digits"
    }
    fn claim_own_errors(
        &self,
        src: &str,
        errors: &[ParseError],
        reference: &Reference,
        own: &mut [bool],
    ) {
        // The line index, the quiet lines and the lines with slots (sorted),
        // built once on the first such error.
        let mut index: Option<(LineIndex, Vec<u32>, Vec<u32>)> = None;
        for (e, own) in errors.iter().zip(own.iter_mut()) {
            if e.number_error == Some(crate::NumberError::BeyondPrecision) {
                let (lines, quiet, reported) = index.get_or_insert_with(|| {
                    let lines = LineIndex::new(src);
                    let quiet = reference.quiet_lines(&lines);
                    let mut reported: Vec<u32> = reference
                        .slots
                        .iter()
                        .filter(|s| s.kind != SlotKind::StandIn)
                        .map(|s| s.line)
                        .collect();
                    reported.sort_unstable();
                    (lines, quiet, reported)
                });
                let line = lines.line_of(e.span.start());
                *own =
                    quiet.binary_search(&line).is_err() && reported.binary_search(&line).is_err();
            }
        }
    }
}

/// Every overlay, constructed for one parse (some keep per-parse state).
#[derive(Default)]
pub(super) struct Overlays {
    indented_comment: IndentedCommentAfterGap,
    bom_in_account: BomInAccount,
}

impl Overlays {
    pub(super) fn new() -> Self {
        Self::default()
    }

    /// In the order they apply.
    pub(super) fn all(&self) -> Vec<&dyn DeviationOverlay<Lexeme>> {
        vec![
            &ByteZeroBom,
            &EolErrorOnFailingLine,
            &TagsAfterFirstPosting,
            &self.indented_comment,
            &BomOrphanLine,
            &self.bom_in_account,
            &KeptEntries,
            &CostMerge,
            &DivideByZero,
            &DecimalPrecision,
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::super::reference;
    use super::*;
    use crate::ParseErrorKind;

    const COMPATIBILITY_MD: &str =
        include_str!("../../../../../../docs/reference/compatibility.md");

    /// The GitHub anchor of a markdown heading.
    fn anchor(heading: &str) -> String {
        heading
            .trim()
            .to_lowercase()
            .chars()
            .filter_map(|c| match c {
                ' ' => Some('-'),
                c if c.is_alphanumeric() || c == '-' || c == '_' => Some(c),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn test_overlays_cite_existing_compatibility_sections() {
        let anchors: Vec<String> = COMPATIBILITY_MD
            .lines()
            .filter_map(|l| l.strip_prefix("### "))
            .map(anchor)
            .collect();
        let set = Overlays::new();
        let mut names = Vec::new();
        for o in set.all() {
            assert!(
                anchors.iter().any(|a| a == o.compatibility_section()),
                "overlay `{}` cites `#{}`, which is no section of docs/reference/compatibility.md",
                o.name(),
                o.compatibility_section()
            );
            assert!(
                !names.contains(&o.name()),
                "duplicate overlay name {}",
                o.name()
            );
            names.push(o.name());
        }
    }

    fn slot_lines(src: &str) -> Vec<u32> {
        reference(src, false).slots.iter().map(|s| s.line).collect()
    }

    #[test]
    fn test_byte_zero_bom_is_not_read() {
        assert_eq!(
            slot_lines("\u{feff}2024-01-01 open Assets:A\n"),
            [] as [u32; 0]
        );
        assert_eq!(slot_lines("x\u{feff}\n"), [1]);
    }

    /// A second BOM at byte 3 starts line 1 as a BOM starts any later line,
    /// and line 1 reports the BOM's `P0026` for the token beancount reads from
    /// it, as a later line does, with as many errors (bean-check 3.2.3:
    /// `Invalid token: '<BOM><BOM>*x'`, one error, on either line). Line 1
    /// named `x` (`unexpected input: invalid token 'x'`).
    #[test]
    fn test_byte_zero_bom_then_a_second_reports_line_1_as_a_later_line() {
        for rest in [
            "*x",
            "$x",
            "x",
            ";x",
            "*x y",
            "* h x",
            "2024-01-01 open Assets:A",
        ] {
            let first = format!("\u{feff}\u{feff}{rest}\n2024-01-01 open Assets:B\n");
            let later = format!("2024-01-01 open Assets:B\n\u{feff}\u{feff}{rest}\n");
            let kinds = |src: &str| -> Vec<ParseErrorKind> {
                crate::parse(src)
                    .errors
                    .into_iter()
                    .map(|e| e.kind)
                    .collect()
            };
            assert_eq!(kinds(&first).len(), kinds(&later).len(), "{rest:?}");
            assert_eq!(
                kinds(&first).first(),
                Some(&ParseErrorKind::BomInDirectiveBody),
                "{rest:?}"
            );
        }
    }

    #[test]
    fn test_eol_error_moves_to_the_failing_line() {
        assert_eq!(slot_lines("\noption \"a\"\n"), [2]);
        // At the end of the input the error is on the statement's line.
        assert_eq!(slot_lines("\noption \"a\""), [2]);
    }

    #[test]
    fn test_indented_comment_after_a_gap_is_a_comment() {
        // After a byte-0 BOM, the first line starts after it.
        assert_eq!(slot_lines("\u{feff} ;c\n  kk: \"v\"\n"), [] as [u32; 0]);
        assert_eq!(slot_lines("; c\n  ; d\n  ; e\n\n  ; f\n"), [] as [u32; 0]);
        // Beancount's recovery from the indent it reports goes on.
        assert_eq!(slot_lines("  ; c\n  $x\n"), [2]);
        assert_eq!(slot_lines("  ; c\n\n\n  $x\n"), [4, 4]);
        assert_eq!(slot_lines("  ; top\n"), [] as [u32; 0]);
        // After a directive that takes no metadata, both report it.
        assert_eq!(slot_lines("option \"a\" \"b\"\n  ; c\n"), [2]);
    }

    #[test]
    fn test_bom_orphan_line_finds_the_indent_errors() {
        // On beancount's own verdict, before any overlay.
        let lines = |src: &str| {
            use crate::cst::oracle::ReferenceOracle;
            BomOrphanLine::lines(src, &super::super::BeancountOracle.reference(src, &[], false))
        };
        assert_eq!(lines("  \u{feff}x\n"), [1]);
        assert_eq!(lines("; c\n  \u{feff}x\n"), [2]);
        assert_eq!(lines("  $x\n"), [] as [u32; 0]);
        assert_eq!(lines("  $x \u{feff}y\n"), [] as [u32; 0]);
        assert_eq!(
            lines("pushtag #a\n  \u{feff}x\npoptag #a\n"),
            [] as [u32; 0]
        );
        // The overlaid reference keeps the invalid token's slot only.
        assert_eq!(slot_lines("  \u{feff}x\n"), [1]);
        assert_eq!(slot_lines("pushtag #a\n  \u{feff}x\npoptag #a\n"), [2, 2]);
    }

    /// rledger's `P0026` stands for the indent and the BOM token, and the
    /// rest of the line is held to beancount's verdict (#3233): bean-check
    /// 3.2.3 reports, besides the indent, `Invalid token: '<BOM>x'` and `'y'`
    /// on the first line, and `'<BOM>1.5'` and `'\x11'` on the second
    /// (a bare `\r` is a blank to it, and `Assets:<BOM>A` an account). Each
    /// line's other errors stood when the overlay claimed the whole line.
    #[test]
    fn test_parse_bom_orphan_line_reports_the_bom_for_the_indent_only() {
        let codes = |src: &str| -> Vec<String> {
            crate::parse(src)
                .errors
                .iter()
                .map(|e| format!("P{:04}", e.kind_code()))
                .collect()
        };
        assert_eq!(codes("  \u{feff}x\ry\n"), ["P0026", "P0012"]);
        assert_eq!(codes("  \u{feff}\r\n"), ["P0026"]);
        assert_eq!(
            codes("  \u{feff}1.5 EUR Assets:\u{feff}A \u{11} option Z\n"),
            ["P0026", "P0012"]
        );
    }

    /// The lines of the stand-in slots on `src`.
    fn stand_ins(src: &str) -> Vec<u32> {
        reference(src, true)
            .slots
            .iter()
            .filter(|s| s.kind == SlotKind::StandIn)
            .map(|s| s.line)
            .collect()
    }

    #[test]
    fn test_bom_in_account_keeps_one_place_per_line() {
        // One per line, however many accounts hold a BOM.
        assert_eq!(
            stand_ins("2024-01-02 pad \u{feff}assets:A \u{feff}assets:B\n"),
            [1]
        );
        assert_eq!(
            stand_ins("2024-01-02 *\n  \u{feff}assets:A\u{feff}x\n"),
            [2]
        );
        // None where the reference reports an error on the line, or where
        // its recovery reads the line or discards the account.
        assert_eq!(
            stand_ins("2024-01-02 *\n  \u{feff}assets:A 1 USD )\n"),
            [] as [u32; 0]
        );
        assert_eq!(stand_ins("$ \u{feff}Assets:A\n"), [] as [u32; 0]);
        assert_eq!(
            stand_ins(
                "2024-01-01 open Assets:A\n\n2024-01-02 2024-01-03 * \"n\"\n  \u{feff}Assets:A 1 USD\n"
            ),
            [] as [u32; 0]
        );
        // None without a BOM.
        assert_eq!(stand_ins("2024-01-01 open Assets:A\n"), [] as [u32; 0]);
    }

    /// [`BomInAccount`] reads the accounts off the reference's own token
    /// stream, observed as the reference lexes, where it used to lex the
    /// text a second time. The two must agree, the tokens after a parse
    /// bison aborts (its stack exhausted) included: the reference's parser
    /// never asks for those, so they are seen only because the reference
    /// lexes on to the end for the overlay.
    #[test]
    fn test_bom_in_account_observed_stream_is_a_fresh_lex() {
        use crate::cst::oracle::ReferenceOracle;

        /// The overlay, never offered the reference's tokens: it lexes the
        /// text itself, as before.
        struct Unobserved(BomInAccount);
        impl DeviationOverlay<Lexeme> for Unobserved {
            fn name(&self) -> &'static str {
                self.0.name()
            }
            fn compatibility_section(&self) -> &'static str {
                self.0.compatibility_section()
            }
            fn transform_reference(&self, src: &str, reference: &mut Reference) {
                self.0.transform_reference(src, reference);
            }
        }
        let stand_ins = |src: &str, o: &dyn DeviationOverlay<Lexeme>| -> Vec<u32> {
            super::super::BeancountOracle
                .reference(src, &[o], true)
                .slots
                .iter()
                .filter(|s| s.kind == SlotKind::StandIn)
                .map(|s| s.line)
                .collect()
        };
        let exhausted = format!(
            "2024-01-01 custom \"x\" {}1\n2024-01-02 pad \u{feff}assets:A Assets:B\n",
            "-".repeat(20_000)
        );
        let cases: [(&str, &[u32]); 4] = [
            ("2024-01-02 pad \u{feff}assets:A \u{feff}assets:B\n", &[1]),
            (
                "2024-01-01 open Assets:A\n2024-01-02 *\n  \u{feff}assets:A\u{feff}x\n",
                &[3],
            ),
            // A BOM inside a string that runs over lines is no account.
            ("2024-01-01 note Assets:A \"a\n\u{feff}assets:B\"\n", &[]),
            (&exhausted, &[2]),
        ];
        for (i, (src, want)) in cases.into_iter().enumerate() {
            let observed = BomInAccount::default();
            let fresh = Unobserved(BomInAccount::default());
            assert_eq!(stand_ins(src, &observed), want, "case {i}, observed");
            assert_eq!(stand_ins(src, &fresh), want, "case {i}, lexed again");
        }
    }

    #[test]
    fn test_bom_in_account_is_one_error_per_line() {
        let count = |src: &str| crate::parse(src).errors.len();
        let bom_count = |src: &str| {
            crate::parse(src)
                .errors
                .iter()
                .filter(|e| matches!(e.kind, ParseErrorKind::BomInDirectiveBody))
                .count()
        };
        for src in [
            "2024-01-02 pad \u{feff}assets:A \u{feff}assets:B\n",
            "2024-01-02 *\n  \u{feff}assets:A\u{feff}x\n",
            "2024-01-02 custom \"b\" 1 \u{feff}Assets:A \u{feff}a-b:C\n",
        ] {
            assert_eq!((count(src), bom_count(src)), (1, 1), "{src:?}");
        }
    }

    #[test]
    fn test_cost_merge_is_no_syntax_error() {
        assert_eq!(
            slot_lines("2024-01-01 * \"x\"\n  Assets:A -1 ABC {*}\n  Assets:B\n"),
            [] as [u32; 0]
        );
    }

    #[test]
    fn test_kept_entries_count_as_built() {
        let src = "2024-01-01 open Assets:A \"FIFO\"\n$\n";
        let r = reference(src, false);
        assert!(r.statements.iter().all(|s| s.built), "{:?}", r.statements);
        // A statement dropped inside its own line stays dropped.
        let r = reference("2024-01-01 open Assets:A $\n", false);
        assert!(r.statements.iter().any(|s| !s.built));
    }
}
