//! Which lines the defect checks have to read, recorded while the tree is
//! built.
//!
//! The converter holds rledger to beancount's grammar line by line: the
//! header rules (`txn_header`, `directive_header::first_header_defect`), the
//! posting and metadata rules (`first_posting_defect`, `first_meta_defect`,
//! the posting builder's checks), the transaction-body rule, repeated
//! metadata keys and invalid dates. Each check used to find its lines again
//! by walking the finished tree, on every line of every file, although the
//! tree builder had just cut those very lines out of the token stream and
//! decided what each one is (a header, a posting, a metadata line, a body
//! line).
//!
//! The builder now hands each line, in the role it gave it, to a
//! [`BuildObserver`]. [`Recorder`] runs the
//! same canonical rules on the builder's own token slice, once, and keeps
//! only the verdict: which top-level items hold a line some check could
//! report on ([`LineChecks`]). The converter's checks then read the tree for
//! those items alone, and keep everything that decides WHAT is reported (the
//! errors already found on the line, the message, the span) where it was. A
//! clean file flags nothing, so no check walks it again.
//!
//! The verdicts are a superset: a flag says "a rule found something here",
//! and the check may still report nothing (an error already on the line
//! wins). So skipping an unflagged item can never hide an error, provided the
//! recorder sees the same tokens the check would. That is pinned three ways:
//! the token extraction for header and metadata lines is one function shared
//! with the checks ([`txn_header_tokens`], [`header_line_tokens`]); in debug builds every check still runs on every
//! unflagged item and asserts it reports nothing (`convert::replay_skipped`);
//! and the red parse path (`parse_red_only`) records nothing and runs every
//! check, so the green/red parity tests compare the two.
//!
//! Beancount-specific by design, like the builder that feeds it: a frontend
//! for another grammar brings its own observer, or none.

use std::ops::Range;

use crate::SyntaxKind as K;

use super::parser::BuildObserver;

type Token = (K, Range<usize>);

/// The header line (`txn_header` / `directive_header` rule) has a defect.
pub(super) const HEADER: u8 = 1;
/// A posting line has a defect, or a cost or price the posting builder
/// rejects.
pub(super) const POSTING: u8 = 1 << 1;
/// A metadata line has a defect, or a value with no value (`kk: 1/0`).
pub(super) const META: u8 = 1 << 2;
/// A transaction body line outside the postings and metadata holds content.
pub(super) const BODY: u8 = 1 << 3;
/// A transaction or posting repeats a metadata key.
pub(super) const DUP_META: u8 = 1 << 4;

// What the descendants walk (`green::walk_descendants`) could report on,
// for a caller that wants no occurrences: an invalid token or a second
// BOM (its inline error), a cost spec with a shape defect or no closing brace, a link as a
// metadata value, a `custom` or `pushmeta` directive (tag and link values).
// The walk's one other product, the column-0 comments, the recorder
// collects as the tokens go by, by the walk's own rule.
//
// Recorded as positions (`LineChecks::walk_at`), not a flag, as the bad
// dates are: the builder reads the next item's tokens before an item ends,
// so a streamed parse splits them by chunk at the chunk's end.

/// What [`Recorder`] found, for the converter's checks.
#[derive(Debug, Default)]
pub(super) struct LineChecks {
    /// `(node start, flags)` for each top-level item with a flag, in source
    /// order. The start is the item node's own (its leading trivia
    /// included), stripped frame: what every tree walk has at hand.
    flagged: Vec<(usize, u8)>,
    /// Where a `DATE` token is not a calendar date (`report_invalid_dates`).
    bad_dates: Vec<usize>,
    /// Where something needs the descendants walk.
    walk_at: Vec<usize>,
    /// The column-0 comments (`DescendantsWalker::token`'s rule), in order,
    /// stripped frame.
    comments: Vec<Range<usize>>,
}

impl LineChecks {
    /// Streamed parse (ADR-0011): takes out what was recorded before `end`
    /// (stripped frame), the chunk that ends there, leaving what the builder
    /// already read past it.
    pub(super) fn split_before(&mut self, end: usize) -> Self {
        fn split<T>(items: &mut Vec<T>, before: impl Fn(&T) -> bool) -> Vec<T> {
            let (taken, kept): (Vec<T>, Vec<T>) = items.drain(..).partition(|t| before(t));
            *items = kept;
            taken
        }
        Self {
            flagged: split(&mut self.flagged, |&(start, _)| start < end),
            bad_dates: split(&mut self.bad_dates, |&at| at < end),
            walk_at: split(&mut self.walk_at, |&at| at < end),
            comments: split(&mut self.comments, |r| r.start < end),
        }
    }

    /// Streamed parse (ADR-0011): nothing recorded.
    pub(super) const fn is_empty(&self) -> bool {
        self.flagged.is_empty()
            && self.bad_dates.is_empty()
            && self.walk_at.is_empty()
            && self.comments.is_empty()
    }

    /// The flags of the top-level item whose node starts at `node_start`.
    pub(super) fn flags(&self, node_start: usize) -> u8 {
        self.flagged
            .binary_search_by_key(&node_start, |&(start, _)| start)
            .map_or(0, |i| self.flagged[i].1)
    }

    /// Whether any item carries `flag`.
    pub(super) fn any(&self, flag: u8) -> bool {
        self.flagged.iter().any(|&(_, flags)| flags & flag != 0)
    }

    /// Whether some `DATE` token is not a calendar date.
    pub(super) const fn has_bad_date(&self) -> bool {
        !self.bad_dates.is_empty()
    }

    /// The column-0 comments, as the descendants walk collects them, when
    /// the walk has nothing else to report (else `None`): `src` the stripped
    /// source, `bom_offset` added to every span as the walk adds it.
    pub(super) fn walk_free_comments(
        &self,
        src: &str,
        bom_offset: usize,
    ) -> Option<Vec<rustledger_core::Spanned<String>>> {
        self.walk_at.is_empty().then(|| {
            self.comments
                .iter()
                .map(|range| {
                    rustledger_core::Spanned::new(
                        src.get(range.clone()).unwrap_or_default().to_string(),
                        rustledger_core::Span::new(
                            range.start + bom_offset,
                            range.end + bom_offset,
                        ),
                    )
                })
                .collect()
        })
    }
}

/// Whether a check flagged `flag` must run on the item at `node_start`:
/// always when nothing was recorded (the red path), else when the recorder
/// flagged it.
pub(super) fn must_check(checks: Option<&LineChecks>, node_start: usize, flag: u8) -> bool {
    checks.is_none_or(|c| c.flags(node_start) & flag != 0)
}

/// The [`BuildObserver`] the converter builds with: runs the line rules on
/// the builder's token slices and records which items hold a line they
/// report on.
pub(super) struct Recorder<'s> {
    src: &'s str,
    checks: LineChecks,
    kind: K,
    start: usize,
    flags: u8,
    /// Scratch for one line's tokens, reused across lines.
    tokens: Vec<Token>,
    /// The metadata keys of the current transaction, and of its current
    /// posting.
    txn_keys: KeySet<'s>,
    posting_keys: KeySet<'s>,
    /// The last token was a blank (the column-0 comment rule).
    after_blank: bool,
    /// The last two valid `DATE` tokens read, by start, with their value
    /// (`parse_date_token`), oldest first: the window the direct parse reads
    /// holds an item's date and the next item's, so its own is one of these
    /// ([`Self::date_at`]).
    dates: [Option<(usize, rustledger_core::NaiveDate)>; 2],
}

/// The metadata keys seen so far on one transaction or posting.
///
/// A plain list while it is short, which is every real ledger; past
/// [`KeySet::LIST_MAX`] keys it moves into a hash set, so one entry with
/// tens of thousands of keys costs linear time, not one comparison per pair
/// (`tests/metadata_many_keys.rs`).
struct KeySet<'s> {
    list: Vec<&'s str>,
    set: std::collections::HashSet<&'s str>,
}

impl<'s> KeySet<'s> {
    const LIST_MAX: usize = 16;

    fn new() -> Self {
        Self {
            list: Vec::new(),
            set: std::collections::HashSet::new(),
        }
    }

    fn clear(&mut self) {
        self.list.clear();
        self.set.clear();
    }

    /// Adds `key`; false when it was already there.
    fn insert(&mut self, key: &'s str) -> bool {
        if self.set.is_empty() {
            if self.list.contains(&key) {
                return false;
            }
            if self.list.len() < Self::LIST_MAX {
                self.list.push(key);
                return true;
            }
            self.set.extend(self.list.drain(..));
        }
        self.set.insert(key)
    }
}

impl<'s> Recorder<'s> {
    pub(super) fn new(src: &'s str) -> Self {
        Self {
            src,
            checks: LineChecks {
                flagged: Vec::new(),
                bad_dates: Vec::new(),
                walk_at: Vec::new(),
                comments: Vec::new(),
            },
            kind: K::ERROR_NODE,
            start: 0,
            flags: 0,
            tokens: Vec::new(),
            txn_keys: KeySet::new(),
            posting_keys: KeySet::new(),
            after_blank: false,
            dates: [None; 2],
        }
    }

    /// The value of the valid `DATE` token that starts at `start`, when it
    /// is one of the last two this recorder read: what `parse_date_token`
    /// gave for it, so the direct parse need not read it again. `None` when
    /// it is not, and the caller reads it itself.
    #[inline]
    pub(super) fn date_at(&self, start: usize) -> Option<rustledger_core::NaiveDate> {
        self.dates
            .iter()
            .flatten()
            .find_map(|&(at, date)| (at == start).then_some(date))
    }

    pub(super) fn finish(self) -> LineChecks {
        self.checks
    }

    /// Streamed parse (ADR-0011): what was recorded for the chunk that ends at
    /// `end` (see [`LineChecks::split_before`]).
    pub(super) fn take_chunk(&mut self, end: usize) -> LineChecks {
        self.checks.split_before(end)
    }

    /// Tree-less loader parse (ADR-0012): whether nothing but column-0
    /// comments was recorded for the top-level item that starts at `start`
    /// and ends at `end` (stripped frame): no flag, no walk trigger, no
    /// invalid date. Such an item gives no check and no pass anything to
    /// report.
    /// Tree-less loader parse (ADR-0012), for the drift guards (debug builds,
    /// and verify mode): what [`Self::take_chunk`]
    /// will take for the clean item from `start` to `end`, without taking it.
    pub(super) fn peek_clean(&self, start: usize, end: usize) -> LineChecks {
        LineChecks {
            comments: self
                .checks
                .comments
                .iter()
                .filter(|r| (start..end).contains(&r.start))
                .cloned()
                .collect(),
            ..LineChecks::default()
        }
    }

    pub(super) fn is_clean(&self, start: usize, end: usize) -> bool {
        let c = &self.checks;
        let inside = |at: &usize| (start..end).contains(at);
        c.flagged.last().is_none_or(|&(s, _)| s < start)
            && !c.walk_at.iter().any(inside)
            && !c.bad_dates.iter().any(inside)
    }
}

impl BuildObserver for Recorder<'_> {
    #[allow(clippy::inline_always)]
    #[inline(always)]
    fn token(&mut self, kind: K, range: &Range<usize>) {
        // The column-0 comment rule of `DescendantsWalker::token`: a comment
        // no blank leads. The walk applies it in tree order, which is the
        // order tokens leave the lexer; it also clears the state where a
        // directive node starts, which every token before one already does
        // (a `NEWLINE`, a BOM, or nothing).
        match kind {
            K::NEWLINE => self.after_blank = false,
            K::WHITESPACE => self.after_blank = true,
            k if super::convert::is_comment_kind(k) => {
                if !self.after_blank {
                    self.checks.comments.push(range.clone());
                }
            }
            // The walk reports every invalid token, and every `BOM` token:
            // the leading BOM is stripped before the build, so one in the
            // tree is a second BOM (`DescendantsWalker::token`, #3101).
            K::ERROR_TOKEN | K::BOM => {
                self.checks.walk_at.push(range.start);
                self.after_blank = false;
            }
            _ => self.after_blank = false,
        }
        if kind == K::DATE {
            match super::convert::parse_date_token(self.src.get(range.clone()).unwrap_or_default())
            {
                Some(date) => self.dates = [self.dates[1], Some((range.start, date))],
                None => self.checks.bad_dates.push(range.start),
            }
        }
    }

    fn item(&mut self, kind: K, node_start: usize) {
        if matches!(kind, K::CUSTOM_DIRECTIVE | K::PUSHMETA_DIRECTIVE) {
            self.checks.walk_at.push(node_start);
        }
        self.kind = kind;
        self.start = node_start;
        self.flags = 0;
        self.txn_keys.clear();
        self.posting_keys.clear();
    }

    fn header(&mut self, leading: &[Token], line: &[Token]) {
        // The node's direct tokens up to the header's end: the line, after
        // the blank and comment lines the node takes in before it.
        let node_tokens = if leading.is_empty() {
            line
        } else {
            self.tokens.clear();
            self.tokens.extend_from_slice(leading);
            self.tokens.extend_from_slice(line);
            &self.tokens
        };
        let found = if self.kind == K::TRANSACTION {
            super::txn_header::first_header_defect_in(txn_header_tokens(node_tokens), self.src)
                .is_some()
        } else if super::directive_header::directive_keyword(self.kind).is_some() {
            let line_end = line.last().map_or(self.start, |(_, r)| r.end);
            let (tokens, end) = header_line_tokens(node_tokens, line_end);
            // `pushmeta`'s value is checked for an expression with no value
            // as well, on a grammatical line; the check sorts that out.
            self.kind == K::PUSHMETA_DIRECTIVE
                || super::directive_header::first_header_defect(self.kind, tokens, end, self.src)
                    .is_some()
        } else {
            false
        };
        if found {
            self.flags |= HEADER;
        }
    }

    fn posting(&mut self, line: &[Token]) {
        self.posting_keys.clear();
        let (tokens, end) = posting_line_tokens(line);
        if super::directive_header::first_posting_defect(tokens, end, self.src).is_some() {
            self.flags |= POSTING;
            return;
        }
        // The builder's checks read a cost or a price, in place on a copy.
        if tokens.iter().any(|(k, _)| {
            matches!(
                k,
                K::L_BRACE | K::L_BRACE_HASH | K::L_DOUBLE_BRACE | K::AT | K::AT_AT
            )
        }) {
            self.tokens.clear();
            self.tokens.extend_from_slice(tokens);
            let mut found = Vec::new();
            let rejected = super::convert::posting_builder_errors(
                &mut self.tokens,
                self.src,
                None,
                &mut found,
            );
            if !found.is_empty() || rejected.is_some() {
                self.flags |= POSTING;
            }
        }
    }

    fn meta(&mut self, line: &[Token], on_posting: bool) {
        let line_end = line.last().map_or(self.start, |(_, r)| r.end);
        let (tokens, end) = header_line_tokens(line, line_end);
        // A plain line is `key: value` with one value that is no link, and
        // blanks and a comment: nothing for the metadata check, nor for the
        // walk's link rule (`tokens` is the whole line but its indent and
        // `NEWLINE`).
        if !super::directive_header::is_plain_meta_line(tokens) {
            if super::directive_header::first_meta_defect(tokens, end, self.src).is_some()
                || super::convert::unevaluable_meta_value(tokens, self.src).is_some()
                || super::convert::meta_number_beyond_precision(tokens, self.src).is_some()
            {
                self.flags |= META;
            }
            if line.iter().any(|(k, _)| *k == K::LINK) {
                self.checks.walk_at.push(self.start);
            }
        }
        if self.kind != K::TRANSACTION {
            return;
        }
        // The key as `report_duplicate_metadata` reads it: the line's first
        // `META_KEY` (it leads `tokens`, past the indent), without its colon.
        let Some(key) = tokens
            .first()
            .filter(|(k, _)| *k == K::META_KEY)
            .or_else(|| line.iter().find(|(k, _)| *k == K::META_KEY))
            .and_then(|(_, r)| self.src.get(r.clone()))
            .map(|t| t.trim_end_matches(':'))
        else {
            return;
        };
        let (keys, preset): (&mut KeySet<'_>, &[&str]) = if on_posting {
            (
                &mut self.posting_keys,
                &super::convert::POSTING_LOCATION_KEYS,
            )
        } else {
            (&mut self.txn_keys, &[])
        };
        if preset.contains(&key) || !keys.insert(key) {
            self.flags |= DUP_META;
        }
    }

    fn body(&mut self, line: &[Token]) {
        if line.iter().any(|(k, _)| {
            !super::convert::is_trivia_kind(*k) && !super::convert::is_comment_kind(*k)
        }) {
            self.flags |= BODY;
        }
    }

    fn cost_spec(&mut self, tokens: &[Token]) {
        // `DescendantsWalker::cost_spec_errors`: an opener with no closer, or
        // the shape rule, or a number beyond precision.
        let unclosed = tokens
            .iter()
            .any(|(k, _)| matches!(k, K::L_BRACE | K::L_DOUBLE_BRACE | K::L_BRACE_HASH))
            && !tokens
                .iter()
                .any(|(k, _)| matches!(k, K::R_BRACE | K::R_DOUBLE_BRACE));
        if unclosed
            || super::cost_spec_shape::first_cost_spec_defect(tokens.iter().cloned()).is_some()
            || tokens.iter().any(|(k, r)| {
                *k == K::NUMBER
                    && super::convert::number_beyond_precision(
                        self.src.get(r.clone()).unwrap_or_default(),
                    )
            })
        {
            self.checks.walk_at.push(self.start);
        }
    }

    fn item_end(&mut self) {
        if self.flags != 0 {
            self.checks.flagged.push((self.start, self.flags));
        }
    }
}

/// A transaction's header tokens within `tokens`, its node's direct tokens
/// in order (up to its first child node): past the leading blank and comment
/// lines, up to the `NEWLINE` that ends the header. A BOM is not skipped: a
/// mid-file BOM is a corruption to surface. The one definition the green
/// header check and the recorder share.
pub(super) fn txn_header_tokens(tokens: &[Token]) -> &[Token] {
    let from = tokens
        .iter()
        .position(|(kind, _)| {
            !matches!(
                kind,
                K::WHITESPACE
                    | K::CR_BLANK
                    | K::NEWLINE
                    | K::COMMENT
                    | K::PERCENT_COMMENT
                    | K::SHEBANG
                    | K::EMACS_DIRECTIVE
            )
        })
        .unwrap_or(tokens.len());
    let rest = &tokens[from..];
    let to = rest
        .iter()
        .position(|(kind, _)| *kind == K::NEWLINE)
        .unwrap_or(rest.len());
    &rest[..to]
}

/// A directive's header line within `tokens`, its node's direct tokens in
/// order (up to its first child node): from the first content token (past
/// leading trivia and a BOM) up to the `NEWLINE` that ends the line; and
/// where the line's content ends, the `NEWLINE`'s start, else `end`. The one
/// definition `convert::header_line_tokens`, `convert::MetaCheck::line` (a
/// metadata line reads the same way) and the recorder share.
pub(super) fn header_line_tokens(tokens: &[Token], end: usize) -> (&[Token], usize) {
    let (bounds, end) = header_line_bounds(tokens, end);
    (&tokens[bounds], end)
}

/// [`header_line_tokens`] as indices into `tokens`, for a caller that keeps
/// the line in the buffer it collected the node's tokens in.
pub(super) fn header_line_bounds(tokens: &[Token], end: usize) -> (Range<usize>, usize) {
    let from = tokens
        .iter()
        .position(|(kind, _)| !super::convert::is_trivia_kind(*kind) && *kind != K::BOM)
        .unwrap_or(tokens.len());
    match tokens[from..]
        .iter()
        .position(|(kind, _)| *kind == K::NEWLINE)
    {
        Some(at) => (from..from + at, tokens[from + at].1.start),
        None => (from..tokens.len(), end),
    }
}

/// A posting line's tokens within `line`, the line as the builder cut it
/// (the `AMOUNT`, `COST_SPEC` and `PRICE_ANNOTATION` tokens in place), as
/// `convert::posting_line_check` flattens a `POSTING` node: past the indent,
/// up to the `NEWLINE`. Returns where the line's content ends.
fn posting_line_tokens(line: &[Token]) -> (&[Token], usize) {
    let from = line
        .iter()
        .position(|(kind, _)| *kind != K::WHITESPACE)
        .unwrap_or(line.len());
    let rest = &line[from..];
    match rest.iter().position(|(kind, _)| *kind == K::NEWLINE) {
        Some(at) => (&rest[..at], rest[at].1.start),
        None => (rest, line.last().map_or(0, |(_, r)| r.end)),
    }
}

#[cfg(test)]
mod tests {
    use super::KeySet;

    /// A repeat is found whether it falls among the first keys (the list) or
    /// after the move into the hash set, and `clear` forgets both.
    #[test]
    fn test_key_set_finds_repeats_before_and_after_the_list_limit() {
        let names: Vec<String> = (0..3 * KeySet::LIST_MAX).map(|i| format!("k{i}")).collect();
        let mut keys = KeySet::new();
        for (i, name) in names.iter().enumerate() {
            assert!(keys.insert(name), "{name} is new");
            assert!(!keys.insert(&names[0]), "k0 repeats after {i}");
            assert!(!keys.insert(name), "{name} repeats");
        }
        keys.clear();
        assert!(keys.insert(&names[0]));
        assert!(keys.insert(&names[2 * KeySet::LIST_MAX]));
    }
}
