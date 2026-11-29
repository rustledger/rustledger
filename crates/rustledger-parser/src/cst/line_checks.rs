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
//! [`BuildObserver`](super::parser::BuildObserver). [`Recorder`] runs the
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
//! with the checks ([`txn_header_tokens`], [`header_line_tokens`],
//! [`meta_line_tokens`]); in debug builds every check still runs on every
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

/// What [`Recorder`] found, for the converter's checks.
#[derive(Debug, Default)]
pub(super) struct LineChecks {
    /// `(node start, flags)` for each top-level item with a flag, in source
    /// order. The start is the item node's own (its leading trivia
    /// included), stripped frame: what every tree walk has at hand.
    flagged: Vec<(usize, u8)>,
    /// Some `DATE` token is not a calendar date (`report_invalid_dates`).
    bad_date: bool,
}

impl LineChecks {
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
        self.bad_date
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
    txn_keys: Vec<&'s str>,
    posting_keys: Vec<&'s str>,
}

impl<'s> Recorder<'s> {
    pub(super) const fn new(src: &'s str) -> Self {
        Self {
            src,
            checks: LineChecks {
                flagged: Vec::new(),
                bad_date: false,
            },
            kind: K::ERROR_NODE,
            start: 0,
            flags: 0,
            tokens: Vec::new(),
            txn_keys: Vec::new(),
            posting_keys: Vec::new(),
        }
    }

    pub(super) fn finish(self) -> LineChecks {
        self.checks
    }
}

impl BuildObserver for Recorder<'_> {
    fn token(&mut self, kind: K, range: &Range<usize>) {
        if kind == K::DATE
            && !self.checks.bad_date
            && super::convert::parse_date_token(self.src.get(range.clone()).unwrap_or_default())
                .is_none()
        {
            self.checks.bad_date = true;
        }
    }

    fn item(&mut self, kind: K, node_start: usize) {
        self.kind = kind;
        self.start = node_start;
        self.flags = 0;
        self.txn_keys.clear();
        self.posting_keys.clear();
    }

    fn header(&mut self, leading: &[Token], line: &[Token]) {
        let tokens = leading.iter().chain(line).cloned();
        let found = if self.kind == K::TRANSACTION {
            txn_header_tokens(tokens, &mut self.tokens);
            super::txn_header::first_header_defect_in(&self.tokens, self.src).is_some()
        } else if super::directive_header::directive_keyword(self.kind).is_some() {
            let line_end = line.last().map_or(self.start, |(_, r)| r.end);
            let end = header_line_tokens(tokens, &mut self.tokens, line_end);
            // `pushmeta`'s value is checked for an expression with no value
            // as well, on a grammatical line; the check sorts that out.
            self.kind == K::PUSHMETA_DIRECTIVE
                || super::directive_header::first_header_defect(
                    self.kind,
                    &self.tokens,
                    end,
                    self.src,
                )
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
        let end = posting_line_tokens(line, &mut self.tokens);
        if super::directive_header::first_posting_defect(&self.tokens, end, self.src).is_some()
            || super::convert::posting_builder_error(&mut self.tokens, self.src).is_some()
        {
            self.flags |= POSTING;
        }
    }

    fn meta(&mut self, line: &[Token], on_posting: bool) {
        let line_end = line.last().map_or(self.start, |(_, r)| r.end);
        let end = meta_line_tokens(line.iter().cloned(), &mut self.tokens, line_end);
        if !super::directive_header::is_plain_meta_line(&self.tokens)
            && (super::directive_header::first_meta_defect(&self.tokens, end, self.src).is_some()
                || super::convert::unevaluable_meta_value(&self.tokens, self.src).is_some())
        {
            self.flags |= META;
        }
        if self.kind != K::TRANSACTION {
            return;
        }
        // The key as `report_duplicate_metadata` reads it: the line's
        // `META_KEY`, without its colon.
        let Some(key) = line
            .iter()
            .find(|(k, _)| *k == K::META_KEY)
            .and_then(|(_, r)| self.src.get(r.clone()))
            .map(|t| t.trim_end_matches(':'))
        else {
            return;
        };
        let (keys, preset): (&mut Vec<&str>, &[&str]) = if on_posting {
            (
                &mut self.posting_keys,
                &super::convert::POSTING_LOCATION_KEYS,
            )
        } else {
            (&mut self.txn_keys, &[])
        };
        if preset.contains(&key) || keys.contains(&key) {
            self.flags |= DUP_META;
        } else {
            keys.push(key);
        }
    }

    fn body(&mut self, line: &[Token]) {
        if line.iter().any(|(k, _)| {
            !super::convert::is_trivia_kind(*k) && !super::convert::is_comment_kind(*k)
        }) {
            self.flags |= BODY;
        }
    }

    fn item_end(&mut self) {
        if self.flags != 0 {
            self.checks.flagged.push((self.start, self.flags));
        }
    }
}

/// A transaction's header tokens into `out` (cleared first), from its node's
/// direct tokens in order (`None` where a child node begins): past the
/// leading blank and comment lines, up to the `NEWLINE` that ends the header.
/// A BOM is not skipped: a mid-file BOM is a corruption to surface. The one
/// definition the green header check and the recorder share.
pub(super) fn txn_header_tokens(tokens: impl IntoIterator<Item = Token>, out: &mut Vec<Token>) {
    out.clear();
    let mut started = false;
    for (kind, range) in tokens {
        if !started {
            if matches!(
                kind,
                K::WHITESPACE
                    | K::NEWLINE
                    | K::COMMENT
                    | K::PERCENT_COMMENT
                    | K::SHEBANG
                    | K::EMACS_DIRECTIVE
            ) {
                continue;
            }
            started = true;
        }
        if kind == K::NEWLINE {
            break;
        }
        out.push((kind, range));
    }
}

/// A directive's header-line tokens into `out` (cleared first), from its
/// node's direct tokens in order: from the first content token (past leading
/// trivia and a BOM) up to the `NEWLINE` that ends the line. Returns where the
/// line's content ends: the `NEWLINE`'s start, else `end`. The one definition
/// `convert::header_line_tokens` and the recorder share.
pub(super) fn header_line_tokens(
    tokens: impl IntoIterator<Item = Token>,
    out: &mut Vec<Token>,
    end: usize,
) -> usize {
    out.clear();
    for (kind, range) in tokens {
        if out.is_empty() && (super::convert::is_trivia_kind(kind) || kind == K::BOM) {
            continue;
        }
        if kind == K::NEWLINE {
            return range.start;
        }
        out.push((kind, range));
    }
    end
}

/// A metadata line's tokens into `out` (cleared first), from its
/// `META_ENTRY`'s tokens in order, as [`header_line_tokens`] reads a header:
/// the same rule, named for its other caller, `MetaCheck::line`.
pub(super) fn meta_line_tokens(
    tokens: impl IntoIterator<Item = Token>,
    out: &mut Vec<Token>,
    end: usize,
) -> usize {
    header_line_tokens(tokens, out, end)
}

/// A posting line's tokens into `out` (cleared first), as
/// `convert::posting_line_check` flattens a `POSTING` node: past the indent,
/// up to the `NEWLINE`. `line` is the line as the builder cut it, the
/// `AMOUNT`, `COST_SPEC` and `PRICE_ANNOTATION` tokens already in place.
/// Returns where the line's content ends.
fn posting_line_tokens(line: &[Token], out: &mut Vec<Token>) -> usize {
    out.clear();
    for (kind, range) in line {
        if *kind == K::NEWLINE {
            return range.start;
        }
        if !(out.is_empty() && *kind == K::WHITESPACE) {
            out.push((*kind, range.clone()));
        }
    }
    line.last().map_or(0, |(_, r)| r.end)
}
