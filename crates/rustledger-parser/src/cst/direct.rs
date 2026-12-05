//! Direct loader parse (ADR-0013): a plain item converted straight from the
//! tokens, in one pass, with no tree, no flat buffer and no line checks.
//!
//! The tree-less parse (ADR-0012, `cst::flat`) still builds every item into
//! a flat buffer (the builder's emit functions), has the recorder run every
//! line rule on the builder's token slices (ADR-0010), and then walks the
//! buffer again to convert it (`green::convert_transaction`). For the items
//! nearly every ledger is made of (a transaction of plain postings, a plain
//! `price` or `balance`) all three passes find what the shape already says:
//! the nodes the converter expects, no defect, no flag.
//!
//! [`parse_item`] reads such an item from the builder's token window and
//! returns its directive, or `None` for anything else, which then takes the
//! tree-less path unchanged. It accepts a strict subset of the grammar, one
//! token at a time; every shape outside it is `None`:
//!
//! ```text
//! transaction : DATE WS flag (WS STRING){0,2} (WS (TAG | LINK))* [WS] NL line*
//! flag        : STAR | PENDING_KW | TXN_KW
//! line        : WS ACCOUNT [WS amount [WS cost] [WS price]] [WS [COMMENT]] NL
//!             | WS META_KEY token* NL
//! amount      : [MINUS] NUMBER WS CURRENCY
//! cost        : L_BRACE [WS] R_BRACE | L_BRACE [WS] comp ([WS] COMMA [WS] comp)* [WS] R_BRACE
//! comp        : NUMBER WS CURRENCY | DATE | STRING           (each at most once)
//! price       : (AT | AT_AT) WS NUMBER WS CURRENCY
//! price_dir   : DATE WS PRICE_KW WS CURRENCY WS NUMBER WS CURRENCY [WS] NL
//! balance_dir : DATE WS BALANCE_KW WS ACCOUNT WS NUMBER WS CURRENCY [WS] NL
//! ```
//!
//! with every `CURRENCY` two or more characters, no `STRING` holding a line
//! break, every `DATE` and `NUMBER` one that parses, a metadata line with no
//! link that the recorder's metadata rules pass, no metadata key repeated (nor
//! a posting's `filename` / `lineno`), a cost and a price in the same
//! currency, and the item's leading trivia blank lines only (none at all
//! before a `price` or `balance`, which the green converter declines).
//!
//! Why the result is the tree-less path's, item for item:
//!
//! - **The same nodes.** On these shapes the builder's emit functions
//!   (`cst::parser`) open a `POSTING` per `WS ACCOUNT` line, wrap the amount,
//!   the cost and the price in `AMOUNT`, `COST_SPEC` and `PRICE_ANNOTATION`,
//!   attach a metadata line to the open posting when it is indented at least
//!   as deep (`close_open_posting_unless_attached`), and end the item at the
//!   first line that is not indented content. The walk below takes the same
//!   decisions on the same tokens.
//! - **Nothing to report.** The recorder's rules find nothing on these lines:
//!   the header is the grammar's (`txn_header::first_header_defect`: one
//!   flag, at most two strings, tags and links after them), a posting is
//!   `directive_header::is_plain_posting`'s shape (which that rule already
//!   takes as defect-free) with none of `convert::posting_builder_error`'s
//!   cases (no negative price, a price only after a number, matching
//!   currencies), a metadata line passes the recorder's own metadata rules
//!   (`is_plain_meta_line`, else `first_meta_defect`,
//!   `unevaluable_meta_value` and `meta_number_beyond_precision`, called
//!   here on the same tokens), no key repeats, and no invalid token, BOM,
//!   unclosed brace, link value or invalid date stands in the item (the
//!   sink still asks the recorder for the token-level ones,
//!   `Recorder::is_clean`).
//! - **The same values.** Every token becomes a value through the canonical
//!   helper the green converter calls: `parse_date_token`,
//!   `parse_decimal_token`, `negate_python`, `decode_string_token`,
//!   `txn_header::header_strings`, `green::flag_char`,
//!   `cost_spec_from_tokens`, `meta_value_from_tokens`, `ParseStrings`,
//!   `MetaKeys` and `drop_posting_location_keys`. What the walk owns is only
//!   which token is which, and the spans. (The item's date is
//!   `parse_date_token`'s too, read once, by the recorder, as the token left
//!   the lexer, `Recorder::date_at`; a debug assertion re-reads it.)
//!
//! # A deliberate second reading (Canonical-Function Discipline, rule 2)
//!
//! Which tokens form a posting, an amount, a cost, a price and a metadata
//! line, and where an item ends, is decided canonically by the builder's
//! emit functions in `cst::parser` (`emit_item`, `emit_transaction_body`,
//! `emit_posting_line`, `emit_amount`, `emit_cost_spec`,
//! `emit_price_annotation`, `emit_directive_body`). This module re-reads
//! that decision for the subset above, on purpose: calling the emit
//! functions is the cost it removes (ADR-0013). The paired comment above
//! `emit_item` in `cst::parser` names this module. The two are held equal
//! by:
//!
//! - **the debug replay** (`convert::debug_check_direct_parse`): every item
//!   this converts is built again by the emit functions into a flat item
//!   with a fresh recorder, which must end where this did and record
//!   nothing, and converted by the green converter and by the tree path,
//!   which must both give the same directive. Every debug test run replays
//!   it;
//! - **the on-vs-off property test**
//!   (`test_direct_parse_equals_treeless_parse_on_generated_ledgers`):
//!   direct against tree-less and against the tree, in release builds too;
//! - **`streamed_parse_parity`**: every comparison at all three settings
//!   (`StreamedBuild::{Tree, Treeless, Direct}`), each against the
//!   whole-tree parse, on the simple cases, the repository's ledgers, the
//!   fuzz regressions and, in CI, the fuzz and compat corpora;
//! - **the fuzz modes**: `fuzz_streamed_eq_whole` runs every configuration
//!   at all three settings.
//!
//! Revisit when the emit functions change how they cut a transaction,
//! posting or metadata line, or when the recorder gains a line check: this
//! module must then follow, decline the shape, or both paths must be
//! generated from one grammar description (ADR-0013, "Alternatives").
//!
//! Beancount-specific, like the builder and the recorder it stands in for: a
//! frontend for another grammar brings its own builder, or none.

use std::ops::Range;

use rustledger_core::cost::CostSpec;
use rustledger_core::directive::{Balance, Price, PriceAnnotation, PriceKind, Transaction};
use rustledger_core::{
    Amount, Directive, IncompleteAmount, InternedStr, Link, MetaValue, MetadataBuilder, NaiveDate,
    Posting, Span, Spanned, Tag,
};

use super::convert::{
    TokenView, cost_spec_from_tokens, decode_string_token, drop_posting_location_keys,
    meta_value_from_tokens, parse_date_token, parse_decimal_token,
};
use super::green::ParseStrings;
use crate::SyntaxKind as K;

type Token = (K, Range<usize>);

/// A token of the window with its text, as the canonical token-level helpers
/// ([`cost_spec_from_tokens`], [`meta_value_from_tokens`]) read one.
#[derive(Clone, Copy)]
struct Tok<'s> {
    kind: K,
    text: &'s str,
}

impl TokenView for Tok<'_> {
    fn kind(&self) -> K {
        self.kind
    }
    fn text(&self) -> &str {
        self.text
    }
}

/// Reusable buffers of the direct parse, one per conversion.
#[derive(Default)]
pub(super) struct Scratch {
    /// The postings of the transaction being read, moved into an exactly
    /// sized `Vec` at its end (a transaction's postings are counted before
    /// they are read on the green path, for the same reason).
    postings: Vec<Spanned<Posting>>,
    /// The transaction's metadata lines, and the open posting's, as read.
    /// Each becomes a map once the lines are all read ([`build_meta`]), at
    /// its final size in one allocation: pushed into a map line by line it
    /// grew one slot per line (`Metadata::push_entry`), a reallocation per
    /// metadata line, which was 4% of `rledger check` on an imported-style
    /// ledger with five keys on every transaction.
    txn_meta: Vec<(InternedStr, MetaValue)>,
    posting_meta: Vec<(InternedStr, MetaValue)>,
}

/// The map of the metadata lines in `lines`, which it leaves empty: what
/// pushing each line into a [`MetadataBuilder`] and building it keeping the
/// first of a repeated key gives.
fn build_meta(lines: &mut Vec<(InternedStr, MetaValue)>) -> rustledger_core::Metadata {
    let mut meta = MetadataBuilder::with_capacity(lines.len());
    for (key, value) in lines.drain(..) {
        meta.push(key, value);
    }
    meta.build_keeping_first()
}

/// The token window as the walk reads it.
struct Cursor<'t, 's> {
    src: &'s str,
    tokens: &'t [Token],
    /// The value of the item's `DATE`, when the caller had it ([`parse_item`]).
    item_date: Option<NaiveDate>,
}

impl<'s> Cursor<'_, 's> {
    /// The value of the item's `DATE` at `i`, a valid one: the caller's
    /// (`parse_date_token` of the same token, read by the recorder), else
    /// read here.
    #[inline]
    fn item_date(&self, i: usize) -> Option<NaiveDate> {
        if !self.is(i, K::DATE) {
            return None;
        }
        let date = self.item_date.or_else(|| parse_date_token(self.text(i)));
        debug_assert_eq!(
            date,
            parse_date_token(self.text(i)),
            "the recorder's date is the token's"
        );
        date
    }

    #[inline]
    fn kind(&self, j: usize) -> Option<K> {
        self.tokens.get(j).map(|(k, _)| *k)
    }

    #[inline]
    fn is(&self, j: usize, kind: K) -> bool {
        self.kind(j) == Some(kind)
    }

    #[inline]
    fn text(&self, j: usize) -> &'s str {
        self.tokens
            .get(j)
            .and_then(|(_, r)| self.src.get(r.clone()))
            .unwrap_or_default()
    }

    #[inline]
    fn tok(&self, j: usize) -> Tok<'s> {
        Tok {
            kind: self.kind(j).unwrap_or(K::ERROR_NODE),
            text: self.text(j),
        }
    }

    #[inline]
    fn start(&self, j: usize) -> usize {
        self.tokens.get(j).map_or(self.src.len(), |(_, r)| r.start)
    }

    /// The text of a `CURRENCY` of two or more characters at `j` (a
    /// one-letter currency has rules of its own: a flag, or glued).
    #[inline]
    fn currency(&self, j: usize) -> Option<&'s str> {
        match self.tokens.get(j) {
            Some((K::CURRENCY, r)) if r.len() >= 2 => self.src.get(r.clone()),
            _ => None,
        }
    }

    /// The value of a `NUMBER` at `j` that parses.
    #[inline]
    fn number(&self, j: usize) -> Option<rust_decimal::Decimal> {
        if !self.is(j, K::NUMBER) {
            return None;
        }
        parse_decimal_token(self.text(j))
    }

    /// The text of a `STRING` at `j` that holds no line break.
    #[inline]
    fn one_line_string(&self, j: usize) -> Option<&'s str> {
        if !self.is(j, K::STRING) {
            return None;
        }
        let text = self.text(j);
        (!text.as_bytes().contains(&b'\n')).then_some(text)
    }

    /// The end of a line at `j`: `[WS] NL`, or with `comment`, `[WS [COMMENT]]
    /// NL`, the comment's text pushed there. Returns the index past the
    /// `NEWLINE` and where it starts. A line with no `NEWLINE` (the end of
    /// the text) is not one.
    #[inline]
    fn line_end(&self, mut j: usize, comment: Option<&mut Vec<String>>) -> Option<(usize, usize)> {
        if self.is(j, K::WHITESPACE) {
            j += 1;
            // Only a `;` comment after a blank: one glued to a token is a
            // column-0 comment by the descendants walk's rule.
            if let Some(comments) = comment
                && self.is(j, K::COMMENT)
            {
                comments.push(self.text(j).to_string());
                j += 1;
            }
        }
        self.is(j, K::NEWLINE).then(|| (j + 1, self.start(j)))
    }

    /// `[MINUS] NUMBER WS CURRENCY` at `j`: the amount (a negated zero
    /// positive, `negate_python`, as `green::simple_amount` reads it), its
    /// currency's text and the index past it.
    #[inline]
    fn amount(&self, mut j: usize) -> Option<(rust_decimal::Decimal, &'s str, usize)> {
        let minus = self.is(j, K::MINUS);
        if minus {
            j += 1;
        }
        let n = self.number(j)?;
        if !self.is(j + 1, K::WHITESPACE) {
            return None;
        }
        let currency = self.currency(j + 2)?;
        let n = if minus {
            rustledger_core::negate_python(n)
        } else {
            n
        };
        Some((n, currency, j + 3))
    }
}

/// Whether `leading` (the blank and comment lines an item's node takes in
/// before it) is blank lines only: a comment there is a direct child the
/// green converter declines.
fn blank_lines_only(leading: &[Token]) -> bool {
    leading
        .iter()
        .all(|(k, _)| matches!(k, K::NEWLINE | K::WHITESPACE))
}

/// Converts the item at `tokens[i]`, a top-level node of `kind` from
/// `node_start` (stripped frame) with `leading` inside it, straight from the
/// tokens, or `None` when it is not of a shape this reads (module docs).
/// Returns the directive, spanned from `node_start + bom` to the item's end
/// as the green converter spans it, and the index past the item.
///
/// `src` is the stripped text the token ranges index. `date` is the value of
/// the item's `DATE` at `tokens[i]` when the caller has it already (the
/// recorder read it, `Recorder::date_at`), else `None` and it is read here.
#[allow(clippy::too_many_arguments)]
pub(super) fn parse_item(
    src: &str,
    tokens: &[Token],
    i: usize,
    kind: K,
    node_start: usize,
    leading: &[Token],
    bom: usize,
    strings: &mut ParseStrings,
    scratch: &mut Scratch,
    date: Option<NaiveDate>,
) -> Option<(Spanned<Directive>, usize)> {
    if !blank_lines_only(leading) {
        return None;
    }
    let c = Cursor {
        src,
        tokens,
        item_date: date,
    };
    // `green::plain_value_directive` takes no line break before the date: a
    // `price` or `balance` after a blank line is the red converter's.
    let after_blank_line = || leading.iter().any(|(k, _)| *k == K::NEWLINE);
    match kind {
        K::TRANSACTION => transaction(&c, i, node_start, bom, strings, scratch),
        K::PRICE_DIRECTIVE if !after_blank_line() => {
            value_directive(&c, i, node_start, bom, strings, K::PRICE_KW)
        }
        K::BALANCE_DIRECTIVE if !after_blank_line() => {
            value_directive(&c, i, node_start, bom, strings, K::BALANCE_KW)
        }
        _ => None,
    }
}

/// The metadata keys of one transaction or posting, to refuse a repeat (the
/// recorder's `DUP_META`).
#[derive(Default)]
struct Keys<'s> {
    keys: smallvec::SmallVec<[&'s str; 4]>,
}

impl<'s> Keys<'s> {
    /// Adds `key`; false when it was already there.
    fn insert(&mut self, key: &'s str) -> bool {
        if self.keys.contains(&key) {
            return false;
        }
        self.keys.push(key);
        true
    }
}

/// A transaction (module docs).
fn transaction<'s>(
    c: &Cursor<'_, 's>,
    i: usize,
    node_start: usize,
    bom: usize,
    strings: &mut ParseStrings,
    scratch: &mut Scratch,
) -> Option<(Spanned<Directive>, usize)> {
    // The header.
    let date = c.item_date(i)?;
    if !c.is(i + 1, K::WHITESPACE) {
        return None;
    }
    let flag_kind = c.kind(i + 2)?;
    if !matches!(flag_kind, K::STAR | K::PENDING_KW | K::TXN_KW) {
        return None;
    }
    let flag = super::green::flag_char(flag_kind, c.text(i + 2))?;
    let mut header_strings: smallvec::SmallVec<[&str; 2]> = smallvec::SmallVec::new();
    let mut tags = rustledger_core::TagSet::new();
    let mut links = rustledger_core::LinkSet::new();
    let mut j = i + 3;
    loop {
        match c.kind(j)? {
            K::NEWLINE => {
                j += 1;
                break;
            }
            K::WHITESPACE => {
                j += 1;
                match c.kind(j)? {
                    K::NEWLINE => {
                        j += 1;
                        break;
                    }
                    K::STRING
                        if tags.is_empty() && links.is_empty() && header_strings.len() < 2 =>
                    {
                        header_strings.push(c.one_line_string(j)?);
                    }
                    K::TAG => {
                        tags.insert(Tag::new(c.text(j).trim_start_matches('#')));
                    }
                    K::LINK => {
                        links.insert(Link::new(c.text(j).trim_start_matches('^')));
                    }
                    _ => return None,
                }
                j += 1;
            }
            _ => return None,
        }
    }
    // The shared slot rule (#2932), on the header's kinds as the green
    // converter feeds it (it skips the trivia).
    let slots = super::txn_header::header_strings(c.tokens[i..j].iter().map(|(k, _)| *k));
    let nth = |n: usize| {
        header_strings
            .get(n)
            .and_then(|s| decode_string_token(s))
            .unwrap_or_default()
    };
    let payee = slots.payee().map(nth);
    let narration = slots.directive_narration().map(nth).unwrap_or_default();

    // The body: postings and metadata lines, to the first line that is not
    // indented content (`parser::is_indented_transaction_body_line`).
    scratch.postings.clear();
    // Left over from a transaction that bailed: start empty.
    scratch.txn_meta.clear();
    scratch.posting_meta.clear();
    let mut txn_keys: Keys<'s> = Keys::default();
    // The open posting: its indent and keys; its metadata lines are
    // `scratch.posting_meta`.
    let mut open: Option<(usize, Keys<'s>)> = None;
    while c.is(j, K::WHITESPACE) && !matches!(c.kind(j + 1), None | Some(K::NEWLINE)) {
        let indent = super::parser::indent_columns(c.text(j));
        match c.kind(j + 1) {
            Some(K::ACCOUNT) => {
                if open.take().is_some() {
                    close_posting(&mut scratch.postings, &mut scratch.posting_meta);
                }
                let (posting, next) = posting(c, j, bom, strings)?;
                scratch.postings.push(posting);
                open = Some((indent, Keys::default()));
                j = next;
            }
            Some(K::META_KEY) => {
                // Beancount attributes metadata by position: a line at least
                // as deep as the open posting is that posting's
                // (`close_open_posting_unless_attached`, `attach_on_equal`).
                if open.as_ref().is_some_and(|(at, _)| indent < *at) && open.take().is_some() {
                    close_posting(&mut scratch.postings, &mut scratch.posting_meta);
                }
                let on_posting = open.is_some();
                let (key, value, next) = meta_line(c, j)?;
                let (lines, keys) = match open.as_mut() {
                    Some((_, posting_keys)) => (&mut scratch.posting_meta, posting_keys),
                    None => (&mut scratch.txn_meta, &mut txn_keys),
                };
                // A repeated key, and a posting's `filename` / `lineno`,
                // are the recorder's `DUP_META`.
                if (on_posting && super::convert::POSTING_LOCATION_KEYS.contains(&key))
                    || !keys.insert(key)
                {
                    return None;
                }
                lines.push((strings.keys.key(key), value));
                j = next;
            }
            _ => return None,
        }
    }
    if open.take().is_some() {
        close_posting(&mut scratch.postings, &mut scratch.posting_meta);
    }
    let end = c.start(j);
    let txn = Transaction {
        date,
        flag,
        payee: payee.map(InternedStr::from),
        narration: InternedStr::from(narration),
        extras: rustledger_core::TransactionExtras::from_parts(tags, links, Default::default()),
        // A repeated key keeps its first value (#2893); none repeats here.
        meta: build_meta(&mut scratch.txn_meta).into(),
        // Exactly sized, and the scratch keeps its buffer.
        postings: {
            let mut postings = Vec::with_capacity(scratch.postings.len());
            postings.append(&mut scratch.postings);
            postings
        },
    };
    Some((
        Spanned::new(
            Directive::Transaction(txn),
            Span::new(node_start + bom, end + bom),
        ),
        j,
    ))
}

/// Gives the last posting its metadata, as `green::convert_simple_posting`
/// builds it.
fn close_posting(postings: &mut [Spanned<Posting>], lines: &mut Vec<(InternedStr, MetaValue)>) {
    let mut meta = build_meta(lines);
    if let Some(posting) = postings.last_mut() {
        drop_posting_location_keys(&mut meta);
        posting.value.meta = meta.into();
    }
}

/// A posting line at `j` (its indent): the posting, spanned from its indent
/// to its `NEWLINE`, and the index past the line.
fn posting(
    c: &Cursor<'_, '_>,
    j: usize,
    bom: usize,
    strings: &mut ParseStrings,
) -> Option<(Spanned<Posting>, usize)> {
    let start = c.start(j);
    let account = strings.account(c.text(j + 1));
    let mut comments: Vec<String> = Vec::new();
    let mut units = None;
    let mut cost: Option<CostSpec> = None;
    let mut price: Option<PriceAnnotation> = None;
    let mut k = j + 2;
    let (next, newline) = if let Some(end) = c.line_end(k, Some(&mut comments)) {
        end
    } else {
        if !c.is(k, K::WHITESPACE) {
            return None;
        }
        let (number, currency, after) = c.amount(k + 1)?;
        units = Some(IncompleteAmount::Complete(Amount::new(
            number,
            strings.currency(currency),
        )));
        k = after;
        // The cost spec's currency, to compare with the price's.
        let mut cost_currency: Option<&str> = None;
        if c.is(k, K::WHITESPACE) && c.is(k + 1, K::L_BRACE) {
            let open = k + 1;
            let mut at = open + 1;
            if c.is(at, K::WHITESPACE) {
                at += 1;
            }
            if !c.is(at, K::R_BRACE) {
                // Components separated by commas, at most one of each
                // kind (a second is the posting builder's error):
                // `NUMBER WS CURRENCY` whose number parses (else the
                // recorder's walk trigger), a `DATE` (an invalid one is
                // the recorder's, `Recorder::is_clean`), a `STRING`.
                let (mut amount, mut date, mut label) = (false, false, false);
                loop {
                    match c.kind(at)? {
                        K::NUMBER if !amount => {
                            amount = true;
                            c.number(at)?;
                            if !c.is(at + 1, K::WHITESPACE) {
                                return None;
                            }
                            cost_currency = Some(c.currency(at + 2)?);
                            at += 3;
                        }
                        K::DATE if !date => {
                            date = true;
                            at += 1;
                        }
                        K::STRING if !label => {
                            label = true;
                            c.one_line_string(at)?;
                            at += 1;
                        }
                        _ => return None,
                    }
                    if c.is(at, K::WHITESPACE) {
                        at += 1;
                    }
                    match c.kind(at)? {
                        K::R_BRACE => break,
                        K::COMMA => {
                            at += 1;
                            if c.is(at, K::WHITESPACE) {
                                at += 1;
                            }
                        }
                        _ => return None,
                    }
                }
            }
            cost = Some(cost_spec_from_tokens(
                (open..=at).map(|t| c.tok(t)),
                |text| strings.currency(text),
            ));
            k = at + 1;
        }
        if c.is(k, K::WHITESPACE) && matches!(c.kind(k + 1), Some(K::AT | K::AT_AT)) {
            let total = c.is(k + 1, K::AT_AT);
            if !c.is(k + 2, K::WHITESPACE) || c.is(k + 3, K::MINUS) {
                return None;
            }
            let (number, currency, after) = c.amount(k + 3)?;
            // Both currencies written and different: the posting
            // builder's error (`posting_builder_error`).
            if cost_currency.is_some_and(|cost| cost != currency) {
                return None;
            }
            price = Some(PriceAnnotation {
                kind: if total {
                    PriceKind::Total
                } else {
                    PriceKind::Unit
                },
                amount: Some(IncompleteAmount::Complete(Amount::new(
                    number,
                    strings.currency(currency),
                ))),
            });
            k = after;
        }
        c.line_end(k, Some(&mut comments))?
    };
    Some((
        Spanned::new(
            Posting {
                account,
                units,
                cost: cost.map(Box::new),
                price: price.map(Box::new),
                flag: None,
                meta: Default::default(),
                comments: rustledger_core::PostingComments::from_parts(Vec::new(), comments),
                booking: Default::default(),
            },
            Span::new(start + bom, newline + bom),
        ),
        next,
    ))
}

/// A metadata line at `j` (its indent): its key (without the colon), its
/// value and the index past the line.
///
/// The line runs to its `NEWLINE` (the builder's `META_ENTRY`), holds no
/// multi-line string and no link (the descendants walk's), and passes the
/// recorder's metadata rules, which are called here as the recorder calls
/// them (`Recorder::meta`): a plain line needs no look, any other must give
/// `first_meta_defect`, `unevaluable_meta_value` and
/// `meta_number_beyond_precision` nothing.
fn meta_line<'s>(
    c: &Cursor<'_, 's>,
    j: usize,
) -> Option<(&'s str, rustledger_core::MetaValue, usize)> {
    let key = c.text(j + 1).strip_suffix(':')?;
    let mut k = j + 2;
    loop {
        match c.kind(k)? {
            K::NEWLINE => break,
            K::LINK => return None,
            K::STRING => {
                c.one_line_string(k)?;
            }
            _ => {}
        }
        k += 1;
    }
    let next = k + 1;
    // The line as the recorder reads it (`line_checks::header_line_tokens`:
    // past the indent, before the `NEWLINE`).
    let line = &c.tokens[j + 1..k];
    if !super::directive_header::is_plain_meta_line(line) {
        let end = c.start(k);
        if super::directive_header::first_meta_defect(line, end, c.src).is_some()
            || super::convert::unevaluable_meta_value(line, c.src).is_some()
            || super::convert::meta_number_beyond_precision(line, c.src).is_some()
        {
            return None;
        }
    }
    // Every token of the `META_ENTRY` node, as `green::meta_value` reads it.
    let value = meta_value_from_tokens((j..next).map(|t| c.tok(t)));
    Some((key, value, next))
}

/// A `price` or `balance` directive of the plain shape (module docs), as
/// `green::convert_price` and `green::convert_balance` read it.
fn value_directive(
    c: &Cursor<'_, '_>,
    i: usize,
    node_start: usize,
    bom: usize,
    strings: &mut ParseStrings,
    keyword: K,
) -> Option<(Spanned<Directive>, usize)> {
    let date = c.item_date(i)?;
    if !(c.is(i + 1, K::WHITESPACE)
        && c.is(i + 2, keyword)
        && c.is(i + 3, K::WHITESPACE)
        && c.is(i + 5, K::WHITESPACE)
        && c.is(i + 7, K::WHITESPACE))
    {
        return None;
    }
    let subject = i + 4;
    let number = c.number(i + 6)?;
    let currency = c.currency(i + 8)?;
    let (next, _) = c.line_end(i + 9, None)?;
    // A line indented after it continues the directive (metadata, or a
    // comment before metadata) or stands on its own; either way not this
    // shape. A blank line of spaces ends it.
    if c.is(next, K::WHITESPACE) && !matches!(c.kind(next + 1), None | Some(K::NEWLINE)) {
        return None;
    }
    let span = Span::new(node_start + bom, c.start(next) + bom);
    let directive = if keyword == K::PRICE_KW {
        let base = c.currency(subject)?;
        Directive::Price(Price {
            date,
            currency: strings.currency(base),
            amount: Amount::new(number, strings.currency(currency)),
            meta: Default::default(),
        })
    } else {
        if !c.is(subject, K::ACCOUNT) {
            return None;
        }
        Directive::Balance(Balance {
            date,
            account: strings.account(c.text(subject)),
            amount: Amount::new(number, strings.currency(currency)),
            tolerance: None,
            meta: Default::default(),
        })
    };
    Some((Spanned::new(directive, span), next))
}
