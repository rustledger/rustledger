//! Token-sequence validation for the header lines of the non-transaction
//! directives (#2802, stage 1) and for metadata lines (stage 2, see
//! [`first_meta_defect`]).
//!
//! Our CST parser groups a directive's header line into flat tokens and each
//! `convert_*` reads the fields it wants and ignores the rest, so a token with
//! no place in the directive was dropped in silence: `2024-01-01 open! Assets:A`
//! loaded clean here and is a syntax error in beancount, and `rledger format`
//! then deleted the `!`. Worse, `open Assets:A U*SD` loaded as the currency list
//! `U,SD`.
//!
//! This module re-imposes beancount's grammar on the header line, one small
//! recognizer per directive, taken from `beancount/parser/grammar.y` (3.2.3):
//!
//! ```text
//! open      : DATE OPEN account currency_list opt_booking eol
//! close     : DATE CLOSE account eol
//! commodity : DATE COMMODITY currency eol
//! pad       : DATE PAD account account eol
//! balance   : DATE BALANCE account amount_tolerance eol
//! price     : DATE PRICE currency amount eol
//! event     : DATE EVENT STRING STRING eol
//! query     : DATE QUERY STRING STRING eol
//! note      : DATE NOTE account STRING tags_links eol
//! document  : DATE DOCUMENT account filename tags_links eol
//! custom    : DATE CUSTOM STRING custom_value_list eol
//! option    : OPTION STRING STRING eol
//! include   : INCLUDE STRING eol
//! plugin    : PLUGIN STRING eol | PLUGIN STRING STRING eol
//! pushtag   : PUSHTAG TAG eol            poptag : POPTAG TAG eol
//! pushmeta  : PUSHMETA key_value eol     popmeta : POPMETA KEY COLON eol
//!
//! currency_list    : %empty | currency | currency_list COMMA currency
//! opt_booking      : STRING | %empty
//! amount           : number_expr currency
//! amount_tolerance : number_expr currency | number_expr TILDE number_expr currency
//! tags_links       : %empty | tags_links LINK | tags_links TAG
//! custom_value     : STRING | DATE | BOOL | amount | number_expr | account
//! key_value_value  : STRING | account | DATE | currency | TAG | BOOL | NONE
//!                  | number_expr | amount | %empty
//! number_expr      : NUMBER | number_expr (PLUS|MINUS|ASTERISK|SLASH) number_expr
//!                  | (MINUS|PLUS) number_expr | LPAREN number_expr RPAREN
//! ```
//!
//! Two consequences of following it exactly, both beancount's behavior:
//!
//! - `currency_list COMMA currency` reduces from `%empty`, so ONE leading
//!   comma is valid (`open Assets:A , USD,EUR`), and two are not.
//! - Only `;` starts a comment in the middle of a line. beancount lexes `%` as
//!   a `FLAG` token and `#!` / `#+` as `HASH` and a flag or `PLUS`, so all
//!   three are syntax errors mid-line. Our lexer read each as a comment that
//!   runs to the end of the line, which silently commented out the rest of the
//!   header (`open Assets:A % USD`); it now lexes them as beancount does
//!   (#2802, #2928), so they are reported here as unexpected, with a hint
//!   that only `;` starts a comment there.
//!
//! # One rule, one walker
//!
//! The non-transaction converters are shared by the green and red paths (only
//! transactions have a green fast path), so this check runs from the shared
//! directive loop in `convert::parse_via_cst_inner` and needs no green
//! mirror. Transaction headers keep their own rule in [`super::txn_header`].
//!
//! Like that module, the check is over `(SyntaxKind, Range<usize>)` pairs and
//! reports only the first problem: beancount stops at the first syntax error
//! on a line, and `A:*:B`-style junk lexes into several tokens that would each
//! be unexpected.

use crate::SyntaxKind as K;
use std::ops::Range;

/// The first token of a header line that beancount's grammar does not accept.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct HeaderDefect {
    /// The offending token; when the line ends before the grammar is
    /// satisfied, the last token on it.
    pub(super) range: Range<usize>,
    /// What the grammar would have accepted there, for the message.
    pub(super) expected: &'static str,
    /// The token's kind; `None` at the end of the line.
    pub(super) found: Option<K>,
}

/// The beancount keyword of a non-transaction directive node, or `None` for
/// any other kind (transactions included: they are checked elsewhere).
pub(super) const fn directive_keyword(kind: K) -> Option<&'static str> {
    Some(match kind {
        K::OPEN_DIRECTIVE => "open",
        K::CLOSE_DIRECTIVE => "close",
        K::COMMODITY_DIRECTIVE => "commodity",
        K::PAD_DIRECTIVE => "pad",
        K::BALANCE_DIRECTIVE => "balance",
        K::PRICE_DIRECTIVE => "price",
        K::EVENT_DIRECTIVE => "event",
        K::QUERY_DIRECTIVE => "query",
        K::NOTE_DIRECTIVE => "note",
        K::DOCUMENT_DIRECTIVE => "document",
        K::CUSTOM_DIRECTIVE => "custom",
        K::OPTION_DIRECTIVE => "option",
        K::INCLUDE_DIRECTIVE => "include",
        K::PLUGIN_DIRECTIVE => "plugin",
        K::PUSHTAG_DIRECTIVE => "pushtag",
        K::POPTAG_DIRECTIVE => "poptag",
        K::PUSHMETA_DIRECTIVE => "pushmeta",
        K::POPMETA_DIRECTIVE => "popmeta",
        _ => return None,
    })
}

type Step = Result<(), HeaderDefect>;

/// A cursor over the header's significant tokens.
struct Cursor<I: Iterator<Item = (K, Range<usize>)>> {
    tokens: std::iter::Peekable<I>,
    /// The last token consumed, where a defect at the end of the line points.
    /// It must be a real token inside the directive, not an empty range at its
    /// end: the error-tolerant formatter copies a directive verbatim only when
    /// an error OVERLAPS it, and an empty range at the end of a file overlaps
    /// nothing, so `pushtag` at EOF was rebuilt as `pushtag ` and then trimmed
    /// to `pushtag` on the next pass, which is not idempotent.
    last: Range<usize>,
}

impl<I: Iterator<Item = (K, Range<usize>)>> Cursor<I> {
    fn peek(&mut self) -> Option<K> {
        self.tokens.peek().map(|(k, _)| *k)
    }

    fn bump(&mut self) {
        if let Some((_, range)) = self.tokens.next() {
            self.last = range;
        }
    }

    fn defect(&mut self, expected: &'static str) -> HeaderDefect {
        match self.tokens.peek() {
            Some((kind, range)) => HeaderDefect {
                // A mid-line `%` token runs to the end of the line; point at
                // the one character beancount objects to. (A mid-line `#!` or
                // `#+` lexes as a `#` and the token after it, #2928.)
                range: match kind {
                    K::PERCENT_COMMENT => range.start..range.start + 1,
                    _ => range.clone(),
                },
                expected,
                found: Some(*kind),
            },
            None => HeaderDefect {
                range: self.last.clone(),
                expected,
                found: None,
            },
        }
    }

    /// Consume one token of `kind`, or report what was found instead.
    fn expect(&mut self, kind: K, expected: &'static str) -> Step {
        if self.peek() == Some(kind) {
            self.bump();
            Ok(())
        } else {
            Err(self.defect(expected))
        }
    }

    /// Consume one token if it is `kind`.
    fn eat(&mut self, kind: K) -> bool {
        let hit = self.peek() == Some(kind);
        if hit {
            self.bump();
        }
        hit
    }

    /// The header must end here.
    fn finish(&mut self) -> Step {
        if self.peek().is_none() {
            Ok(())
        } else {
            Err(self.defect("the end of the line"))
        }
    }
}

const fn starts_number_expr(kind: Option<K>) -> bool {
    matches!(kind, Some(K::NUMBER | K::PLUS | K::MINUS | K::L_PAREN))
}

/// `number_expr`. The left-recursive binary rules and the prefix sign rules
/// accept exactly the strings `unary (op unary)*`, where
/// `unary := sign* (NUMBER | '(' number_expr ')')`, which is what this reads;
/// precedence decides the VALUE, never which strings parse.
///
/// The open `(`s are a count, not recursion, so a deeply nested expression
/// costs no call stack (#3188).
fn number_expr<I: Iterator<Item = (K, Range<usize>)>>(c: &mut Cursor<I>) -> Step {
    let mut open_parens = 0usize;
    loop {
        // `unary`: its signs and `(`s, down to a NUMBER.
        loop {
            match c.peek() {
                Some(K::PLUS | K::MINUS) => c.bump(),
                Some(K::L_PAREN) => {
                    c.bump();
                    open_parens += 1;
                }
                Some(K::NUMBER) => {
                    c.bump();
                    break;
                }
                _ => return Err(c.defect("a number")),
            }
        }
        // An operator asks for the next `unary`; otherwise each open group
        // must close here, the expression ending with the outermost.
        loop {
            if matches!(c.peek(), Some(K::PLUS | K::MINUS | K::STAR | K::SLASH)) {
                c.bump();
                break;
            }
            if open_parens == 0 {
                return Ok(());
            }
            c.expect(K::R_PAREN, "`)`")?;
            open_parens -= 1;
        }
    }
}

/// `tags_links`: any run of tags and links.
fn tags_links<I: Iterator<Item = (K, Range<usize>)>>(c: &mut Cursor<I>) {
    while matches!(c.peek(), Some(K::TAG | K::LINK)) {
        c.bump();
    }
}

/// `key_value_value`: what may follow a metadata key, on a metadata line or
/// after `pushmeta`.
fn key_value_value<I: Iterator<Item = (K, Range<usize>)>>(c: &mut Cursor<I>) -> Step {
    match c.peek() {
        Some(
            K::STRING
            | K::ACCOUNT
            | K::DATE
            | K::CURRENCY
            | K::TAG
            | K::BOOL_TRUE
            | K::BOOL_FALSE
            | K::NULL_KW,
        ) => c.bump(),
        k if starts_number_expr(k) => {
            number_expr(c)?;
            // `amount : number_expr currency`
            c.eat(K::CURRENCY);
        }
        // `%empty`
        _ => {}
    }
    Ok(())
}

/// The body of each directive's rule, after its `DATE` and keyword.
fn directive_body<I: Iterator<Item = (K, Range<usize>)>>(directive: K, c: &mut Cursor<I>) -> Step {
    match directive {
        K::OPEN_DIRECTIVE => {
            c.expect(K::ACCOUNT, "an account")?;
            // `currency_list`: from `%empty`, `currency_list COMMA currency`
            // allows one leading comma.
            if c.eat(K::COMMA) {
                c.expect(K::CURRENCY, "a currency")?;
            } else {
                c.eat(K::CURRENCY);
            }
            while c.eat(K::COMMA) {
                c.expect(K::CURRENCY, "a currency")?;
            }
            c.eat(K::STRING);
        }
        K::CLOSE_DIRECTIVE => c.expect(K::ACCOUNT, "an account")?,
        K::COMMODITY_DIRECTIVE => c.expect(K::CURRENCY, "a currency")?,
        K::PAD_DIRECTIVE => {
            c.expect(K::ACCOUNT, "an account")?;
            c.expect(K::ACCOUNT, "the source account")?;
        }
        K::BALANCE_DIRECTIVE => {
            c.expect(K::ACCOUNT, "an account")?;
            number_expr(c)?;
            if c.eat(K::TILDE) {
                number_expr(c)?;
            }
            c.expect(K::CURRENCY, "a currency")?;
        }
        K::PRICE_DIRECTIVE => {
            c.expect(K::CURRENCY, "a currency")?;
            number_expr(c)?;
            c.expect(K::CURRENCY, "a currency")?;
        }
        K::EVENT_DIRECTIVE | K::QUERY_DIRECTIVE | K::OPTION_DIRECTIVE => {
            c.expect(K::STRING, "a string")?;
            c.expect(K::STRING, "a string")?;
        }
        K::NOTE_DIRECTIVE | K::DOCUMENT_DIRECTIVE => {
            c.expect(K::ACCOUNT, "an account")?;
            c.expect(K::STRING, "a string")?;
            tags_links(c);
        }
        K::CUSTOM_DIRECTIVE => {
            c.expect(K::STRING, "a string")?;
            loop {
                match c.peek() {
                    None => break,
                    Some(K::STRING | K::DATE | K::BOOL_TRUE | K::BOOL_FALSE | K::ACCOUNT) => {
                        c.bump();
                    }
                    k if starts_number_expr(k) => {
                        number_expr(c)?;
                        // `amount : number_expr currency`
                        c.eat(K::CURRENCY);
                    }
                    _ => return Err(c.defect("a custom value")),
                }
            }
        }
        K::INCLUDE_DIRECTIVE => c.expect(K::STRING, "a string")?,
        K::PLUGIN_DIRECTIVE => {
            c.expect(K::STRING, "a string")?;
            c.eat(K::STRING);
        }
        K::PUSHTAG_DIRECTIVE | K::POPTAG_DIRECTIVE => c.expect(K::TAG, "a tag")?,
        K::PUSHMETA_DIRECTIVE => {
            // Our lexer folds beancount's `KEY COLON` into one `META_KEY`.
            c.expect(K::META_KEY, "a metadata key")?;
            key_value_value(c)?;
        }
        K::POPMETA_DIRECTIVE => c.expect(K::META_KEY, "a metadata key")?,
        _ => {}
    }
    c.finish()
}

/// Tokens skipped anywhere in the header.
///
/// `COMMENT` is `;` to the end of the line, so nothing significant follows it.
/// A `BOM` is reported as `BomInDirectiveBody` elsewhere; it must not be
/// reported twice.
const fn is_skipped(kind: K) -> bool {
    matches!(kind, K::WHITESPACE | K::COMMENT | K::BOM)
}

/// The first defect in a non-transaction directive's header line, if any.
///
/// `tokens` is the header region only: from the directive's first content
/// token (its `DATE`, or the keyword of an undated directive) up to but not
/// including the `NEWLINE` that ends the line. `end` is where that region
/// ends, used for a defect at the end of the line. `src` is the text the
/// ranges index (read only to tell a run of plain digits apart). Ranges are
/// echoed back in whatever frame the caller uses.
///
/// Returns `None` for a kind that [`directive_keyword`] does not name.
pub(super) fn first_header_defect(
    directive: K,
    tokens: &[(K, Range<usize>)],
    end: usize,
    src: &str,
) -> Option<HeaderDefect> {
    directive_keyword(directive)?;
    let mut c = Cursor {
        tokens: tokens
            .iter()
            .filter(|(k, _)| !is_skipped(*k))
            .cloned()
            .peekable(),
        last: end..end,
    };
    // The leading `DATE` and the keyword are what made the parser build this
    // node, so they are present; consume them without re-checking which.
    if c.peek() == Some(K::DATE) {
        c.bump();
    }
    c.bump();
    let grammar = directive_body(directive, &mut c).err();
    earliest([grammar, glued_one_letter_currency(tokens, src)])
}

/// The defect that starts first on the line; on a tie, the first listed.
fn earliest<const N: usize>(defects: [Option<HeaderDefect>; N]) -> Option<HeaderDefect> {
    defects.into_iter().flatten().min_by_key(|d| d.range.start)
}

/// A one-letter currency with something other than whitespace right after it.
///
/// beancount lexes a lone capital letter as `CAPITAL` (its one-letter
/// currency) only when whitespace or a newline follows it (`[A-Z]/[ \t\n]` in
/// `lexer.l`); two or more letters are a `CURRENCY` wherever they end. So
/// `open Assets:A U,SD` is not a list of `U` and `SD` there but the invalid
/// token `U,SD`, while our lexer reads a `CURRENCY` `U`, a comma, and `SD`.
/// The same holds before a `\r` (`1 D\r\n`, #2802 stage 3): `Invalid token: 'D'`
/// in beancount. `src` is the text the ranges index.
///
/// Deliberately more lenient than beancount at the very end of a file with no
/// final newline, where beancount also rejects the letter (nothing follows
/// it). `rledger format` adds that newline, after which beancount accepts the
/// file, so reporting it would make formatting change an erroring file into a
/// clean one on the second pass: not idempotent, which a formatter must be.
/// Pinned by `test_parse_reports_a_one_letter_currency_before_cr_but_not_at_eof`.
fn glued_one_letter_currency(tokens: &[(K, Range<usize>)], src: &str) -> Option<HeaderDefect> {
    tokens.iter().find_map(|(kind, range)| {
        let next = src.as_bytes().get(range.end);
        (*kind == K::CURRENCY
            && range.len() == 1
            && !matches!(next, None | Some(b' ' | b'\t' | b'\n')))
        .then(|| HeaderDefect {
            range: range.clone(),
            expected: "a space after a one-letter currency",
            found: Some(K::CURRENCY),
        })
    })
}

/// Whether `tokens` (a metadata line, as [`first_meta_defect`] takes it) is
/// `key: value` with one value token of a kind `key_value_value` takes
/// whole (a string, account, date, tag, boolean, `NULL`, or a currency of two
/// or more letters), and only blanks and a comment besides. Such a line has
/// no defect by [`first_meta_defect`]'s rule, and its value is no expression
/// (`convert::unevaluable_meta_value`), so the metadata check has nothing to
/// report on it; `MetaCheck::line` replays both under a debug assertion. A
/// shortcut, not a second grammar: any other shape goes through the rule.
pub(super) fn is_plain_meta_line(tokens: &[(K, Range<usize>)]) -> bool {
    let mut significant = tokens
        .iter()
        .filter(|(k, _)| !matches!(k, K::WHITESPACE | K::COMMENT));
    matches!(significant.next(), Some((K::META_KEY, _)))
        && match significant.next() {
            Some((
                K::STRING
                | K::ACCOUNT
                | K::DATE
                | K::TAG
                | K::BOOL_TRUE
                | K::BOOL_FALSE
                | K::NULL_KW,
                _,
            )) => true,
            Some((K::CURRENCY, currency)) => currency.len() >= 2,
            _ => false,
        }
        && significant.next().is_none()
}

/// The first defect in a metadata line (`key: value` under a directive, a
/// transaction or a posting; stage 2 of #2802), if any. beancount's rule is
/// `key_value_line : INDENT key_value eol` with `key_value : KEY COLON
/// key_value_value`, the same `key_value` that follows `pushmeta`.
///
/// `tokens` is the line from its `META_KEY` up to but not including the
/// `NEWLINE`; `end` is where it ends; `src` is the text the ranges index.
/// Ranges are echoed back in the caller's frame.
///
/// Stricter than beancount in one place, deliberately, because our lexer
/// splits a token beancount reads whole and the pieces used to load as a wrong
/// value with no error: a number with doubled thousands separators: beancount's `NUMBER` is
///   `[0-9][0-9,]+[0-9]`, so `kk: 1,,000` is 1000 there, and ours lexes `1`,
///   `,`, `,`, `000`, which loaded as the integer 1. The stray comma is
///   reported here by the grammar; a posting amount (`1,,000 USD`) and a
///   header amount (`balance Assets:A 1,,000 USD`) already reported it.
///
/// Pinned by `test_parse_reports_doubled_thousands_separators_instead_of_misreading_them`.
pub(super) fn first_meta_defect(
    tokens: &[(K, Range<usize>)],
    end: usize,
    src: &str,
) -> Option<HeaderDefect> {
    let mut c = Cursor {
        tokens: tokens
            .iter()
            .filter(|(k, _)| !is_skipped(*k))
            .cloned()
            .peekable(),
        last: end..end,
    };
    let grammar = c
        .expect(K::META_KEY, "a metadata key")
        .and_then(|()| key_value_value(&mut c))
        .and_then(|()| c.finish())
        .err();
    earliest([grammar, glued_one_letter_currency(tokens, src)])
}

/// `maybe_number maybe_currency`: what may stand for the units of a posting,
/// or follow `@` / `@@`. Both halves are optional.
fn incomplete_amount<I: Iterator<Item = (K, Range<usize>)>>(c: &mut Cursor<I>) -> Step {
    if starts_number_expr(c.peek()) {
        number_expr(c)?;
    }
    c.eat(K::CURRENCY);
    Ok(())
}

/// One `cost_comp`: `compound_amount | DATE | STRING | ASTERISK`, where
///
/// ```text
/// compound_amount : maybe_number currency
///                 | number_expr maybe_currency
///                 | maybe_number HASH maybe_number currency
/// ```
///
/// `hash_taken` is set when the opener was the fused `{#`, whose `#` begins
/// the first component. `ASTERISK` (cost merging) is grammatical. beancount's
/// builder rejects it; ours deliberately does not, since rledger implements
/// cost merging (see `convert::posting_builder_errors`).
fn cost_comp<I: Iterator<Item = (K, Range<usize>)>>(c: &mut Cursor<I>, hash_taken: bool) -> Step {
    if !hash_taken && matches!(c.peek(), Some(K::DATE | K::STRING | K::STAR)) {
        c.bump();
        return Ok(());
    }
    let number = !hash_taken && starts_number_expr(c.peek());
    if number {
        number_expr(c)?;
    }
    if hash_taken || c.eat(K::HASH) {
        if starts_number_expr(c.peek()) {
            number_expr(c)?;
        }
        return c.expect(K::CURRENCY, "a currency");
    }
    if number {
        c.eat(K::CURRENCY);
        Ok(())
    } else {
        c.expect(K::CURRENCY, "a cost component")
    }
}

/// `cost_spec`: `{ cost_comp_list }` or `{{ cost_comp_list }}`, where
/// `cost_comp_list : %empty | cost_comp | cost_comp_list COMMA cost_comp`.
/// As for an `open` currency list, reducing from `%empty` allows ONE leading
/// comma (`{, 2 USD}`), and two are not.
fn cost_spec<I: Iterator<Item = (K, Range<usize>)>>(c: &mut Cursor<I>) -> Step {
    let (close, after_component, mut hash_taken) = match c.peek() {
        Some(K::L_BRACE) => (K::R_BRACE, "`,` or `}`", false),
        // Our lexer fuses `{#`; beancount reads `{` then `#`.
        Some(K::L_BRACE_HASH) => (K::R_BRACE, "`,` or `}`", true),
        Some(K::L_DOUBLE_BRACE) => (K::R_DOUBLE_BRACE, "`,` or `}}`", false),
        _ => return Ok(()),
    };
    c.bump();
    if !hash_taken {
        if c.eat(close) {
            return Ok(());
        }
        // The one leading comma; a component must follow it.
        c.eat(K::COMMA);
    }
    loop {
        cost_comp(c, hash_taken)?;
        hash_taken = false;
        if c.eat(close) {
            return Ok(());
        }
        if !c.eat(K::COMMA) {
            return Err(c.defect(after_component));
        }
    }
}

/// The first defect in a posting line (stage 3 of #2802), if any. beancount's
/// rule is
///
/// ```text
/// posting : INDENT optflag account incomplete_amount cost_spec eol
///         | INDENT optflag account incomplete_amount cost_spec AT price_annotation eol
///         | INDENT optflag account incomplete_amount cost_spec ATAT price_annotation eol
///         | INDENT optflag account eol
/// optflag : %empty | ASTERISK | HASH | FLAG | CAPITAL
/// price_annotation : incomplete_amount
/// ```
///
/// `tokens` is the line from its flag or account (the indent excluded) up to
/// but not including the `NEWLINE`, with the tokens inside its `AMOUNT`,
/// `COST_SPEC` and `PRICE_ANNOTATION` nodes flattened in; `end` is where it
/// ends; `src` is the text the ranges index. Ranges are echoed back in the
/// caller's frame.
///
/// The cost-spec rule here is the full grammar. `cost_spec_shape` keeps its
/// narrower rule (an empty component, junk after a complete one) because the
/// converter also asks it whether a spec's number may be trusted; the two
/// agree on everything that rule reports, which the stray-character matrix
/// pins, and a posting it already reported is not checked again here.
pub(super) fn first_posting_defect(
    tokens: &[(K, Range<usize>)],
    end: usize,
    src: &str,
) -> Option<HeaderDefect> {
    if is_plain_posting(tokens) {
        debug_assert!(
            full_posting_check(tokens, end, src).is_none(),
            "a plain posting has a defect: {tokens:?}"
        );
        return None;
    }
    full_posting_check(tokens, end, src)
}

/// Whether `tokens` (a posting line, as [`first_posting_defect`] takes it) is
/// one of the shapes nearly every posting has: an account, optionally
/// followed by `[-]number currency`, a cost `{c, ...}` whose components are
/// each `[-]number currency`, a date or a string (or `{}`, no component at
/// all), and a price `@ [-]number
/// currency` or `@@ ...`; no flag, and every currency two or more letters.
/// Such a line has no defect by [`full_posting_check`]'s rules: no `optflag`
/// is taken (the first token is the account), `incomplete_amount` reads the
/// signed number and the currency, `cost_spec` reads each component
/// (`cost_comp`) up to the closing brace, the price is an `incomplete_amount`
/// again, the line ends there, no one-letter currency is glued to anything,
/// and there is no `{#`. Checked against the full rule by a debug assertion
/// in [`first_posting_defect`], so every debug test run replays it. A
/// shortcut, not a second grammar: any other shape goes through the full
/// rule. (The posting builder's own checks on a cost or price,
/// `convert::posting_builder_errors`, run either way.)
fn is_plain_posting(tokens: &[(K, Range<usize>)]) -> bool {
    // `[-]number currency`, the currency of two or more letters.
    fn amount(t: &mut std::iter::Peekable<impl Iterator<Item = (K, usize)>>) -> bool {
        if t.peek().is_some_and(|(k, _)| *k == K::MINUS) {
            t.next();
        }
        matches!(t.next(), Some((K::NUMBER, _)))
            && matches!(t.next(), Some((K::CURRENCY, len)) if len >= 2)
    }
    let mut significant = tokens
        .iter()
        .filter(|(k, _)| !is_skipped(*k))
        .map(|(k, r)| (*k, r.len()))
        .peekable();
    if !matches!(significant.next(), Some((K::ACCOUNT, _))) {
        return false;
    }
    if significant.peek().is_none() {
        return true;
    }
    if !amount(&mut significant) {
        return false;
    }
    if let Some((open @ (K::L_BRACE | K::L_DOUBLE_BRACE), _)) = significant.peek().copied() {
        significant.next();
        let close = if open == K::L_BRACE {
            K::R_BRACE
        } else {
            K::R_DOUBLE_BRACE
        };
        // `{}`: no component at all, the cost the booking infers (a sale's).
        if significant.peek().is_some_and(|(k, _)| *k == close) {
            significant.next();
        } else {
            loop {
                match significant.peek() {
                    Some((K::DATE | K::STRING, _)) => {
                        significant.next();
                    }
                    _ => {
                        if !amount(&mut significant) {
                            return false;
                        }
                    }
                }
                match significant.next() {
                    Some((K::COMMA, _)) => {}
                    Some((k, _)) if k == close => break,
                    _ => return false,
                }
            }
        }
    }
    if let Some((K::AT | K::AT_AT, _)) = significant.peek() {
        significant.next();
        if !amount(&mut significant) {
            return false;
        }
    }
    significant.next().is_none()
}

/// [`first_posting_defect`], always by the full rule.
fn full_posting_check(tokens: &[(K, Range<usize>)], end: usize, src: &str) -> Option<HeaderDefect> {
    let mut c = Cursor {
        tokens: tokens
            .iter()
            .filter(|(k, _)| !is_skipped(*k))
            .cloned()
            .peekable(),
        last: end..end,
    };
    let grammar = (|| {
        if matches!(c.peek(), Some(K::STAR | K::HASH | K::FLAG | K::PENDING_KW))
            || tokens
                .iter()
                .find(|(k, _)| !is_skipped(*k))
                .is_some_and(|(k, r)| *k == K::CURRENCY && r.len() == 1)
        {
            c.bump();
        }
        c.expect(K::ACCOUNT, "an account")?;
        incomplete_amount(&mut c)?;
        cost_spec(&mut c)?;
        if c.eat(K::AT) || c.eat(K::AT_AT) {
            incomplete_amount(&mut c)?;
        }
        c.finish()
    })()
    .err();
    earliest([
        grammar,
        glued_one_letter_currency(tokens, src),
        tag_after_brace_hash(tokens, src),
    ])
}

/// `{#2 USD}`: our lexer reads the fused opener `{#` and then `2`; beancount
/// reads `{` and then the TAG `#2` (its `#[A-Za-z0-9\-_/.]+`), a syntax error
/// in a cost spec. `{# 2 USD}`, with the space, is `{`, `#`, `2` in both.
fn tag_after_brace_hash(tokens: &[(K, Range<usize>)], src: &str) -> Option<HeaderDefect> {
    tokens.windows(2).find_map(|pair| {
        let [(K::L_BRACE_HASH, open), (next, range)] = pair else {
            return None;
        };
        let tag_char = |c: char| c.is_ascii_alphanumeric() || "-_/.".contains(c);
        (open.end == range.start
            && src
                .get(range.clone())
                .and_then(|t| t.chars().next())
                .is_some_and(tag_char))
        .then(|| HeaderDefect {
            range: open.start + 1..range.end,
            expected: "a space after `#`: beancount reads it as a tag here",
            found: Some(*next),
        })
    })
}

/// Diagnostic text for a defect. `place` names where it is (`"the open
/// directive"`, `"a metadata line"`); `text` is the source slice of the
/// reported range: the caller has the source, this module does not.
pub(super) fn defect_message(place: &str, defect: &HeaderDefect, text: &str) -> String {
    let expected = defect.expected;
    match defect.found {
        None => format!("unexpected end of line in {place}: expected {expected}"),
        // A mid-line `#` (a `#!` or `#+` lexes as one and the token after it,
        // #2928) or `%`: a comment marker only at the start of a line.
        Some(K::PERCENT_COMMENT | K::HASH | K::FLAG)
            if defect.found != Some(K::FLAG) || text == "%" =>
        {
            format!(
                "unexpected {text:?} in {place}: expected {expected}. \
             Only `;` starts a comment in the middle of a line; `{text}` starts one \
             only at the beginning of a line"
            )
        }
        Some(_) => format!("unexpected {text:?} in {place}: expected {expected}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Tokens of the given kinds and lengths, laid end to end.
    fn laid(spec: &[(K, usize)]) -> (Vec<(K, Range<usize>)>, usize) {
        let mut at = 0;
        let tokens = spec
            .iter()
            .map(|&(kind, len)| {
                let range = at..at + len;
                at += len;
                (kind, range)
            })
            .collect();
        (tokens, at)
    }

    /// The plain-line shortcuts take the shapes they are for, the full rules
    /// agree on each of them, and anything else goes to the full rules.
    #[test]
    fn test_plain_line_shortcuts_take_the_common_shapes() {
        use K::{
            ACCOUNT, AT, AT_AT, BOOL_TRUE, COMMA, COMMENT, CURRENCY, DATE, FLAG, L_BRACE,
            L_BRACE_HASH, L_DOUBLE_BRACE, META_KEY, MINUS, NUMBER, R_BRACE, R_DOUBLE_BRACE, STRING,
            WHITESPACE as WS,
        };
        let plain_postings: &[&[(K, usize)]] = &[
            &[(ACCOUNT, 9)],
            &[(ACCOUNT, 9), (WS, 2), (NUMBER, 4), (WS, 1), (CURRENCY, 3)],
            &[
                (ACCOUNT, 9),
                (WS, 2),
                (MINUS, 1),
                (NUMBER, 4),
                (WS, 1),
                (CURRENCY, 3),
                (WS, 1),
                (COMMENT, 3),
            ],
            &[
                (ACCOUNT, 9),
                (WS, 1),
                (NUMBER, 2),
                (WS, 1),
                (CURRENCY, 4),
                (WS, 1),
                (L_BRACE, 1),
                (NUMBER, 6),
                (WS, 1),
                (CURRENCY, 3),
                (R_BRACE, 1),
            ],
            &[
                (ACCOUNT, 9),
                (WS, 1),
                (MINUS, 1),
                (NUMBER, 1),
                (WS, 1),
                (CURRENCY, 4),
                (WS, 1),
                (L_BRACE, 1),
                (NUMBER, 6),
                (WS, 1),
                (CURRENCY, 3),
                (COMMA, 1),
                (WS, 1),
                (DATE, 10),
                (COMMA, 1),
                (STRING, 3),
                (R_BRACE, 1),
                (WS, 1),
                (AT, 1),
                (WS, 1),
                (NUMBER, 5),
                (WS, 1),
                (CURRENCY, 3),
            ],
            &[
                (ACCOUNT, 9),
                (WS, 1),
                (NUMBER, 2),
                (WS, 1),
                (CURRENCY, 3),
                (WS, 1),
                (L_DOUBLE_BRACE, 2),
                (NUMBER, 3),
                (WS, 1),
                (CURRENCY, 3),
                (R_DOUBLE_BRACE, 2),
                (WS, 1),
                (AT_AT, 2),
                (WS, 1),
                (NUMBER, 3),
                (WS, 1),
                (CURRENCY, 3),
            ],
            // A sale's `{}`, with and without a price.
            &[
                (ACCOUNT, 9),
                (WS, 1),
                (NUMBER, 1),
                (WS, 1),
                (CURRENCY, 3),
                (L_BRACE, 1),
                (R_BRACE, 1),
            ],
            &[
                (ACCOUNT, 9),
                (WS, 1),
                (MINUS, 1),
                (NUMBER, 1),
                (WS, 1),
                (CURRENCY, 4),
                (WS, 1),
                (L_DOUBLE_BRACE, 2),
                (R_DOUBLE_BRACE, 2),
                (WS, 1),
                (AT, 1),
                (WS, 1),
                (NUMBER, 6),
                (WS, 1),
                (CURRENCY, 3),
            ],
        ];
        for spec in plain_postings {
            let (tokens, end) = laid(spec);
            let src = " ".repeat(end);
            assert!(is_plain_posting(&tokens), "{spec:?}");
            assert!(full_posting_check(&tokens, end, &src).is_none(), "{spec:?}");
        }
        let other_postings: &[&[(K, usize)]] = &[
            &[(FLAG, 1), (WS, 1), (ACCOUNT, 9)],
            &[(ACCOUNT, 9), (WS, 1), (NUMBER, 1), (WS, 1), (CURRENCY, 1)],
            &[
                (ACCOUNT, 9),
                (WS, 1),
                (NUMBER, 1),
                (WS, 1),
                (CURRENCY, 3),
                (L_BRACE_HASH, 2),
                (NUMBER, 1),
                (WS, 1),
                (CURRENCY, 3),
                (R_BRACE, 1),
            ],
            &[
                (ACCOUNT, 9),
                (WS, 1),
                (NUMBER, 1),
                (WS, 1),
                (CURRENCY, 3),
                (L_BRACE, 1),
                (COMMA, 1),
                (R_BRACE, 1),
            ],
            &[
                (ACCOUNT, 9),
                (WS, 1),
                (NUMBER, 1),
                (WS, 1),
                (CURRENCY, 3),
                (WS, 1),
                (NUMBER, 1),
            ],
            &[(ACCOUNT, 9), (WS, 1), (CURRENCY, 3)],
        ];
        for spec in other_postings {
            assert!(!is_plain_posting(&laid(spec).0), "{spec:?}");
        }
        let plain_meta: &[&[(K, usize)]] = &[
            &[(META_KEY, 3), (WS, 1), (STRING, 5)],
            &[
                (META_KEY, 3),
                (WS, 1),
                (BOOL_TRUE, 4),
                (WS, 1),
                (COMMENT, 3),
            ],
            &[(META_KEY, 3), (WS, 1), (CURRENCY, 3)],
            &[(META_KEY, 3), (WS, 1), (DATE, 10)],
        ];
        for spec in plain_meta {
            let (tokens, end) = laid(spec);
            let src = " ".repeat(end);
            assert!(is_plain_meta_line(&tokens), "{spec:?}");
            assert!(first_meta_defect(&tokens, end, &src).is_none(), "{spec:?}");
        }
        let other_meta: &[&[(K, usize)]] = &[
            &[(META_KEY, 3)],
            &[(META_KEY, 3), (WS, 1), (NUMBER, 1)],
            &[(META_KEY, 3), (WS, 1), (CURRENCY, 1)],
            &[(META_KEY, 3), (WS, 1), (STRING, 3), (WS, 1), (STRING, 3)],
        ];
        for spec in other_meta {
            assert!(!is_plain_meta_line(&laid(spec).0), "{spec:?}");
        }
    }

    /// Lex `line` with the real lexer and run the rule over its tokens, the
    /// way the converter does.
    fn defect(line: &str) -> Option<(HeaderDefect, String)> {
        let root = crate::cst::parse_structured(line);
        let node = root.children().next().expect("one directive node");
        let mut tokens = Vec::new();
        let mut end = line.len();
        for el in node.children_with_tokens() {
            let rowan::NodeOrToken::Token(t) = el else {
                break;
            };
            let r = usize::from(t.text_range().start())..usize::from(t.text_range().end());
            if t.kind() == K::NEWLINE {
                end = r.start;
                break;
            }
            tokens.push((t.kind(), r));
        }
        first_header_defect(node.kind(), &tokens, end, line).map(|d| {
            let text = line[d.range.clone()].to_string();
            (d, text)
        })
    }

    #[test]
    fn test_first_header_defect_accepts_every_directive_shape() {
        for line in [
            "2024-01-01 open Assets:A\n",
            "2024-01-01 open Assets:A USD\n",
            "2024-01-01 open Assets:A USD,EUR \"FIFO\"\n",
            "2024-01-01 open Assets:A , USD,EUR\n",
            "2024-01-01 open Assets:A \"FIFO\"\n",
            "2024-01-01 open Assets:A USD ; a comment\n",
            "2024-01-01 close Assets:A\n",
            "2024-01-01 commodity USD\n",
            "2024-01-01 pad Assets:A Equity:B\n",
            "2024-01-01 balance Assets:A 1.00 USD\n",
            "2024-01-01 balance Assets:A 1.00 ~ 0.01 USD\n",
            "2024-01-01 balance Assets:A (1 + 2) * -3 / 4 USD\n",
            "2024-01-01 balance Assets:A - - 1 USD\n",
            "2024-01-01 balance Assets:A 1.*00 USD\n",
            "2024-01-01 price HOOL 1 + 2 USD\n",
            "2024-01-01 event \"e\" \"v\"\n",
            "2024-01-01 query \"q\" \"SELECT 1\"\n",
            "2024-01-01 note Assets:A \"n\" #t ^l #u\n",
            "2024-01-01 document Assets:A \"p.pdf\"\n",
            "2024-01-01 custom \"b\"\n",
            "2024-01-01 custom \"b\" Assets:A \"x\" 10 USD TRUE 2024-01-02 -1 (2)\n",
            "option \"title\" \"T\"\n",
            "include \"x.beancount\"\n",
            "plugin \"p\"\n",
            "plugin \"p\" \"c\"\n",
            "pushtag #t\n",
            "poptag #t\n",
            "pushmeta kk: 1\n",
            "pushmeta kk: 1 USD\n",
            "pushmeta kk: NULL\n",
            "pushmeta kk:\n",
            "2024-01-01 open Assets:A V\n",
            "2024-01-01 open Assets:A USD,V\n",
            "2024-01-01 price V 1 USD\n",
            "popmeta kk:\n",
        ] {
            assert_eq!(defect(line), None, "{line:?}");
        }
    }

    #[test]
    fn test_first_header_defect_reports_the_first_stray_token() {
        for (line, at, found_end) in [
            ("2024-01-01 open! Assets:A\n", "!", false),
            ("2024-01-01 open Assets:A USD @\n", "@", false),
            ("2024-01-01 open Assets:A U*SD\n", "U*SD", false),
            ("2024-01-01 open Assets:A ,,USD\n", ",", false),
            ("2024-01-01 open Assets:A USD,\n", ",", true),
            ("2024-01-01 price HOOL ? 10 USD\n", "?", false),
            ("2024-01-01 close! Assets:A\n", "!", false),
            ("2024-01-01 balance Assets:A 1 ~ USD\n", "USD", false),
            ("2024-01-01 custom \"b\" NULL\n", "NULL", false),
            ("2024-01-01 custom \"b\" USD\n", "USD", false),
            ("2024-01-01 event \"e\"\n", "\"e\"", true),
            ("plugin \"a\" \"b\" \"c\"\n", "\"c\"", false),
            ("pushtag #a #b\n", "#b", false),
            ("popmeta kk: 1\n", "1", false),
            ("2024-01-01 open Assets:A U,SD\n", "U,SD", false),
            ("2024-01-01 open Assets:A V, USD\n", "V,", false),
            ("2024-01-01 open Assets:A USD,E,UR\n", "E,UR", false),
        ] {
            let (d, text) = defect(line).unwrap_or_else(|| panic!("{line:?} must be rejected"));
            assert_eq!(text, at, "{line:?}");
            assert_eq!(d.found.is_none(), found_end, "{line:?}");
        }
    }

    /// Only `;` is a comment mid-line; `%` is a flag there, and `#!` and `#+`
    /// a `#` and a flag or `+` (#2928), reported at the `%` or the `#`.
    #[test]
    fn test_first_header_defect_rejects_a_mid_line_non_semicolon_comment() {
        for (line, at) in [
            ("2024-01-01 open Assets:A % USD\n", "%"),
            ("2024-01-01 open Assets:A #!x\n", "#"),
            ("2024-01-01 open Assets:A #+x\n", "#"),
        ] {
            let (d, text) = defect(line).unwrap_or_else(|| panic!("{line:?} must be rejected"));
            assert_eq!(text, at, "{line:?}");
            let msg = defect_message("the open directive", &d, &line[d.range.clone()]);
            assert!(msg.contains("Only `;` starts a comment"), "{msg}");
        }
    }

    #[test]
    fn test_first_header_defect_ignores_transactions() {
        assert_eq!(first_header_defect(K::TRANSACTION, &[], 0, ""), None);
    }

    /// The recursive descent `number_expr` was before #3188, kept as the
    /// reference the iterative one is held to.
    fn number_expr_recursive<I: Iterator<Item = (K, Range<usize>)>>(c: &mut Cursor<I>) -> Step {
        fn unary<I: Iterator<Item = (K, Range<usize>)>>(c: &mut Cursor<I>) -> Step {
            while matches!(c.peek(), Some(K::PLUS | K::MINUS)) {
                c.bump();
            }
            match c.peek() {
                Some(K::NUMBER) => {
                    c.bump();
                    Ok(())
                }
                Some(K::L_PAREN) => {
                    c.bump();
                    number_expr_recursive(c)?;
                    c.expect(K::R_PAREN, "`)`")
                }
                _ => Err(c.defect("a number")),
            }
        }
        unary(c)?;
        while matches!(c.peek(), Some(K::PLUS | K::MINUS | K::STAR | K::SLASH)) {
            c.bump();
            unary(c)?;
        }
        Ok(())
    }

    /// The iterative `number_expr` (#3188) accepts and rejects exactly what
    /// the recursive descent did, at the same token, and stops at the same
    /// place: every token sequence up to six long over the expression
    /// alphabet and a stray currency.
    #[test]
    fn test_number_expr_matches_the_recursive_descent() {
        const ALPHABET: [K; 8] = [
            K::NUMBER,
            K::PLUS,
            K::MINUS,
            K::STAR,
            K::SLASH,
            K::L_PAREN,
            K::R_PAREN,
            K::CURRENCY,
        ];
        let run =
            |kinds: &[K], f: fn(&mut Cursor<std::vec::IntoIter<(K, Range<usize>)>>) -> Step| {
                // A `Vec`'s iterator, so both readers take one nameable type.
                #[expect(clippy::needless_collect, reason = "names the iterator type")]
                let tokens: Vec<(K, Range<usize>)> = kinds
                    .iter()
                    .enumerate()
                    .map(|(i, &k)| (k, i..i + 1))
                    .collect();
                let mut c = Cursor {
                    tokens: tokens.into_iter().peekable(),
                    last: 0..0,
                };
                let step = f(&mut c);
                (step, c.last.clone(), c.peek())
            };
        let mut kinds = Vec::new();
        let mut checked = 0usize;
        for len in 0..=6u32 {
            for mut code in 0..ALPHABET.len().pow(len) {
                kinds.clear();
                for _ in 0..len {
                    kinds.push(ALPHABET[code % ALPHABET.len()]);
                    code /= ALPHABET.len();
                }
                assert_eq!(
                    run(&kinds, number_expr),
                    run(&kinds, number_expr_recursive),
                    "{kinds:?}"
                );
                checked += 1;
            }
        }
        assert_eq!(checked, (0..=6).map(|l| 8usize.pow(l)).sum::<usize>());
    }

    /// A deeply nested `number_expr` is read without recursion (#3188): on
    /// a test thread's stack, the recursive descent overflowed long before
    /// 100,000 open groups.
    #[test]
    fn test_number_expr_reads_deep_nesting_without_recursion() {
        const DEPTH: usize = 100_000;
        let mut kinds = vec![K::L_PAREN; DEPTH];
        kinds.push(K::MINUS);
        kinds.push(K::NUMBER);
        kinds.extend(std::iter::repeat_n(K::R_PAREN, DEPTH));
        let tokens = kinds.iter().enumerate().map(|(i, &k)| (k, i..i + 1));
        let mut c = Cursor {
            tokens: tokens.clone().peekable(),
            last: 0..0,
        };
        assert_eq!(number_expr(&mut c), Ok(()));
        assert_eq!(c.peek(), None);
        // One closer short: the defect is at the end of the line.
        let mut c = Cursor {
            tokens: tokens.take(kinds.len() - 1).peekable(),
            last: 0..0,
        };
        let defect = number_expr(&mut c).expect_err("one `)` short");
        assert_eq!((defect.expected, defect.found), ("`)`", None));
    }
}
