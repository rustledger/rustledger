//! The cursor the BQL grammar reads its input through, and the error it
//! keeps while reading.
//!
//! The grammar (`grammar.rs`) is a backtracking recursive descent: a rule
//! returns `Err(())` when it does not match, and the caller that has another
//! alternative rewinds to a [`Checkpoint`] and tries it. A failed rule leaves
//! the cursor where it stopped; only a caller that goes on reading rewinds it.
//!
//! What a failure records is kept here, not returned, so that alternatives
//! that all fail leave the best error among them. The rules are the ones the
//! parser had while it was written with chumsky 1.0.0-alpha.8, kept exactly
//! so that every error message and position stayed the same when it was
//! rewritten by hand (pinned by the parser's tests and the BQL tests that
//! assert on positions):
//!
//! - **Furthest failure wins.** A primitive that does not match (a
//!   character, a set of characters, the end of input) records what it
//!   expected and what it found at its offset ([`Input::add_alt`]). A
//!   failure further into the input replaces the kept one, one at the same
//!   offset adds its expectations to it, one before it is dropped.
//! - **A refused value replaces everything.** A rule that read a token and
//!   then refused it (an identifier that is not the keyword asked for, a date
//!   that is no date) replaces the kept error with its own message, whatever
//!   was further (`Input::refuse`). An identifier reads one character past
//!   its end to see where it stops and refuses that character, so after any
//!   identifier the kept error is "expected identifier" at its end.
//! - **Emitted errors survive success.** A rule that parses but finds the
//!   result invalid (a FROM modifier given twice, a `*` used as a value)
//!   emits an error ([`Input::emit`]) and goes on; emitted errors are
//!   dropped again when the input is rewound past them, and the parse fails
//!   if any is left.

use std::fmt;

/// A byte range of the input, `start..end`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Span {
    pub(super) start: usize,
    pub(super) end: usize,
}

impl Span {
    const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }
}

/// One thing a failed rule expected to read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Pattern {
    /// This character.
    Char(char),
    /// An identifier character.
    Identifier,
    /// Any character, at the end of input.
    Any,
    /// Something other than what was found.
    SomethingElse,
    /// The end of the input.
    EndOfInput,
}

impl fmt::Display for Pattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Char(c) => write!(f, "'{c}'"),
            Self::Identifier => f.write_str("identifier"),
            Self::Any => f.write_str("any"),
            Self::SomethingElse => f.write_str("something else"),
            Self::EndOfInput => f.write_str("end of input"),
        }
    }
}

/// Why a parse failed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Reason {
    /// What was found (`None` at the end of input), and what was expected
    /// there instead, in the order the alternatives were tried.
    ExpectedFound {
        expected: Vec<Pattern>,
        found: Option<char>,
    },
    /// A rule's own message.
    Custom(String),
}

/// A syntax error: where, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct SyntaxError {
    pub(super) span: Span,
    pub(super) reason: Reason,
}

impl SyntaxError {
    pub(super) fn custom(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            reason: Reason::Custom(message.into()),
        }
    }

    /// The character found where something else was expected; `None` at the
    /// end of input and for a rule's own message.
    pub(super) const fn found(&self) -> Option<char> {
        match &self.reason {
            Reason::ExpectedFound { found, .. } => *found,
            Reason::Custom(_) => None,
        }
    }

    /// The rule's own message, if this is one.
    pub(super) fn custom_message(&self) -> Option<&str> {
        match &self.reason {
            Reason::Custom(message) => Some(message),
            Reason::ExpectedFound { .. } => None,
        }
    }
}

impl fmt::Display for SyntaxError {
    /// `found 'x' expected 'a', 'b', or 'c'`, or a rule's own message.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.reason {
            Reason::Custom(message) => f.write_str(message),
            Reason::ExpectedFound { expected, found } => {
                match found {
                    Some(c) => write!(f, "found '{c}'")?,
                    None => f.write_str("found end of input")?,
                }
                f.write_str(" expected ")?;
                match expected.as_slice() {
                    [] => f.write_str("something else"),
                    [only] => write!(f, "{only}"),
                    [init @ .., last] => {
                        for pattern in init {
                            write!(f, "{pattern}, ")?;
                        }
                        write!(f, "or {last}")
                    }
                }
            }
        }
    }
}

/// The kept error and the offset it was recorded at, which decides which of
/// two errors wins (the span can start elsewhere: see [`Input::not`]).
struct Alt {
    at: usize,
    error: SyntaxError,
}

/// A position to rewind to.
#[derive(Clone, Copy)]
pub(super) struct Checkpoint {
    pos: usize,
    emitted: usize,
}

/// What a rule returns: its value, or `Err(())` with the reason recorded in
/// the [`Input`].
pub(super) type PResult<T> = Result<T, ()>;

/// The input being parsed, the cursor, and the errors recorded so far.
pub(super) struct Input<'a> {
    pub(super) src: &'a str,
    /// The query as written, before `strip_comments` blanked its comments:
    /// the same length as [`Self::src`], every offset the same. What a
    /// target's header is cut from, comments inside it kept (see
    /// `Input::target_text`).
    pub(super) original: &'a str,
    pub(super) pos: usize,
    alt: Option<Alt>,
    emitted: Vec<SyntaxError>,
    /// How many recursive rules (`expr`, `select`) are open.
    pub(super) depth: usize,
    /// Where the recursion first passed its limit, if it did (see
    /// `grammar::MAX_RECURSION`). Once set, every rule fails.
    pub(super) too_deep: Option<usize>,
}

impl<'a> Input<'a> {
    pub(super) const fn new(src: &'a str) -> Self {
        Self::with_original(src, src)
    }

    /// Input reading `src`, the comment-blanked `original` (see
    /// [`Self::original`]).
    pub(super) const fn with_original(src: &'a str, original: &'a str) -> Self {
        Self {
            src,
            original,
            pos: 0,
            alt: None,
            emitted: Vec::new(),
            depth: 0,
            too_deep: None,
        }
    }

    /// The errors of a finished parse: those emitted, then, if it failed,
    /// the one kept from the failure.
    pub(super) fn into_errors(mut self, failed: bool) -> Vec<SyntaxError> {
        if failed {
            let at = self.pos;
            let kept = self.alt.take().map_or_else(
                || SyntaxError {
                    span: Span::new(at, at),
                    reason: Reason::ExpectedFound {
                        expected: Vec::new(),
                        found: None,
                    },
                },
                |alt| alt.error,
            );
            self.emitted.push(kept);
        }
        self.emitted
    }

    pub(super) fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    pub(super) fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn next(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        Some(c)
    }

    pub(super) const fn save(&self) -> Checkpoint {
        Checkpoint {
            pos: self.pos,
            emitted: self.emitted.len(),
        }
    }

    /// Go back to `checkpoint`, dropping the errors emitted since.
    pub(super) fn rewind(&mut self, checkpoint: Checkpoint) {
        self.pos = checkpoint.pos;
        self.emitted.truncate(checkpoint.emitted);
    }

    /// Record that `expected` was expected at `at`, where `found` was.
    fn add_alt(&mut self, at: usize, expected: &[Pattern], found: Option<char>, span: Span) {
        match &mut self.alt {
            Some(alt) if alt.at > at => {}
            Some(alt) if alt.at == at => {
                if let Reason::ExpectedFound {
                    expected: kept,
                    found: kept_found,
                } = &mut alt.error.reason
                {
                    for pattern in expected {
                        if !kept.contains(pattern) {
                            kept.push(*pattern);
                        }
                    }
                    if kept_found.is_none() {
                        *kept_found = found;
                    }
                }
            }
            _ => {
                self.alt = Some(Alt {
                    at,
                    error: SyntaxError {
                        span,
                        reason: Reason::ExpectedFound {
                            expected: expected.to_vec(),
                            found,
                        },
                    },
                });
            }
        }
    }

    /// Record `error` at `at`: it replaces a kept error before `at`, and at
    /// `at` a rule's own message replaces expectations (keeping the kept
    /// span) but not another message.
    fn add_alt_error(&mut self, at: usize, error: SyntaxError) {
        match &mut self.alt {
            Some(alt) if alt.at > at => {}
            Some(alt) if alt.at == at => {
                if matches!(alt.error.reason, Reason::ExpectedFound { .. })
                    && matches!(error.reason, Reason::Custom(_))
                {
                    alt.error.reason = error.reason;
                }
                // Two expectation lists never meet here: every caller
                // records a rule's own message.
            }
            _ => self.alt = Some(Alt { at, error }),
        }
    }

    /// A rule read `start..self.pos` and refuses it: its error replaces
    /// whatever was kept, further or not.
    pub(super) fn refuse(&mut self, start: usize, message: impl Into<String>) {
        self.alt = Some(Alt {
            at: start,
            error: SyntaxError::custom(Span::new(start, self.pos), message),
        });
    }

    /// Fail with `message` at the cursor, as a check that reads nothing does.
    pub(super) fn fail_here(&mut self, message: impl Into<String>) {
        let at = self.pos;
        self.add_alt_error(at, SyntaxError::custom(Span::new(at, at), message));
    }

    /// Keep `message` about `start..end` as an error of a parse that goes on.
    pub(super) fn emit(&mut self, start: usize, end: usize, message: impl Into<String>) {
        self.emitted
            .push(SyntaxError::custom(Span::new(start, end), message));
    }

    /// Read `c`.
    pub(super) fn char(&mut self, c: char) -> PResult<()> {
        let before = self.pos;
        match self.next() {
            Some(found) if found == c => Ok(()),
            found => {
                let span = Span::new(before, self.pos);
                self.pos = before;
                self.add_alt(before, &[Pattern::Char(c)], found, span);
                Err(())
            }
        }
    }

    /// Read `s`, one character at a time: a mismatch is reported at the
    /// character that differs.
    pub(super) fn literal(&mut self, s: &str) -> PResult<()> {
        s.chars().try_for_each(|c| self.char(c))
    }

    /// Read one character of `set` (all of ASCII), returning it.
    pub(super) fn one_of(&mut self, set: &[Pattern]) -> PResult<char> {
        let before = self.pos;
        match self.next() {
            Some(c) if set.contains(&Pattern::Char(c)) => Ok(c),
            found => {
                let span = Span::new(before, self.pos);
                self.pos = before;
                self.add_alt(before, set, found, span);
                Err(())
            }
        }
    }

    /// Read one character that is not `c`.
    pub(super) fn none_of(&mut self, c: char) -> PResult<char> {
        let before = self.pos;
        match self.next() {
            Some(found) if found != c => Ok(found),
            found => {
                let span = Span::new(before, self.pos);
                self.pos = before;
                self.add_alt(before, &[Pattern::SomethingElse], found, span);
                Err(())
            }
        }
    }

    /// Read any one character.
    pub(super) fn any(&mut self) -> PResult<char> {
        let before = self.pos;
        self.next().ok_or_else(|| {
            self.add_alt(before, &[Pattern::Any], None, Span::new(before, before));
        })
    }

    /// Read any one character, which `accept` must take. One it refuses is
    /// recorded after it, as something else expected.
    pub(super) fn any_such(&mut self, accept: impl Fn(char) -> bool) -> PResult<char> {
        let before = self.pos;
        let c = self.any()?;
        if accept(c) {
            Ok(c)
        } else {
            let at = self.pos;
            self.add_alt(at, &[Pattern::SomethingElse], None, Span::new(before, at));
            Err(())
        }
    }

    /// Succeed only at the end of the input.
    pub(super) fn end(&mut self) -> PResult<()> {
        let before = self.pos;
        match self.next() {
            None => Ok(()),
            Some(c) => {
                let span = Span::new(before, self.pos);
                self.pos = before;
                self.add_alt(before, &[Pattern::EndOfInput], Some(c), span);
                Err(())
            }
        }
    }

    /// Read an identifier: a Unicode identifier start (or `_`), then any
    /// identifier characters (Unicode Standard Annex #31). Returns it as
    /// written.
    pub(super) fn ident(&mut self) -> PResult<&'a str> {
        let start = self.pos;
        let first = self.any()?;
        if !(first == '_' || unicode_ident::is_xid_start(first)) {
            self.refuse_char(start, first);
            return Err(());
        }
        loop {
            let before = self.pos;
            match self.next() {
                None => {
                    self.add_alt(before, &[Pattern::Any], None, Span::new(before, before));
                    break;
                }
                Some(c) if unicode_ident::is_xid_continue(c) => {}
                Some(c) => {
                    self.refuse_char(before, c);
                    self.pos = before;
                    break;
                }
            }
        }
        Ok(&self.src[start..self.pos])
    }

    /// `c`, read at `at`, is no identifier character: this replaces whatever
    /// was kept (see the module docs).
    fn refuse_char(&mut self, at: usize, c: char) {
        self.alt = Some(Alt {
            at,
            error: SyntaxError {
                span: Span::new(at, at + c.len_utf8()),
                reason: Reason::ExpectedFound {
                    expected: vec![Pattern::Identifier],
                    found: Some(c),
                },
            },
        });
    }

    /// Succeed, reading nothing, if `rule` does not match here; fail if it
    /// does. Whatever `rule` records is forgotten. A match is recorded as
    /// something else expected, found at the character after the cursor.
    pub(super) fn not<T>(&mut self, rule: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<()> {
        let checkpoint = self.save();
        let kept = self.alt.take();
        let matched = rule(self).is_ok();
        let span = Span::new(checkpoint.pos, self.pos);
        self.rewind(checkpoint);
        self.alt = kept;
        if matched {
            let found = self.next();
            let at = self.pos;
            self.add_alt(at, &[Pattern::SomethingElse], found, span);
            Err(())
        } else {
            Ok(())
        }
    }

    /// Run `rule` and, if it matches, rewind past what it read (a lookahead).
    pub(super) fn lookahead<T>(
        &mut self,
        rule: impl FnOnce(&mut Self) -> PResult<T>,
    ) -> PResult<T> {
        let checkpoint = self.save();
        let out = rule(self)?;
        self.rewind(checkpoint);
        Ok(out)
    }

    /// Run `rule`, rewinding to where it started if it fails.
    pub(super) fn opt<T>(&mut self, rule: impl FnOnce(&mut Self) -> PResult<T>) -> Option<T> {
        let checkpoint = self.save();
        if let Ok(out) = rule(self) {
            Some(out)
        } else {
            self.rewind(checkpoint);
            None
        }
    }

    /// Whitespace (space, tab, CR, LF), none or more.
    pub(super) fn ws(&mut self) {
        while self.one_of(WHITESPACE).is_ok() {}
    }

    /// Whitespace, at least one character.
    pub(super) fn ws1(&mut self) -> PResult<()> {
        self.one_of(WHITESPACE)?;
        self.ws();
        Ok(())
    }

    /// One or more ASCII digits.
    pub(super) fn digits(&mut self) -> PResult<&'a str> {
        let start = self.pos;
        self.one_of(DIGITS)?;
        while self.one_of(DIGITS).is_ok() {}
        Ok(&self.src[start..self.pos])
    }

    /// Exactly `n` ASCII digits, whatever follows them.
    pub(super) fn digits_n(&mut self, n: usize) -> PResult<&'a str> {
        let start = self.pos;
        for _ in 0..n {
            self.one_of(DIGITS)?;
        }
        Ok(&self.src[start..self.pos])
    }
}

/// Whether [`Input::ws`] reads `c`: one of [`WHITESPACE`].
pub(super) const fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// What [`Input::ws`] reads. [`is_ws`] says the same of a `char`.
const WHITESPACE: &[Pattern] = &[
    Pattern::Char(' '),
    Pattern::Char('\t'),
    Pattern::Char('\r'),
    Pattern::Char('\n'),
];

/// What [`Input::digits`] reads.
const DIGITS: &[Pattern] = &[
    Pattern::Char('0'),
    Pattern::Char('1'),
    Pattern::Char('2'),
    Pattern::Char('3'),
    Pattern::Char('4'),
    Pattern::Char('5'),
    Pattern::Char('6'),
    Pattern::Char('7'),
    Pattern::Char('8'),
    Pattern::Char('9'),
];

/// A set of characters for [`Input::one_of`].
pub(super) const fn chars<const N: usize>(set: [char; N]) -> [Pattern; N] {
    let mut out = [Pattern::SomethingElse; N];
    let mut i = 0;
    while i < N {
        out[i] = Pattern::Char(set[i]);
        i += 1;
    }
    out
}
