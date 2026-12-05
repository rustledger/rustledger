//! Reference-oracle error reconciliation, independent of the input format.
//!
//! The pattern is "reference oracle -> reconciler -> deviation overlays":
//!
//! * A [`ReferenceOracle`] says, for a source text, which syntax errors the
//!   reference implementation of the format reports ([`Slot`]s: where, on
//!   which line, of which kind, with what was expected), which bytes its
//!   parser consumed while recovering from an error, and which statements it
//!   built or dropped ([`Reference`]).
//! * [`reconcile`] makes rledger's own diagnostics agree with the reference,
//!   line by line: on a line with reference slots, rledger's syntax
//!   diagnostics are assigned to the slots (kept for their better messages),
//!   a missing one is synthesized, and an extra one dropped; on a line the
//!   reference's recovery swallowed, rledger's syntax diagnostics are dropped;
//!   anywhere else they stand.
//! * [`DeviationOverlay`]s record where rledger deliberately parts from the
//!   reference. Each is named, cites its section of
//!   `docs/reference/compatibility.md`, and acts through three hooks: a
//!   rewrite of the input or the reference's tokens before it parses, a
//!   transform of the reference's errors, and a claim on rledger errors (or
//!   whole lines) that are rledger's own and stand whatever the reference
//!   says.
//!
//! Nothing here knows a format. A format frontend supplies the oracle, its
//! token type and its overlays, and classifies rledger's diagnostics
//! ([`ErrorClass`]); the beancount frontend lives in [`beancount`].

pub mod beancount;

use std::cell::Cell;
use std::ops::Range;

use crate::ParseError;

thread_local! {
    /// How deep in nested parses this thread is (the reconciler parses the
    /// entries beancount's recovery rebuilds again, on their own).
    static DEPTH: Cell<u32> = const { Cell::new(0) };
    /// Whether [`without_reconciliation`] is running on this thread.
    static OFF: Cell<bool> = const { Cell::new(false) };
}

/// Whether parses on this thread reconcile their errors with the reference
/// oracle: always, except inside [`without_reconciliation`]. There is no
/// other switch: the reconciliation is part of what a parse reports.
pub fn enabled() -> bool {
    !OFF.with(Cell::get)
}

/// Runs `f` with the reconciliation off for parses on this thread, for the
/// drift tooling, which asks what rledger's own passes report before the
/// reconciler holds them to the reference (`gate_skips_grammar`).
pub fn without_reconciliation<T>(f: impl FnOnce() -> T) -> T {
    /// Restores the previous state, even if `f` panics.
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            OFF.with(|o| o.set(self.0));
        }
    }
    let _restore = Restore(OFF.with(|o| o.replace(true)));
    f()
}

/// Marks one parse in progress on this thread, for its lifetime.
pub struct NestingGuard {
    outermost: bool,
}

impl NestingGuard {
    pub fn enter() -> Self {
        let depth = DEPTH.with(|d| {
            let n = d.get() + 1;
            d.set(n);
            n
        });
        Self {
            outermost: depth == 1,
        }
    }

    /// Whether no other parse encloses this one.
    pub const fn is_outermost(&self) -> bool {
        self.outermost
    }
}

impl Drop for NestingGuard {
    fn drop(&mut self) {
        DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

/// What kind of error a reference slot is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlotKind {
    /// The reference's lexer rejected the text (an invalid token).
    Lexical,
    /// The reference's grammar rejected the token at the slot.
    Syntax,
    /// The reference's parser gave up (for example, its stack overflowed).
    Fatal,
    /// The reference's grammar built the statement and a check it makes
    /// right after rejected it (a pop of something never pushed).
    Semantic,
    /// No error of the reference's: a place an overlay keeps for one of
    /// rledger's own diagnostics on the slot's token, where the reference
    /// reports nothing (a documented difference). The tightest diagnostic on
    /// the token fills it, and its line keeps no other syntax diagnostic; where
    /// rledger reports nothing there, nothing is synthesized.
    StandIn,
}

/// One error the reference reports.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Slot {
    /// The offending token, as byte offsets in the source rledger parsed.
    pub span: Range<usize>,
    /// The 1-based line rledger reports the error on (after overlays: the
    /// reference's own line may differ, which an overlay records).
    pub line: u32,
    pub kind: SlotKind,
    /// A message for a diagnostic synthesized at this slot, in rledger's
    /// wording.
    pub message: String,
}

/// One statement of the reference's reduction trace.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Statement {
    /// Byte offsets in the source rledger parsed.
    pub start: usize,
    pub end: usize,
    /// Built by the reference, or dropped by its error recovery.
    pub built: bool,
}

/// What the reference says about one source text.
#[derive(Clone, Default, Debug)]
pub struct Reference {
    /// In source order.
    pub slots: Vec<Slot>,
    /// Byte ranges the reference's parser consumed while recovering from an
    /// error, sorted and disjoint.
    pub recovery: Vec<Range<usize>>,
    /// The part of `recovery` the reference's parser discarded rather than
    /// read: a line holding only discarded tokens is one it swallowed whole,
    /// building nothing there and so checking nothing either. Sorted.
    pub discarded: Vec<Range<usize>>,
    /// Statements the reference's recovery started (in the middle of a line
    /// it was discarding, say) and then built: their lines carry the
    /// reference's verdict, as the recovered lines do. Sorted.
    pub rebuilt: Vec<Range<usize>>,
    /// The reduction trace: every dropped statement, and the built ones when
    /// the oracle was asked for them.
    pub statements: Vec<Statement>,
    /// The line index of the source these offsets are in, built on first use
    /// ([`Self::line_index`]) and shared by every overlay and the
    /// reconciler, which each built their own. Cleared when the offsets move
    /// to another frame ([`Self::shift`]).
    pub lines: std::cell::OnceCell<LineIndex>,
}

impl Reference {
    /// Whether the reference's parser gave up on the input: a [`SlotKind::Fatal`]
    /// slot (its stack ran out, #3188).
    pub fn exhausted(&self) -> bool {
        self.slots.iter().any(|s| s.kind == SlotKind::Fatal)
    }

    /// The [`LineIndex`] of `src`, the text this reference's offsets are in,
    /// built once and then shared.
    pub fn line_index(&self, src: &str) -> &LineIndex {
        let lines = self.lines.get_or_init(|| LineIndex::new(src));
        debug_assert_eq!(lines.len, src.len(), "a line index of another text");
        lines
    }

    /// The sorted lines (of `lines`' source) the reference's recovery
    /// consumed something on, or that a statement it rebuilt holds: where
    /// rledger's syntax diagnostics yield to the reference.
    pub fn quiet_lines(&self, lines: &LineIndex) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        for r in self.recovery.iter().chain(&self.rebuilt) {
            let first = lines.line_of(r.start);
            let last = lines.line_of(r.end.saturating_sub(1).max(r.start));
            for line in first..=last {
                if out.last() != Some(&line) {
                    out.push(line);
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// The sorted lines the reference's parser swallowed whole: it discarded
    /// tokens there and read none (`recovery` less `discarded` is what it
    /// read while recovering).
    pub fn swallowed_lines(&self, lines: &LineIndex) -> Vec<u32> {
        let lines_of = |ranges: &mut dyn Iterator<Item = Range<usize>>| {
            let mut out: Vec<u32> = Vec::new();
            for r in ranges {
                let last = lines.line_of(r.end.saturating_sub(1).max(r.start));
                out.extend(lines.line_of(r.start)..=last);
            }
            out.sort_unstable();
            out.dedup();
            out
        };
        let discarded = lines_of(&mut self.discarded.iter().cloned());
        // What it read while recovering: `recovery` minus `discarded`.
        let mut read: Vec<Range<usize>> = Vec::new();
        let mut d = self.discarded.iter().peekable();
        for r in &self.recovery {
            let mut at = r.start;
            while let Some(x) = d.peek() {
                if x.start >= r.end {
                    break;
                }
                if x.start > at {
                    read.push(at..x.start);
                }
                at = at.max(x.end);
                d.next();
            }
            if at < r.end {
                read.push(at..r.end);
            }
        }
        // A line end bison takes while recovering ends the line, but reads
        // nothing of it.
        let mut read = read.into_iter().filter_map(|r| {
            let start = if lines.is_newline(r.start) {
                r.start + 1
            } else {
                r.start
            };
            (start < r.end).then_some(start..r.end)
        });
        let read = lines_of(&mut read);
        discarded
            .into_iter()
            .filter(|l| read.binary_search(l).is_err())
            .collect()
    }

    /// Moves every offset `by` bytes later: from the frame of a text the
    /// reference read to that of a source it is a suffix of.
    pub fn shift(&mut self, by: usize) {
        if by > 0 {
            self.lines = std::cell::OnceCell::new();
        }
        let mv = |r: &mut Range<usize>| *r = r.start + by..r.end + by;
        for s in &mut self.slots {
            mv(&mut s.span);
        }
        self.recovery.iter_mut().for_each(mv);
        self.discarded.iter_mut().for_each(mv);
        self.rebuilt.iter_mut().for_each(mv);
        for s in &mut self.statements {
            s.start += by;
            s.end += by;
        }
    }
}

/// A source of reference errors for one input format.
pub trait ReferenceOracle {
    /// The reference's token, which overlays may rewrite before it parses.
    type Token;

    /// The reference's verdict on `src`, with `overlays` applied.
    fn reference(
        &self,
        src: &str,
        overlays: &[&dyn DeviationOverlay<Self::Token>],
        full_trace: bool,
    ) -> Reference;
}

/// A deliberate, documented difference between rledger and the reference.
///
/// Every hook defaults to "no change"; an overlay implements the ones its
/// difference needs.
pub trait DeviationOverlay<T> {
    /// A short, stable name.
    fn name(&self) -> &'static str;

    /// The `docs/reference/compatibility.md` section documenting the
    /// difference (its heading anchor).
    fn compatibility_section(&self) -> &'static str;

    /// Where in `src` the reference starts reading: rledger parses a source
    /// whose first `n` bytes the reference never sees. Offsets stay those of
    /// `src`.
    fn input_start(&self, _src: &str) -> usize {
        0
    }

    /// Whether [`rewrite_token`](Self::rewrite_token) is implemented: the
    /// reference skips the per-token call for overlays that do not.
    fn rewrites_tokens(&self) -> bool {
        false
    }

    /// Rewrites one reference token before the reference parses it; `false`
    /// drops it.
    fn rewrite_token(&self, _src: &str, _token: &mut T) -> bool {
        true
    }

    /// Whether this overlay wants [`observe_token`](Self::observe_token)
    /// called on the reference's tokens over `src` (the text the reference
    /// reads). Asked once, before the reference lexes, so an overlay that
    /// needs the token stream reads the reference's own instead of lexing
    /// `src` a second time.
    fn observes_tokens(&self, _src: &str) -> bool {
        false
    }

    /// Sees each token the reference's lexer yields over `src`, in order and
    /// before any [`rewrite_token`](Self::rewrite_token), the ones after
    /// where its parser stopped included: the whole stream a fresh lexer
    /// over `src` yields. Called only if
    /// [`observes_tokens`](Self::observes_tokens) said so, and before
    /// [`transform_reference`](Self::transform_reference).
    fn observe_token(&self, _src: &str, _token: &T) {}

    /// Transforms the reference's verdict. `src` is the text the reference
    /// read (from [`input_start`](Self::input_start) on), and the reference's
    /// offsets are in its frame.
    fn transform_reference(&self, _src: &str, _reference: &mut Reference) {}

    /// Marks rledger's diagnostics that are its own, deliberate errors: they
    /// stand beside the reference's, whatever it says about their line.
    fn claim_own_errors(
        &self,
        _src: &str,
        _errors: &[ParseError],
        _reference: &Reference,
        _own: &mut [bool],
    ) {
    }

    /// Lines (1-based) on which rledger's diagnostics stand as they are and
    /// the reference's slots are not applied.
    fn claim_own_lines(
        &self,
        _src: &str,
        _errors: &[ParseError],
        _reference: &Reference,
        _lines: &mut Vec<u32>,
    ) {
    }
}

/// How the reconciler treats one rledger diagnostic.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ErrorClass {
    /// A syntax diagnostic: the reference decides whether its line has one,
    /// and how many.
    Syntax,
    /// A diagnostic the reference's oracle does not model (a check made after
    /// parsing): it stands, but on a line the reference swallowed whole.
    Other,
    /// A diagnostic about the whole file (a push left open at its end): it
    /// stands wherever it is placed.
    FileLevel,
}

/// Line numbers of byte offsets in one source text.
#[derive(Clone, Debug)]
pub struct LineIndex {
    /// Offsets of every `\n`.
    newlines: Vec<usize>,
    /// The length of the text, to tell it from another one.
    len: usize,
}

impl LineIndex {
    pub fn new(src: &str) -> Self {
        Self {
            // Each `\n` found with the `memchr` crate's vectorized search.
            newlines: memchr::memchr_iter(b'\n', src.as_bytes()).collect(),
            len: src.len(),
        }
    }

    /// The first byte of 1-based `line`.
    pub fn line_start(&self, line: u32) -> usize {
        (line as usize)
            .checked_sub(2)
            .and_then(|i| self.newlines.get(i))
            .map_or(0, |&nl| nl + 1)
    }

    /// Whether byte `at` is a `\n`.
    pub fn is_newline(&self, at: usize) -> bool {
        self.newlines.binary_search(&at).is_ok()
    }

    /// The 1-based line holding byte `at` (a `\n` is on the line it ends).
    pub fn line_of(&self, at: usize) -> u32 {
        u32::try_from(self.newlines.partition_point(|&nl| nl < at) + 1).unwrap_or(u32::MAX)
    }
}

/// rledger diagnostics and lines that overlays claimed as rledger's own.
#[derive(Default, Debug)]
pub struct Claims {
    /// Parallel to the diagnostics: `true` for one that stands whatever the
    /// reference says.
    pub own: Vec<bool>,
    /// Sorted lines on which rledger's diagnostics stand as they are and no
    /// slot is applied.
    pub own_lines: Vec<u32>,
}

/// Makes rledger's `errors` (sorted by start, spans in the frame `lines`
/// indexes) agree with `reference`, line by line, as the module documentation
/// describes.
///
/// `classify` sorts rledger's diagnostics, `claims` holds what overlays
/// claimed, and `synthesize` builds the diagnostic for a slot no rledger
/// diagnostic covers. `one_statement(from, to)` says whether the text between
/// the two offsets can be one statement's: its line ends, if any, are inside
/// tokens (strings) the format lets run over them. `names(e, slot)` says
/// whether diagnostic `e` names `slot`'s token outright, so it is taken for
/// the slot before a tighter diagnostic on the token. The result is sorted by
/// start.
pub fn reconcile(
    lines: &LineIndex,
    errors: Vec<ParseError>,
    reference: &Reference,
    claims: &Claims,
    classify: impl Fn(&ParseError) -> ErrorClass,
    synthesize: impl Fn(&Slot) -> ParseError,
    one_statement: impl Fn(usize, usize) -> bool,
    names: impl Fn(&ParseError, &Slot) -> bool,
) -> Vec<ParseError> {
    let owned_line = |line: u32| claims.own_lines.binary_search(&line).is_ok();
    // A diagnostic made for a slot starts on the line the slot is reported
    // on: a token that runs over line ends (a string) is reported where it
    // ends, as rledger places its own errors there.
    let synthesize = |slot: &Slot| {
        let mut e = synthesize(slot);
        if lines.line_of(e.span.start()) < slot.line {
            let start = lines.line_start(slot.line).min(e.span.end());
            e.span = crate::Span::new(start, e.span.end());
        }
        e
    };
    let quiet_lines = reference.quiet_lines(lines);
    let swallowed_lines = reference.swallowed_lines(lines);
    let quiet = |line: u32| quiet_lines.binary_search(&line).is_ok();

    // Slots grouped by line (an overlay may have moved one out of order).
    let mut by_line: Vec<&Slot> = reference.slots.iter().collect();
    by_line.sort_by_key(|s| (s.line, s.span.start));
    let mut groups: Vec<(u32, Vec<&Slot>)> = Vec::new();
    for slot in by_line {
        match groups.last_mut() {
            Some((line, group)) if *line == slot.line => group.push(slot),
            _ => groups.push((slot.line, vec![slot])),
        }
    }
    let has_slots = |line: u32| groups.binary_search_by_key(&line, |(l, _)| *l).is_ok();
    // The slots in source order, for `relocate`.
    let mut in_order: Vec<&Slot> = reference.slots.iter().collect();
    in_order.sort_by_key(|s| s.span.start);
    // An error that starts on a line with no slot of its own and holds (or
    // ends right at) a slot the reference reports on a later line, within one statement
    // (`one_statement`), reports that slot: it moves to the line the
    // reference reports it on (#2994: bean-check puts `"a\nb"` at column 0 on
    // line 2, and the failure after it, `event "x\nb" x` or the end of
    // `option "a\nb"`, on line 2 too). Every surface maps a span's start to
    // its line, so the start moves there; the end, and the message, stay.
    let relocate = |e: &mut ParseError| {
        let line = lines.line_of(e.span.start());
        if in_order.is_empty() || has_slots(line) || owned_line(line) {
            return;
        }
        // The first slot at or after its start, on its span or right after
        // it (the end of the line it fails at, `option "a\nb"`).
        let k = in_order.partition_point(|s| s.span.start < e.span.start());
        let Some(slot) = in_order.get(k).filter(|s| s.span.start <= e.span.end()) else {
            return;
        };
        if slot.line <= line || !one_statement(e.span.start(), slot.span.start) {
            return;
        }
        let start = lines.line_start(slot.line);
        e.span = crate::Span::new(start, e.span.end().max(start));
    };

    // Each kept diagnostic with its place in `errors`, so the result keeps
    // rledger's order among diagnostics that start together; a synthesized
    // one comes after them.
    let mut out: Vec<(usize, ParseError)> = Vec::with_capacity(errors.len());
    // rledger's syntax diagnostics on lines with slots, to assign to them.
    let mut pending: Vec<(u32, usize, ParseError)> = Vec::new();
    // Lines with slots where a diagnostic stands anyway: each already
    // reports the line, so it takes the place of one slot no syntax
    // diagnostic covers. An overlay's claim (rledger's own error on that
    // line) is preferred to a syntax diagnostic elsewhere on the line; one
    // the oracle does not model is taken only after those.
    let mut own_on_slot_lines: Vec<(u32, usize, ParseError)> = Vec::new();
    let mut standing: Vec<u32> = Vec::new();
    for (i, mut e) in errors.into_iter().enumerate() {
        let class = classify(&e);
        // Only a syntax diagnostic reports a token; the others stand where
        // rledger put them.
        if class == ErrorClass::Syntax {
            relocate(&mut e);
        }
        let line = lines.line_of(e.span.start());
        if owned_line(line) || class == ErrorClass::FileLevel {
            out.push((i, e));
        } else if !has_slots(line) && swallowed_lines.binary_search(&line).is_ok() {
            // The reference read nothing here, so it checked nothing either.
        } else if claims.own.get(i).copied().unwrap_or(false) {
            if has_slots(line) {
                // Counted against the line's slots below, and dropped past
                // them.
                own_on_slot_lines.push((line, i, e));
            } else {
                out.push((i, e));
            }
        } else if class == ErrorClass::Other {
            if has_slots(line) {
                standing.push(line);
            }
            out.push((i, e));
        } else if has_slots(line) {
            pending.push((line, i, e));
        } else if !quiet(line) {
            // The reference reports nothing here and was not recovering:
            // rledger's own verdict on the line stands.
            out.push((i, e));
        }
    }
    pending.sort_by_key(|(line, i, e)| (*line, e.span.start(), *i));
    standing.sort_unstable();
    own_on_slot_lines.sort_by_key(|(line, i, e)| (*line, e.span.start(), *i));
    let own_standing: Vec<u32> = own_on_slot_lines.iter().map(|(l, _, _)| *l).collect();
    let mut own_errors = own_on_slot_lines.into_iter().peekable();
    let count_on =
        |v: &[u32], line: u32| v.partition_point(|&l| l <= line) - v.partition_point(|&l| l < line);

    // Each line's slots take its diagnostics (see the budget below); a syntax
    // diagnostic left over is dropped. Slots and diagnostics are both in
    // source order, so one merge pass pairs them.
    let mut pending = pending.into_iter().peekable();
    for (line, slots) in &groups {
        let mut candidates: Vec<Option<(usize, ParseError)>> = Vec::new();
        while let Some((_, i, e)) = pending.next_if(|(l, _, _)| l == line) {
            candidates.push(Some((i, e)));
        }
        if owned_line(*line) {
            continue;
        }
        // A semantic slot is a check the reference makes of a statement it
        // built, which rledger makes too, after its grammar: the
        // diagnostics that stand on the line (`ErrorClass::Other`) report
        // it, so it takes neither one of rledger's own errors nor a syntax
        // diagnostic (a pop of a tag never pushed, on a line with an error of
        // rledger's own: the pop's error stands for beancount's, not both).
        let mut stand_ins = count_on(&standing, *line);
        let mut covered = stand_ins.min(
            slots
                .iter()
                .filter(|s| s.kind == SlotKind::Semantic)
                .count(),
        );
        stand_ins -= covered;
        let slots: Vec<&Slot> = slots
            .iter()
            .copied()
            .filter(|s| {
                let skip = covered > 0 && s.kind == SlotKind::Semantic;
                covered -= usize::from(skip);
                !skip
            })
            .collect();
        // rledger's own errors on the line, up to its slots.
        let own_stand_ins = count_on(&own_standing, *line).min(slots.len());
        let mut kept = 0;
        while let Some((_, i, e)) = own_errors.next_if(|(l, _, _)| l == line) {
            if kept < own_stand_ins {
                out.push((i, e));
                kept += 1;
            }
        }
        let mut taken: Vec<Option<(usize, ParseError)>> = Vec::with_capacity(slots.len());
        let mut j = 0;
        for slot in &slots {
            // Diagnostics wholly before this slot cannot overlap a later one.
            while candidates.get(j).is_some_and(|c| {
                c.as_ref()
                    .is_some_and(|(_, e)| ends_before(e.span, &slot.span))
            }) {
                j += 1;
            }
            // Of the diagnostics on the slot's token, one that `names` it
            // first, then the tightest (an invalid date over a whole-amount
            // "trailing tokens").
            // A few at most overlap one token; the window is capped so a
            // pathological line stays linear.
            let best = candidates
                .iter()
                .enumerate()
                .skip(j)
                .take(8)
                .take_while(|(_, c)| {
                    c.as_ref().is_none_or(|(_, e)| {
                        e.span.start() < slot.span.end.max(slot.span.start + 1)
                    })
                })
                .filter_map(|(k, c)| {
                    c.as_ref()
                        .filter(|(_, e)| overlaps(e.span, &slot.span))
                        .map(|(_, e)| (!names(e, slot), e.span.end() - e.span.start(), k))
                })
                .min()
                .map(|(_, _, k)| k);
            let hit = best
                .and_then(|k| candidates.get_mut(k))
                .and_then(Option::take);
            if best == Some(j) {
                j += 1;
            }
            taken.push(hit);
        }
        // The line's errors number its slots. rledger's own errors there come
        // first (each is rledger's error in place of one of beancount's, a
        // stray `\r` it reads as an invalid token, say); then the
        // diagnostics on the slots' own tokens, in order; then the line's
        // other syntax diagnostics, the ones the oracle does not model, and
        // a synthesized one, for each slot still empty.
        let mut budget = slots.len().saturating_sub(own_stand_ins);
        let mut filled = vec![false; slots.len()];
        for (k, hit) in taken.iter_mut().enumerate() {
            if budget == 0 {
                break;
            }
            if let Some(h) = hit.take() {
                out.push(h);
                filled[k] = true;
                budget -= 1;
            }
        }
        let mut rest = candidates.into_iter().flatten();
        for (k, slot) in slots.iter().enumerate() {
            if budget == 0 {
                break;
            }
            if filled[k] {
                continue;
            }
            if slot.kind == SlotKind::StandIn {
                // Only a diagnostic on its own token stands in.
                budget -= 1;
                continue;
            }
            if let Some(h) = rest.next() {
                out.push(h);
            } else if stand_ins > 0 {
                stand_ins -= 1;
            } else {
                out.push((usize::MAX, synthesize(slot)));
            }
            budget -= 1;
        }
    }
    out.sort_by_key(|(i, e)| (e.span.start(), *i));
    out.into_iter().map(|(_, e)| e).collect()
}

/// Whether a diagnostic ends before a slot's token starts (and so overlaps
/// no later slot either).
fn ends_before(span: crate::Span, slot: &Range<usize>) -> bool {
    span.end().max(span.start() + 1) <= slot.start
}

/// Whether a diagnostic's span and a slot's token overlap (an empty range
/// counts as its one position).
fn overlaps(span: crate::Span, slot: &Range<usize>) -> bool {
    span.start() < slot.end.max(slot.start + 1) && slot.start < span.end().max(span.start() + 1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ParseErrorKind, Span};

    fn err(start: usize, end: usize, msg: &str) -> ParseError {
        ParseError::new(
            ParseErrorKind::SyntaxError(msg.to_string()),
            Span::new(start, end),
        )
    }

    fn slot(span: Range<usize>, line: u32) -> Slot {
        Slot {
            span,
            line,
            kind: SlotKind::Syntax,
            message: "synth".to_string(),
        }
    }

    fn run(src: &str, errors: Vec<ParseError>, reference: &Reference) -> Vec<String> {
        let lines = LineIndex::new(src);
        reconcile(
            &lines,
            errors,
            reference,
            &Claims::default(),
            |e| match &e.kind {
                ParseErrorKind::SyntaxError(_) => ErrorClass::Syntax,
                _ => ErrorClass::Other,
            },
            |s| err(s.span.start, s.span.end, &s.message),
            |_, _| false,
            |_, _| false,
        )
        .into_iter()
        .map(|e| format!("{}:{}", lines.line_of(e.span.start()), e.message()))
        .collect()
    }

    #[test]
    fn test_reconcile_assigns_synthesizes_and_drops() {
        let src = "aaa bbb\nccc\nddd\neee\n";
        let reference = Reference {
            // Line 1 has two slots, line 3 one, line 2 was swallowed.
            slots: vec![slot(0..3, 1), slot(4..7, 1), slot(12..15, 3)],
            recovery: std::iter::once(8..11).collect(),
            discarded: std::iter::once(8..11).collect(),
            rebuilt: Vec::new(),
            statements: vec![],
            lines: std::cell::OnceCell::new(),
        };
        let errors = vec![
            err(4, 7, "mine"),     // line 1, keeps the second slot
            err(8, 11, "quiet"),   // line 2, swallowed by recovery
            err(12, 13, "one"),    // line 3, keeps the slot
            err(13, 14, "extra"),  // line 3, beyond the slot count
            err(16, 19, "stands"), // line 4, the reference says nothing
        ];
        assert_eq!(
            run(src, errors, &reference),
            [
                "1:parse error: synth",
                "1:parse error: mine",
                "3:parse error: one",
                "4:parse error: stands"
            ]
        );
    }

    #[test]
    fn test_reconcile_stand_in_is_never_synthesized() {
        let src = "aa bb\ncc\n";
        let stand_in = |span: Range<usize>, line| Slot {
            kind: SlotKind::StandIn,
            ..slot(span, line)
        };
        // Nothing on its token: nothing stands, and none is made.
        let reference = Reference {
            slots: vec![stand_in(0..2, 1)],
            ..Reference::default()
        };
        assert_eq!(
            run(src, vec![err(3, 5, "other")], &reference),
            [] as [String; 0]
        );
        // The diagnostic on its token stands, the line's others go.
        assert_eq!(
            run(
                src,
                vec![err(0, 2, "bom"), err(0, 5, "wide"), err(3, 5, "other")],
                &reference
            ),
            ["1:parse error: bom"]
        );
    }

    #[test]
    fn test_reconcile_moves_an_error_to_its_slots_later_line() {
        let src = "aa \"b\nc\" d\nee\n";
        let reference = Reference {
            slots: vec![slot(10..11, 2)],
            ..Reference::default()
        };
        let run_with = |one_statement: bool| {
            let lines = LineIndex::new(src);
            reconcile(
                &lines,
                vec![err(0, 11, "at d")],
                &reference,
                &Claims::default(),
                |_| ErrorClass::Syntax,
                |s| err(s.span.start, s.span.end, &s.message),
                |_, _| one_statement,
                |_, _| false,
            )
            .into_iter()
            .map(|e| (lines.line_of(e.span.start()), e.span.end(), e.message()))
            .collect::<Vec<_>>()
        };
        // Within one statement it moves, keeping its end and message.
        assert_eq!(run_with(true), [(2, 11, "parse error: at d".to_string())]);
        // Otherwise it stands where it is, and the slot gets its own.
        assert_eq!(
            run_with(false),
            [
                (1, 11, "parse error: at d".to_string()),
                (2, 11, "parse error: synth".to_string())
            ]
        );
    }

    #[test]
    fn test_reconcile_other_errors_stand() {
        let src = "x\n";
        let reference = Reference {
            slots: vec![],
            recovery: std::iter::once(0..1).collect(),
            discarded: Vec::new(),
            rebuilt: Vec::new(),
            statements: vec![],
            lines: std::cell::OnceCell::new(),
        };
        let errors = vec![ParseError::new(
            ParseErrorKind::InvalidPoptag("t".to_string()),
            Span::new(0, 1),
        )];
        assert_eq!(run(src, errors, &reference).len(), 1);
    }

    #[test]
    fn test_line_index_lines_and_ranges() {
        let src = "ab\ncd\n";
        let lines = LineIndex::new(src);
        assert_eq!(lines.line_of(0), 1);
        assert_eq!(lines.line_of(2), 1);
        assert_eq!(lines.line_of(3), 2);
        assert_eq!(lines.line_of(6), 3);
    }
}
