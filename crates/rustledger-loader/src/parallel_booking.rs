//! The booking pass on several threads: the pre-booking of each transaction
//! that reads no running balance (its tolerances and its interpolation;
//! [`rustledger_booking::PreBooker`]) runs on the rayon pool, a chunk of the
//! stream ahead of the engine, while the engine books the chunk before it on
//! one thread, in booking order. Same result as the sequential pass: every
//! transaction is booked by the same code, in the same order, and the
//! pre-booking it is handed is what the sequential pass computes first.
//!
//! What stays in order, on one thread, and why: everything that reads or
//! writes the running balances. That is resolving a currency-less units
//! number or cost spec (it reads the accounts' balances), matching a
//! reduction's lots and interpolating against the costs it matched, and
//! `apply`. A failure, and the error it reports, comes out of that
//! sequential step at the transaction's turn, so errors keep their order.
//!
//! `apply` is not split across accounts. A transaction is applied whole or
//! not at all (a failing posting rolls back every posting of it, on every
//! account), and whether it fails can depend on any of its accounts, so an
//! account's next transaction cannot be applied before every other account
//! of this one has been; and booking a cost-bearing transaction reads the
//! balances of several accounts (a `{}` currency, a reduction's lots), which
//! must be the ones every earlier transaction left.
//!
//! Also used for `finalize`'s price normalization, which is per transaction.

use rayon::prelude::*;
use rustledger_booking::{PreBooked, PreBooker};
use rustledger_core::Directive;
use rustledger_parser::Spanned;

/// The most threads the booking pass runs on at once, by default: the one
/// booking, and three pre-booking ahead of it.
///
/// Its own cap rather than the parse's ([`rustledger_parser::PARALLEL_PARSE_THREADS`],
/// also 4): the two passes never overlap and scale differently (past about
/// three pre-booking threads the booking thread is the bound, and further
/// threads only add CPU), so each has its own setting,
/// `RLEDGER_BOOKING_THREADS=N` here (1 for the sequential pass).
pub const PARALLEL_BOOKING_THREADS: usize = 4;

/// Directives per chunk: what the pre-booking threads run ahead by. Large
/// enough that handing a chunk over costs nothing next to booking it, small
/// enough that the pre-booked chunks in flight stay a few megabytes.
const CHUNK: usize = 4096;

/// Fewer directives than this are booked on one thread: the pool's start-up
/// and the hand-overs cost more than a few chunks gain.
///
/// Swept with the parse's region size (ADR-0011, "Region size and the size
/// floor"), forcing the pipeline on at every size, chunks of 512 to 4,096
/// directives on 2 and 4 threads (`rledger check --no-cache`, 16-core
/// machine, medians): from 1,000 to 20,000 transactions of the hledger,
/// simple and metadata shapes (2,000 to 42,000 directives) the wall time is
/// the sequential pass's within the noise (hledger 10,000: 29.4 ms
/// sequential, 28.0 to 30.0 ms pipelined), for 5% to 16% more CPU time; at
/// 100,000 hledger transactions it is 11% to 14% lower (271.8 ms sequential,
/// 233.8 to 241.9 ms on 4 threads). The booking loop, not the pre-booking,
/// bounds a short stream, so a lower threshold buys no wall time and the
/// threshold and [`CHUNK`] stay where #3194 set them.
const MIN_DIRECTIVES: usize = 4 * CHUNK;

/// How many threads to book `len` directives on: 1 (sequential) for a short
/// stream, on wasm, or under `RLEDGER_BOOKING_THREADS=1`.
pub fn threads_for(len: usize) -> usize {
    if cfg!(target_family = "wasm") || len < MIN_DIRECTIVES {
        return 1;
    }
    // Decided before asking the pool its size, which starts the pool: a
    // short stream never does.
    let cap = configured_threads();
    if cap < 2 {
        return 1;
    }
    cap.min(rayon::current_num_threads())
}

/// The cap: [`PARALLEL_BOOKING_THREADS`], or `RLEDGER_BOOKING_THREADS`, and 1
/// when the process switched the parallel booking off
/// (`rustledger_core::fast_paths::FastPath::ParallelBooking`, which
/// `RLEDGER_BOOKING_THREADS=1` and `RLEDGER_FAST_PATHS=0` both do). Read
/// once per process.
pub fn configured_threads() -> usize {
    static THREADS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    crate::fast_paths::ensure_installed();
    if !rustledger_core::fast_paths::on(rustledger_core::fast_paths::FastPath::ParallelBooking) {
        return 1;
    }
    *THREADS.get_or_init(|| threads_from(std::env::var("RLEDGER_BOOKING_THREADS").ok().as_deref()))
}

/// [`configured_threads`] from the variable's value.
fn threads_from(value: Option<&str>) -> usize {
    value
        .and_then(|v| v.trim().parse::<usize>().ok())
        .map_or(PARALLEL_BOOKING_THREADS, |n| n.max(1))
}

/// Book `directives`, already in booking order, on `threads` threads (at
/// least 2): `book_one(index, directive, pre)` for each one in order, on
/// the calling thread, with `pre` its pre-booking (`None` for a directive
/// that is not a transaction), which `threads - 1` pool threads compute a
/// chunk ahead.
pub fn book_pipelined<F>(
    directives: &mut [Spanned<Directive>],
    pre_booker: &PreBooker,
    threads: usize,
    book_one: F,
) where
    F: FnMut(usize, &mut Spanned<Directive>, Option<PreBooked>),
{
    book_pipelined_with(directives, pre_booker, threads, CHUNK, book_one);
}

/// [`book_pipelined`] with `chunk` directives per chunk.
fn book_pipelined_with<F>(
    directives: &mut [Spanned<Directive>],
    pre_booker: &PreBooker,
    threads: usize,
    chunk: usize,
    mut book_one: F,
) where
    F: FnMut(usize, &mut Spanned<Directive>, Option<PreBooked>),
{
    let workers = threads.saturating_sub(1).max(1);
    // Into `out`, reusing its buffer: two buffers alternate for the whole
    // pass rather than one being allocated, faulted in and freed per chunk.
    let pre_book = |chunk: &mut [Spanned<Directive>], out: &mut Vec<Option<PreBooked>>| {
        let piece = chunk.len().div_ceil(workers).max(1);
        chunk
            .par_iter_mut()
            // At most `workers` pieces, so the pass stays within its cap.
            .with_min_len(piece)
            .map(|spanned| match &mut spanned.value {
                Directive::Transaction(txn) => Some(pre_booker.pre_book(txn)),
                _ => None,
            })
            .collect_into_vec(out);
    };
    let mut chunks = directives.chunks_mut(chunk.max(1));
    let Some(mut current) = chunks.next() else {
        return;
    };
    let mut base = 0;
    let (mut pre, mut ahead_pre) = (Vec::new(), Vec::new());
    pre_book(current, &mut pre);
    loop {
        let mut next = chunks.next();
        // The booking stays on this thread, chunk after chunk, and only the
        // pre-booking goes to the pool. Under `rayon::join` the booking ran
        // on whichever pool thread took it, so it changed threads (and with
        // them allocator heaps and warm caches) every chunk, which cost a
        // ledger of lots more than the pipeline saved it.
        rayon::in_place_scope(|scope| {
            if let Some(next) = next.as_deref_mut() {
                let (pre_book, out) = (&pre_book, &mut ahead_pre);
                scope.spawn(move |_| pre_book(next, out));
            }
            // `drain`, not `into_iter`: the buffer goes back for the next chunk.
            #[allow(clippy::iter_with_drain)]
            for (k, (spanned, pre)) in current.iter_mut().zip(pre.drain(..)).enumerate() {
                book_one(base + k, spanned, pre);
            }
        });
        let Some(next) = next else {
            break;
        };
        base += current.len();
        current = next;
        std::mem::swap(&mut pre, &mut ahead_pre);
    }
}

/// [`rustledger_booking::normalize_prices`] on every transaction of
/// `directives`, on up to `threads` threads.
pub fn normalize_prices(directives: &mut [Spanned<Directive>], threads: usize) {
    let normalize = |spanned: &mut Spanned<Directive>| {
        if let Directive::Transaction(txn) = &mut spanned.value {
            rustledger_booking::normalize_prices(txn);
        }
    };
    if threads < 2 {
        directives.iter_mut().for_each(normalize);
        return;
    }
    let piece = directives.len().div_ceil(threads);
    directives
        .par_iter_mut()
        // At most `threads` pieces.
        .with_min_len(piece)
        .for_each(normalize);
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustledger_booking::BookingEngine;
    use rustledger_core::BookingMethod;

    /// One year of every kind of transaction the two halves of booking
    /// treat differently: interpolated with no running balance read (the
    /// pre-booked fast path), failing to interpolate, failing to apply
    /// (overflow, rolled back after the pre-booked interpolation), cost
    /// buys and reductions (FIFO and STRICT, with elided amounts and an
    /// elided-units sale), a reduction that matches nothing, a units number
    /// written without its currency, and a `{}` cost written without one.
    fn year(y: u32) -> String {
        format!(
            r#"
{y}-01-01 open Assets:Cash
{y}-01-01 open Assets:Big
{y}-01-01 open Assets:Stock "FIFO"
{y}-01-01 open Assets:Strict "STRICT"
{y}-01-01 open Expenses:Food
{y}-01-01 open Income:Gains
{y}-01-01 open Equity:Open
{y}-01-02 * "fast path"
  Expenses:Food   10.005 USD
  Assets:Cash
{y}-01-03 * "two elided: fails to interpolate"
  Expenses:Food
  Assets:Cash
{y}-01-04 * "buy"
  Assets:Stock    10 ABC {{100.00 USD}}
  Assets:Cash
{y}-01-04 * "buy strict"
  Assets:Strict   5 XYZ {{20 USD}}
  Assets:Strict   5 XYZ {{21 USD}}
  Assets:Cash
{y}-01-05 * "sell, elided gains"
  Assets:Stock    -4 ABC {{}} @ 110.00 USD
  Assets:Cash     440.00 USD
  Income:Gains
{y}-01-05 * "ambiguous strict sale"
  Assets:Strict   -1 XYZ {{}}
  Assets:Cash     20 USD
{y}-01-06 * "sell more than held"
  Assets:Stock    -100 ABC {{}}
  Assets:Cash     10000 USD
{y}-01-07 * "elided units sale"
  Assets:Stock    ABC {{100.00 USD}}
  Assets:Cash     200.00 USD
{y}-01-08 * "number only"
  Assets:Cash     12.50
  Expenses:Food
{y}-01-09 * "cost without currency"
  Assets:Stock    1 ABC {{}}
  Assets:Cash     -101.00 USD
{y}-01-10 * "huge"
  Assets:Big      50000000000000000000000000000 USD
  Equity:Open
{y}-01-11 * "huge again: overflows on apply"
  Assets:Big      50000000000000000000000000000 USD
  Equity:Open
{y}-01-12 * "fast path after"
  Expenses:Food   3 EUR
  Expenses:Food   2 USD
  Assets:Cash    -3 EUR
  Assets:Cash
"#
        )
    }

    fn ledger() -> Vec<Spanned<Directive>> {
        let text: String = (2001..2006).map(year).collect();
        let mut directives = rustledger_parser::parse(&text).directives;
        directives.sort_by_key(|d| rustledger_core::booking_sort_key(&d.value));
        directives
    }

    /// Everything booking produced: each transaction's result, the
    /// directives as booking left them, and the final inventories.
    fn book_all(marks: bool, pipeline: Option<(usize, usize)>) -> String {
        let mut directives = ledger();
        let mut engine =
            BookingEngine::with_method(BookingMethod::Strict).with_interpolated_marks(marks);
        engine.register_account_methods(directives.iter().map(|s| &s.value));
        let pre_booker = engine.pre_booker();
        let mut log = Vec::new();
        {
            let mut book_one =
                |i: usize, spanned: &mut Spanned<Directive>, pre: Option<PreBooked>| {
                    if let Directive::Transaction(txn) = &mut spanned.value {
                        let result = match pre {
                            Some(pre) => engine.book_interpolate_apply_pre_booked(txn, pre),
                            None => engine.book_interpolate_apply_recorded(txn),
                        };
                        log.push(format!("{i}: {result:?}"));
                    }
                };
            match pipeline {
                Some((threads, chunk)) => {
                    book_pipelined_with(&mut directives, &pre_booker, threads, chunk, book_one);
                }
                None => {
                    for (i, d) in directives.iter_mut().enumerate() {
                        book_one(i, d, None);
                    }
                }
            }
        }
        let mut inventories: Vec<_> = engine.inventories().collect();
        inventories.sort_by(|a, b| a.0.cmp(b.0));
        format!("{log:#?}\n{directives:#?}\n{inventories:#?}")
    }

    #[test]
    fn test_book_pipelined_matches_sequential() {
        for marks in [false, true] {
            let sequential = book_all(marks, None);
            // The ledger books some of everything, or this compares little.
            // Both balance verdicts too: they are recorded for the validator
            // (`rustledger_booking::BookingRecord`), and must not depend on
            // the thread a transaction was pre-booked on.
            for needle in [
                "gains: [], residual_zero: true",
                "residual_zero: false",
                "Err(",
                "CapitalGain",
            ] {
                assert!(sequential.contains(needle), "no {needle} in {sequential}");
            }
            for threads in [2, 3, 4, 16] {
                for chunk in [1, 2, 3, 7, 64, 4096] {
                    assert_eq!(
                        book_all(marks, Some((threads, chunk))),
                        sequential,
                        "marks {marks}, {threads} threads, chunks of {chunk}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_threads_from_defaults_and_overrides() {
        assert_eq!(threads_from(None), PARALLEL_BOOKING_THREADS);
        assert_eq!(threads_from(Some("1")), 1);
        assert_eq!(threads_from(Some("0")), 1);
        assert_eq!(threads_from(Some(" 8 ")), 8);
        assert_eq!(threads_from(Some("lots")), PARALLEL_BOOKING_THREADS);
    }

    #[test]
    fn test_threads_for_short_stream_is_sequential() {
        assert_eq!(threads_for(0), 1);
        assert_eq!(threads_for(MIN_DIRECTIVES - 1), 1);
    }
}
