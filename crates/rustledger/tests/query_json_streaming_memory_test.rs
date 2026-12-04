//! `rledger query -f json` holds about as much heap as `-f csv` does on the
//! same query, however large the output (#3261).
//!
//! A running `balance` over a lot-heavy account is quadratic in the ledger:
//! every row carries every lot still held. CSV and text stream it out row by
//! row. JSON built the whole document first, as a `serde_json::Value` tree
//! (a `BTreeMap` node and two `String`s per lot per row) and then as one
//! `String`, so its peak heap was some twenty times the size of its output:
//! the `scripts/instr-bench.py` `fifo`, `investment` and `booking-strict`
//! ledgers ran out of memory with nothing written.
//!
//! Bounded by work, not by the clock: the peak heap is counted by a counting
//! global allocator (`dhat::Alloc`), which is deterministic for a given
//! build, and compared with CSV's on the same ledger and query. The output
//! here is about 3.9 MB of JSON; before the fix the JSON run peaked at 75 MB of
//! heap, 35 times the 2.2 MB CSV peaks at, and the bound is 2.
//!
//! dhat's profiler is process-global: two running at once panic, and any
//! allocation in another test thread would be counted against this one. So
//! this file holds exactly ONE test, which the test runner then runs on its
//! own, in its own process. Put another allocation test in its own file.

#[cfg(not(miri))]
#[global_allocator]
static ALLOC: dhat::Alloc = dhat::Alloc;

use clap::Parser;
use rustledger::cmd::query::{Args, run_with_writer};
use std::fmt::Write as _;
use std::io;

/// The most heap a JSON query may hold at its peak, as a multiple of what
/// the same query holds in CSV.
///
/// Measured on this ledger: 75,059,882 bytes for the whole-document JSON
/// against 2,169,148 for CSV, 35 times, a factor that grows with the ledger
/// as the output does. Streamed, JSON peaks no higher than CSV: the high-water
/// mark is unchanged by the JSON run.
const MAX_JSON_PEAK_OVER_CSV: usize = 2;

/// A FIFO account that buys a new lot most days and sells from the oldest
/// with `{}` every third, so the lots held, and with them the width of the
/// `balance` column, grow with the ledger: the shape of `instr-bench.py`'s
/// `fifo` ledger, without its random numbers.
fn lot_heavy_ledger(transactions: usize) -> String {
    let mut ledger = String::from(
        "2020-01-01 open Assets:Broker:HOOL HOOL \"FIFO\"\n\
         2020-01-01 open Assets:Broker:Cash USD\n\
         2020-01-01 open Income:Gains USD\n\n",
    );
    let mut date = Days {
        year: 2020,
        month: 1,
        day: 2,
    };
    for i in 0..transactions {
        let day = date.next();
        if i % 3 == 2 {
            writeln!(
                ledger,
                "{day} * \"Sell HOOL\"\n  Assets:Broker:HOOL  -1 HOOL {{}} @ 500.00 USD\n  \
                 Assets:Broker:Cash  500.00 USD\n  Income:Gains\n"
            )
            .expect("writing to a String cannot fail");
        } else {
            let units = 2 + i % 7;
            let cost = 10 + i;
            writeln!(
                ledger,
                "{day} * \"Buy HOOL\"\n  Assets:Broker:HOOL  {units} HOOL {{{cost}.00 USD}}\n  \
                 Assets:Broker:Cash  -{}.00 USD\n",
                units * cost
            )
            .expect("writing to a String cannot fail");
        }
    }
    ledger
}

/// Consecutive calendar days, without a date crate: every month is taken as
/// 28 days long, which is all a test ledger needs (a valid, increasing date).
struct Days {
    year: u32,
    month: u32,
    day: u32,
}

impl Days {
    fn next(&mut self) -> String {
        let today = format!("{:04}-{:02}-{:02}", self.year, self.month, self.day);
        self.day += 1;
        if self.day > 28 {
            self.day = 1;
            self.month += 1;
            if self.month > 12 {
                self.month = 1;
                self.year += 1;
            }
        }
        today
    }
}

/// Counts what is written and keeps none of it, so the output does not count
/// against the heap being measured.
#[derive(Default)]
struct CountingSink(usize);

impl io::Write for CountingSink {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0 += buf.len();
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Runs the running-balance query in `format`, returning the bytes written
/// and the heap's high-water mark so far.
fn run_query(path: &std::path::Path, format: &str) -> (usize, usize) {
    let path = path.to_str().expect("a temp path is UTF-8");
    let args = Args::try_parse_from([
        "query",
        "--no-cache",
        "-f",
        format,
        path,
        "SELECT date, account, position, balance",
    ])
    .expect("query arguments parse");
    let mut out = CountingSink::default();
    run_with_writer(&args, &mut out, None, &mut io::sink()).expect("query runs");
    (out.0, dhat::HeapStats::get().max_bytes)
}

#[test]
#[cfg_attr(
    miri,
    ignore = "dhat's global allocator and backtraces are not useful under Miri; \
              this test checks allocation volume, not memory safety"
)]
fn test_query_json_peak_heap_stays_near_csv_on_a_lot_heavy_ledger() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("lots.beancount");
    std::fs::write(&path, lot_heavy_ledger(240)).expect("write ledger");

    let _profiler = dhat::Profiler::builder().testing().build();
    // CSV first: `max_bytes` is a high-water mark that only rises, so after
    // the JSON run it is the larger of the two peaks, and it can only exceed
    // the bound if JSON's peak does.
    let (csv_bytes, csv_peak) = run_query(&path, "csv");
    let (json_bytes, peak_after_json) = run_query(&path, "json");

    // The query really is lot-heavy: the output is big, and quadratic, so a
    // ledger change that stopped growing the lots cannot quietly turn this
    // into a test of nothing.
    assert!(
        json_bytes > 2_000_000 && csv_bytes > 500_000,
        "the ledger was meant to be lot-heavy: {json_bytes} bytes of JSON, \
         {csv_bytes} of CSV"
    );
    assert!(
        peak_after_json <= MAX_JSON_PEAK_OVER_CSV * csv_peak,
        "JSON held {peak_after_json} bytes of heap at its peak where CSV held {csv_peak} \
         (the bound is {MAX_JSON_PEAK_OVER_CSV}x), writing {json_bytes} bytes: \
         is the document built in memory before it is written?"
    );
}
