//! A directive with a huge number of metadata lines parses and formats in
//! near-linear time (#2835 review).
//!
//! `Metadata` is a vector with a linear-scan `insert`, so building it with one
//! insert per line made the parser quadratic: one transaction with 40,000
//! keys took 2.35 s to parse where the hash map took 0.08 s, and 100,000 took
//! 36 s. The parser reads untrusted text and the LSP reparses on every edit,
//! so it builds through `MetadataBuilder` instead. The exact bound lives in
//! `rustledger-core` (a key-comparison count); this is the end-to-end check.
//!
//! It compares sizes rather than timing one against a fixed bound: four times
//! the keys must cost under nine times the time (linear is about four,
//! quadratic about sixteen). A fixed bound flaked on a loaded machine, and so
//! would one ratio, so the comparison is made up to `ATTEMPTS` times and
//! passes on the first within its bound: a scheduling stall is in one
//! measurement, a quadratic build in every one.

use rustledger_core::Directive;
use rustledger_parser::cst::parse_red_only;
use rustledger_parser::parse;
use std::time::{Duration, Instant};

/// Keys of the smaller transaction; the larger has four times as many.
const KEYS: usize = 10_000;

/// Measurements of the comparison before it fails.
const ATTEMPTS: usize = 5;

fn ledger(keys: usize) -> String {
    let mut src = String::from("2024-01-02 * \"many\"\n");
    for i in 0..keys {
        src.push_str(&format!("  key-{i}: {i}\n"));
    }
    // A repeated key on a transaction keeps its first place and its first
    // value, as in beancount, and is reported (#2893).
    src.push_str("  key-0: \"last\"\n");
    src
}

fn check(path: &str, keys: usize, directives: &[rustledger_core::Spanned<Directive>]) {
    let Directive::Transaction(t) = &directives[0].value else {
        panic!("{path}: expected a transaction");
    };
    assert_eq!(t.meta.len(), keys, "{path}");
    let (first, value) = t.meta.iter().next().expect("a key");
    assert_eq!(first.as_str(), "key-0", "{path}");
    assert_eq!(value.to_string(), "0", "{path}");
}

/// Both parses of `src`, checked, and the time they took together.
fn parse_both(src: &str, keys: usize) -> Duration {
    let start = Instant::now();
    let green = parse(src);
    let red = parse_red_only(src);
    let elapsed = start.elapsed();
    check("green", keys, &green.directives);
    check("red", keys, &red.directives);
    elapsed
}

#[test]
fn test_parse_many_metadata_keys_is_not_quadratic() {
    let (small, large) = (ledger(KEYS), ledger(4 * KEYS));
    let mut attempts = Vec::new();
    for _ in 0..ATTEMPTS {
        let ts = parse_both(&small, KEYS);
        let tl = parse_both(&large, 4 * KEYS);
        if tl < ts * 9 + Duration::from_millis(50) {
            return;
        }
        attempts.push(format!("{KEYS} keys in {ts:?}, {} in {tl:?}", 4 * KEYS));
    }
    panic!(
        "parsing one transaction with 4x the metadata keys (twice) took over 9x as long on all \
         {ATTEMPTS} attempts; building `Metadata` one `insert` at a time is quadratic:\n{}",
        attempts.join("\n")
    );
}
