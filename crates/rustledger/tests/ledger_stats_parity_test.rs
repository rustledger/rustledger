//! Drift guard: `rledger report stats` and `rledger doctor stats` report the
//! same number for every statistic they share (#3443).
//!
//! They used to count separately: "Commodities" meant `commodity` directives in
//! one and every currency seen in the other, and `doctor stats` counted the
//! parsed stream before plugins added entries. The fixture exercises each way
//! they diverged: an include, several currencies, a declared-but-unused
//! commodity, used-but-undeclared currencies, and two plugins that add entries
//! (`auto_accounts` adds an `open`, `implicit_prices` adds `price`s).

mod common;

use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

const MAIN: &str = r#"option "title" "Stats parity"
plugin "beancount.plugins.auto_accounts"
plugin "beancount.plugins.implicit_prices"
include "accounts.beancount"

2024-01-01 commodity USD
2024-01-01 commodity UNUSED

2024-01-05 * "Buy"
  Assets:Broker   2 HOOL {50 USD}
  Assets:Bank   -100 USD

2024-02-01 * "Trip"
  Expenses:Travel   30 EUR @ 1.10 USD
  Assets:Bank      -33 USD

2024-03-01 balance Assets:Bank -133 USD
2024-03-02 price HOOL 55 USD
"#;

const ACCOUNTS: &str = "2024-01-01 open Assets:Bank USD\n2024-01-01 open Assets:Broker\n";

fn write_fixture(dir: &Path) -> std::path::PathBuf {
    std::fs::write(dir.join("accounts.beancount"), ACCOUNTS).expect("write include");
    let main = dir.join("main.beancount");
    std::fs::write(&main, MAIN).expect("write main");
    main
}

fn run(args: &[&str]) -> String {
    let output = Command::new(common::rledger_binary())
        .args(args)
        .env("BEANCOUNT_DISABLE_LOAD_CACHE", "1")
        .output()
        .expect("run rledger");
    assert!(
        output.status.success(),
        "rledger {args:?} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("UTF-8 output")
}

/// The JSON key each `doctor stats` text label reports. A doctor row missing
/// here fails the test, so a new shared statistic cannot go unchecked.
fn doctor_key(label: &str) -> Option<&'static str> {
    Some(match label {
        "Directives" => "total_directives",
        "Transactions" => "transactions",
        "Postings" => "postings",
        "Accounts" => "accounts",
        "Commodities declared" => "commodities_declared",
        "Currencies used" => "currencies_used",
        "Balances" => "balance_assertions",
        "Prices" => "prices",
        // Reported by `doctor stats` only: a property of the parse, not a
        // count of the ledger.
        "Parse errors" => return None,
        other => panic!("doctor stats row {other:?} has no report stats key"),
    })
}

/// `doctor stats` text as the `report stats` JSON keys it shares.
fn doctor_stats(text: &str) -> BTreeMap<&'static str, Value> {
    let mut stats = BTreeMap::new();
    for line in text.lines().map(str::trim) {
        if let Some(range) = line.strip_prefix("Date range: ") {
            let (first, last) = range.split_once(" to ").expect("date range");
            stats.insert("first_date", Value::from(first));
            stats.insert("last_date", Value::from(last));
        } else if let Some((label, value)) = line.split_once(':')
            && let Ok(count) = value.trim().parse::<u64>()
            && let Some(key) = doctor_key(label)
        {
            assert!(
                stats.insert(key, Value::from(count)).is_none(),
                "{key} twice in {text}"
            );
        }
    }
    stats
}

#[test]
fn test_report_stats_and_doctor_stats_agree_on_every_shared_statistic() {
    let dir = tempfile::tempdir().expect("tempdir");
    let main = write_fixture(dir.path());
    let main = main.to_str().expect("UTF-8 path");

    let report: Value = serde_json::from_str(&run(&[
        "report",
        main,
        "stats",
        "--format",
        "json",
        "--no-cache",
        "--no-pager",
    ]))
    .expect("report stats JSON");
    let doctor = doctor_stats(&run(&["doctor", "stats", main]));

    // Every row doctor prints, so a row dropped from either side fails too.
    assert_eq!(
        doctor.keys().copied().collect::<Vec<_>>(),
        [
            "accounts",
            "balance_assertions",
            "commodities_declared",
            "currencies_used",
            "first_date",
            "last_date",
            "postings",
            "prices",
            "total_directives",
            "transactions",
        ]
    );
    for (key, value) in &doctor {
        assert_eq!(&report[*key], value, "{key}: report stats vs doctor stats");
    }

    // The fixture exercises what used to differ: the pinned values are what
    // makes the equality above mean something.
    assert_eq!(
        report,
        json!({
            "transactions": 2,
            "postings": 4,
            // Two opened in the include, one added by `auto_accounts`.
            "accounts": 3,
            // USD and UNUSED; UNUSED is never used.
            "commodities_declared": 2,
            // USD, HOOL and EUR; HOOL and EUR are never declared.
            "currencies_used": 3,
            "balance_assertions": 1,
            // One written, two added by `implicit_prices`.
            "prices": 3,
            "pads": 0,
            "events": 0,
            "notes": 0,
            "documents": 0,
            "queries": 0,
            "custom": 0,
            "total_directives": 11,
            "first_date": "2024-01-05",
            "last_date": "2024-02-01"
        })
    );
}
