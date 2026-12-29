//! `rledger report commodities` lists every currency the ledger declares or
//! uses, and agrees with `rledger report stats` (#3547).
//!
//! The report used to walk commodity declarations, posting units, balances and
//! `price` directives on its own, and missed cost and `@`/`@@` price
//! currencies, account constraints, and amounts in metadata and `custom`
//! directives, which `report stats` counts (through
//! `rustledger_core::visit_currencies`). Both now come from one walk; the drift
//! guard below pins that the list and the counts agree.

mod common;

use serde_json::Value;
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

/// The ledger from #3547: `rledger check` accepts it.
const ISSUE: &str = r#"2024-01-01 commodity UNUSED
2024-01-01 open Assets:Broker STOCK,CONSTR
2024-01-01 open Assets:Cash
2024-01-02 *
  Assets:Broker  1 STOCK {10 CAD}
  Assets:Cash   -7 USD @@ 10 CAD
2024-01-03 custom "budget" Assets:Cash "monthly" 100 JPY
"#;

/// One currency at each position `visit_currencies` walks, with a declared
/// currency that is used (USD) and one that is not (UNUSED).
const EVERY_POSITION: &str = r#"2024-01-01 commodity USD
2024-01-01 commodity UNUSED
2024-01-01 open Assets:Broker STOCK,CONSTR
  limit: 5 OPENMETA
2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Fees
2024-01-02 * "buy"
  fee: 1 TXNMETA
  Assets:Broker  1 STOCK {10 CAD}
    lot-note: 2 POSTMETA
  Assets:Cash   -7 USD @@ 10 CAD
2024-01-03 * "fee"
  Expenses:Fees  1 EUR @ 1.1 USD
  Assets:Cash   -1.1 USD
2024-01-04 balance Assets:Cash -8.1 USD
2024-01-05 price STOCK 11 GBP
2024-01-06 price CHF 1.1 USD
2024-01-07 note Assets:Cash "rate"
  rate: AUD
2024-01-08 custom "budget" Assets:Cash "monthly" 100 JPY
"#;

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

fn write(dir: &Path, name: &str, source: &str) -> String {
    let path = dir.join(name);
    std::fs::write(&path, source).expect("write ledger");
    path.to_str().expect("UTF-8 path").to_owned()
}

fn report(file: &str, kind: &str, format: &str) -> String {
    run(&[
        "report",
        file,
        kind,
        "--format",
        format,
        "--no-cache",
        "--no-pager",
    ])
}

/// `report commodities`, from its CSV output, checked against the JSON and
/// text outputs so all three formats list the same currencies.
fn commodities(file: &str) -> Vec<String> {
    let csv = report(file, "commodities", "csv");
    let mut lines = csv.lines();
    assert_eq!(lines.next(), Some("commodity"), "{csv}");
    let list: Vec<String> = lines.map(str::to_owned).collect();

    let json: Vec<String> =
        serde_json::from_str(&report(file, "commodities", "json")).expect("JSON list");
    assert_eq!(json, list, "JSON vs CSV");

    let text = report(file, "commodities", "text");
    let mut lines = text.lines();
    assert_eq!(
        lines.next(),
        Some(format!("Commodities ({} total)", list.len()).as_str()),
        "{text}"
    );
    let text_list: Vec<String> = lines
        .skip(2)
        .filter(|l| !l.is_empty())
        .map(str::to_owned)
        .collect();
    assert_eq!(text_list, list, "text vs CSV");
    list
}

/// `report stats`'s (`commodities_declared`, `currencies_used`).
fn stats_counts(file: &str) -> (usize, usize) {
    let stats: Value =
        serde_json::from_str(&report(file, "stats", "json")).expect("report stats JSON");
    let count = |key: &str| {
        usize::try_from(
            stats[key]
                .as_u64()
                .unwrap_or_else(|| panic!("{key}: {stats}")),
        )
        .expect("count fits")
    };
    (count("commodities_declared"), count("currencies_used"))
}

/// The currencies `source`'s `commodity` lines declare.
fn declared(source: &str) -> BTreeSet<String> {
    source
        .lines()
        .filter_map(|l| l.split_once(" commodity "))
        .map(|(_, currency)| currency.trim().to_owned())
        .collect()
}

/// `source` without its `commodity` directives (none of the fixtures' have
/// metadata, so each is one line).
fn without_declarations(source: &str) -> String {
    source
        .lines()
        .filter(|l| !l.contains(" commodity "))
        .flat_map(|l| [l, "\n"])
        .collect()
}

#[test]
fn test_report_commodities_lists_cost_price_constraint_and_custom_currencies() {
    let dir = tempfile::tempdir().expect("tempdir");
    let file = write(dir.path(), "issue.beancount", ISSUE);
    assert_eq!(
        commodities(&file),
        ["CAD", "CONSTR", "JPY", "STOCK", "UNUSED", "USD"]
    );
    // The issue's `report stats` figure: five used, one more declared.
    assert_eq!(stats_counts(&file), (1, 5));
}

#[test]
fn test_report_commodities_reaches_every_currency_position() {
    let dir = tempfile::tempdir().expect("tempdir");
    let file = write(dir.path(), "every.beancount", EVERY_POSITION);
    assert_eq!(
        commodities(&file),
        [
            "AUD", "CAD", "CHF", "CONSTR", "EUR", "GBP", "JPY", "OPENMETA", "POSTMETA", "STOCK",
            "TXNMETA", "UNUSED", "USD",
        ]
    );
}

/// Drift guard: on every fixture, `report commodities` lists exactly the
/// currencies `report stats` counts. Without the declarations the list's length
/// is `currencies_used`; with them it is `commodities_declared` plus
/// `currencies_used`, less the declared currencies that are also used.
#[test]
fn test_report_commodities_agrees_with_report_stats() {
    let dir = tempfile::tempdir().expect("tempdir");
    for (name, source) in [("issue", ISSUE), ("every", EVERY_POSITION)] {
        let file = write(dir.path(), &format!("{name}.beancount"), source);
        let undeclared = write(
            dir.path(),
            &format!("{name}-undeclared.beancount"),
            &without_declarations(source),
        );

        let (declared_count, used_count) = stats_counts(&file);
        let used: BTreeSet<String> = commodities(&undeclared).into_iter().collect();
        assert_eq!(used.len(), used_count, "{name}: used currencies vs stats");
        assert_eq!(
            stats_counts(&undeclared),
            (0, used_count),
            "{name}: a declaration is not a use"
        );

        let declared = declared(source);
        assert_eq!(declared.len(), declared_count, "{name}: declared vs stats");
        let listed: BTreeSet<String> = commodities(&file).into_iter().collect();
        assert_eq!(
            listed,
            declared.union(&used).cloned().collect(),
            "{name}: list is declared plus used"
        );
        assert_eq!(
            listed.len(),
            declared_count + used_count - declared.intersection(&used).count(),
            "{name}: list length vs stats"
        );
    }
}
