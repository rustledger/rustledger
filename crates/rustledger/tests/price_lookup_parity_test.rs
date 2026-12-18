//! Which price BQL's `getprice` / `convert` and the returns report use (#3453).
//!
//! Wherever bean-query answers, rledger gives its answer, digit for digit:
//!
//! - `getprice(base, quote)` and `convert` of an amount read the pair itself,
//!   either direction (beancount's price map holds both, the reverse as its
//!   28-digit `1 / rate`);
//! - `convert` of a position or inventory reads the pair, else hops once through
//!   the position's cost currency (`number × rate1 × rate2`, beancount's
//!   `convert_position`).
//!
//! Only where bean-query finds nothing (NULL from `getprice`, the amount left
//! unconverted) does rledger chain through another currency, a documented
//! extension (`Q-25` in `docs/reference/compatibility.md`).
//!
//! Every `BQ_*` / `bq` value below is bean-query 0.2.0's (beancount 3.2.3)
//! output on the same ledger. Where the chained extension answers instead,
//! the test spells out both.

mod common;

use std::process::Command;

/// Run `rledger <pre> <ledger file> <post>` and return stdout, failing on a
/// non-zero exit.
fn run(ledger: &str, pre: &[&str], post: &[&str]) -> String {
    let dir = tempfile::TempDir::new().expect("temp dir");
    let file = dir.path().join("ledger.beancount");
    std::fs::write(&file, ledger).expect("write ledger");
    let out = Command::new(common::rledger_binary())
        .args(pre)
        .arg(&file)
        .args(post)
        .env("HOME", dir.path())
        .env("XDG_CONFIG_HOME", dir.path())
        .output()
        .expect("run rledger");
    assert!(
        out.status.success(),
        "rledger {pre:?} {post:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("utf8 stdout")
}

/// One BQL cell, from the JSON output (raw digits, no display rounding): an
/// amount as `number currency`, an inventory as its positions' units joined
/// by `, `, a number as itself, NULL as `NULL`.
fn cell(ledger: &str, expr: &str) -> String {
    let bql = format!("SELECT {expr} AS c WHERE account = 'Assets:A'");
    let out = run(ledger, &["query", "--no-cache", "-f", "json"], &[&bql]);
    let json: serde_json::Value = serde_json::from_str(&out).expect("json output");
    let rows = json["rows"].as_array().expect("rows");
    assert_eq!(rows.len(), 1, "one posting to Assets:A: {out}");
    let amount = |a: &serde_json::Value| {
        format!(
            "{} {}",
            a["number"].as_str().expect("number"),
            a["currency"].as_str().expect("currency")
        )
    };
    match &rows[0][0] {
        serde_json::Value::Null => "NULL".to_string(),
        serde_json::Value::String(s) => s.clone(),
        v if v.get("positions").is_some() => v["positions"]
            .as_array()
            .expect("positions")
            .iter()
            .map(|p| amount(&p["units"]))
            .collect::<Vec<_>>()
            .join(", "),
        v => amount(v),
    }
}

/// A ledger holding one posting to `Assets:A`, with `prices` declared.
fn ledger(prices: &str, holding: &str) -> String {
    format!(
        "2024-01-01 open Assets:A\n2024-01-01 open Equity:Opening\n\n{prices}\n\
         2024-01-02 * \"Buy\"\n  Assets:A  {holding}\n  Equity:Opening\n"
    )
}

/// The four lookups of the matrix, in order: `getprice`, `convert` of an
/// amount, of a position, of an inventory.
fn lookups(ledger: &str, base: &str, target: &str) -> [String; 4] {
    [
        cell(ledger, &format!("getprice('{base}', '{target}')")),
        cell(ledger, &format!("convert(units(position), '{target}')")),
        cell(ledger, &format!("convert(position, '{target}')")),
        cell(ledger, &format!("convert(sum(position), '{target}')")),
    ]
}

#[test]
fn test_price_lookup_direct_price_matches_bean_query() {
    let l = ledger("2024-01-01 price HOOL 100 EUR\n", "10 HOOL {90 USD}");
    assert_eq!(
        lookups(&l, "HOOL", "EUR"),
        ["100", "1000 EUR", "1000 EUR", "1000 EUR"]
    );
}

/// An inverse-only pair reads beancount's 28-digit reciprocal, and the
/// product is rounded to 28 digits as Python rounds it: bean-query's
/// `0.9999999999999999999999999999 EUR`, not `1 EUR`.
#[test]
fn test_price_lookup_inverse_price_matches_bean_query_digits() {
    let l = ledger("2024-01-01 price EUR 3 HOOL\n", "3 HOOL {90 USD}");
    let bq = "0.9999999999999999999999999999 EUR";
    assert_eq!(
        lookups(&l, "HOOL", "EUR"),
        ["0.3333333333333333333333333333", bq, bq, bq]
    );
}

/// Only the cost currency connects the position to the target. bean-query
/// converts the position through it, but not the bare amount, and has no
/// `getprice`; rledger's chain answers those two.
#[test]
fn test_price_lookup_cost_currency_hop_matches_bean_query() {
    let l = ledger(
        "2024-01-01 price HOOL 110 USD\n2024-01-01 price USD 0.90 EUR\n",
        "10 HOOL {100 USD}",
    );
    let [getprice, amount, position, inventory] = lookups(&l, "HOOL", "EUR");
    assert_eq!(position, "990.00 EUR", "bean-query: 990.00 EUR");
    assert_eq!(inventory, "990.00 EUR", "bean-query: 990.00 EUR");
    // bean-query: NULL and `10 HOOL`; the chained extension answers.
    assert_eq!(getprice, "99.00");
    assert_eq!(amount, "990.00 EUR");
}

/// The hop's second leg is an inverse: `10 × 110 × (1 / 1.10)` with each
/// product rounded to 28 digits, bean-query's
/// `1000.000000000000000000000000 EUR`.
#[test]
fn test_price_lookup_cost_currency_hop_through_an_inverse_matches_bean_query_digits() {
    let l = ledger(
        "2024-01-01 price HOOL 110 USD\n2024-01-01 price EUR 1.10 USD\n",
        "10 HOOL {100 USD}",
    );
    let [getprice, amount, position, inventory] = lookups(&l, "HOOL", "EUR");
    assert_eq!(position, "1000.000000000000000000000000 EUR");
    assert_eq!(inventory, "1000.000000000000000000000000 EUR");
    // bean-query: NULL and `10 HOOL`. The chain divides by the inverse leg's
    // written rate instead of multiplying by its reciprocal: `110 / 1.10`.
    assert_eq!(getprice, "100");
    assert_eq!(amount, "1000 EUR");
}

#[test]
fn test_price_lookup_no_path_matches_bean_query() {
    let l = ledger("2024-01-01 price HOOL 110 USD\n", "10 HOOL {100 USD}");
    assert_eq!(
        lookups(&l, "HOOL", "EUR"),
        ["NULL", "10 HOOL", "10 HOOL", "10 HOOL"]
    );
}

/// Only a path through a currency that is not the cost currency exists.
/// bean-query gives NULL and leaves every amount unconverted; rledger's
/// chained extension answers all four.
#[test]
fn test_price_lookup_chained_path_only_where_bean_query_has_none() {
    let l = ledger(
        "2024-01-01 price HOOL 80 GBP\n2024-01-01 price GBP 1.20 EUR\n",
        "10 HOOL {100 USD}",
    );
    let bean_query = ["NULL", "10 HOOL", "10 HOOL", "10 HOOL"];
    let rledger = lookups(&l, "HOOL", "EUR");
    assert_ne!(rledger, bean_query);
    assert_eq!(rledger, ["96.00", "960.00 EUR", "960.00 EUR", "960.00 EUR"]);
}

/// The issue's second ledger: both a cost-currency path (via USD) and another
/// (via GBP) exist, on the same date. bean-query values the position through
/// its cost currency, `900.00 EUR`; rledger took GBP, which sorts first, and
/// gave `960.00 EUR`.
#[test]
fn test_price_lookup_position_converts_through_its_cost_currency_first() {
    let l = ledger(
        "2024-01-01 price HOOL 100 USD\n2024-01-01 price USD  0.90 EUR\n\
         2024-01-01 price HOOL 80 GBP\n2024-01-01 price GBP  1.20 EUR\n",
        "10 HOOL {100 USD}",
    );
    let [getprice, amount, position, inventory] = lookups(&l, "HOOL", "EUR");
    assert_eq!(position, "900.00 EUR");
    assert_eq!(inventory, "900.00 EUR");
    assert_eq!(
        cell(&l, "convert(position, 'EUR', 2024-06-01)"),
        "900.00 EUR"
    );
    // bean-query: NULL and `10 HOOL`. An amount has no cost currency, so the
    // chain ranks the paths; with equal dates the name decides (#2158).
    assert_eq!(getprice, "96.00");
    assert_eq!(amount, "960.00 EUR");
}

/// The issue's first ledger: no GBP/USD price, only both against SAR.
/// bean-query leaves `100.00 GBP` and gives NULL. rledger chains, and divides
/// by the inverted leg's written `3.75`: `128.00 USD`, not the
/// `128.00000000000000000000000002 USD` that multiplying by the stored
/// `1 / 3.75` left.
#[test]
fn test_price_lookup_chain_through_an_inverse_leg_has_no_trailing_noise() {
    let l = ledger(
        "2024-01-01 price GBP 4.80 SAR\n2024-01-01 price USD 3.75 SAR\n",
        "100.00 GBP",
    );
    let bean_query = ["NULL", "100.00 GBP", "100.00 GBP", "100.00 GBP"];
    let rledger = lookups(&l, "GBP", "USD");
    assert_ne!(rledger, bean_query);
    assert_eq!(rledger, ["1.28", "128.00 USD", "128.00 USD", "128.00 USD"]);
}

/// `getprice` without a date is bean-query's `date=None`: the latest price,
/// even one dated after today.
#[test]
fn test_price_lookup_getprice_without_a_date_reads_the_latest_price() {
    let l = ledger(
        "2024-01-01 price HOOL 100 USD\n2999-01-01 price HOOL 200 USD\n",
        "10 HOOL {100 USD}",
    );
    assert_eq!(cell(&l, "getprice('HOOL', 'USD')"), "200");
    assert_eq!(cell(&l, "getprice('HOOL', 'USD', 2025-01-01)"), "100");
}

/// The returns report values a holding by the same rule as BQL: on the
/// issue's ledger its current value is `convert(sum(position), 'EUR')`,
/// through the cost currency.
#[test]
fn test_price_lookup_returns_values_the_position_as_bql_does() {
    let l = ledger(
        "2024-01-01 price HOOL 100 USD\n2024-01-01 price USD  0.90 EUR\n\
         2024-01-01 price HOOL 80 GBP\n2024-01-01 price GBP  1.20 EUR\n",
        "10 HOOL {100 USD}",
    );
    let bql = cell(&l, "convert(sum(position), 'EUR')");
    assert_eq!(bql, "900.00 EUR");
    let report = run(
        &l,
        &[
            "report",
            "returns",
            "--investments",
            "Assets:A",
            "--currency",
            "EUR",
            "--end",
            "2024-12-31",
            "--no-pager",
        ],
        &[],
    );
    let current = report
        .lines()
        .find_map(|line| line.strip_prefix("Current value"))
        .map_or_else(|| panic!("no current value: {report}"), str::trim);
    assert_eq!(current, bql, "{report}");
}
