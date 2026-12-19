//! Every digit rledger computes at the division points of
//! `docs/reference/compatibility.md` §18 ("Total Prices and Total Costs That
//! Do Not Divide Evenly"), pinned in full (#3340).
//!
//! Semantic parity (`scripts/compat-semantic-parity.py`) compares numbers to
//! 20 significant digits, by decision, so it cannot see digits 21–28: exactly
//! where beancount's 28-digit quotients and rledger's exact values part.
//! `-999.9999999999999999999999999` and `-1000.00` are the same number to 20
//! digits. This test is the guard for those digits: each expected string is
//! the whole value, so a change in any digit fails it.
//!
//! Each row records what beancount 3.2.3 produces beside rledger's value
//! (`beancount.loader.load_file`, then `p.units`, `p.cost.number`,
//! `p.price.number` and `beancount.core.convert.get_weight(p)`, run on this
//! ledger). Where they differ, the difference is the deliberate one §18
//! documents: rledger weighs a total or an interpolated balance exactly,
//! beancount multiplies back a quotient rounded to 28 digits.
//!
//! Pinned at two surfaces, because they render differently: the booked
//! postings through the library (`rustledger_loader::load`, the weight from
//! `rustledger_booking::posting_weight`, which BQL's `weight` column calls),
//! and what `rledger query` prints (`PRINT`, and `str()` of the BQL columns,
//! which shows every digit where the default table display rounds).
//!
//! Neighboring pins: `rustledger-loader/tests/per_unit_python_division_test.rs`
//! (per-unit quotients from totals), `total_price_face_value_test.rs` and
//! `exact_lot_total_test.rs` (the balance verdicts and the half-cent gain).

mod common;

use rustledger_core::{CostNumber, Directive, Transaction};
use rustledger_loader::{Ledger, LoadOptions, load};
use std::io::Write;
use std::path::Path;
use std::process::Command;

/// Whole-number legs in the first six, so the tolerance is zero and
/// beancount's rounding shows (it reports the first two as unbalanced). The
/// two units solves are the shape of #3452 without its grid, so no grid
/// rounds their quotients.
const LEDGER: &str = r#"2024-01-01 open Assets:Bank
2024-01-01 open Assets:X
2024-01-01 open Assets:Stock
2024-01-01 open Assets:Avg "AVERAGE"
2024-01-01 open Income:Gains
2024-01-01 open Assets:Cash
2024-01-01 open Assets:Fund

2024-01-02 * "interpolated price"
  Assets:X  3 X @ USD
  Assets:Bank  -10 USD

2024-01-03 * "interpolated cost"
  Assets:Stock  3 Y {USD}
  Assets:Bank  -10 USD

2024-01-04 * "total price"
  Assets:X  3 HOOL @@ 1000.00 USD
  Assets:Bank

2024-01-05 * "total cost"
  Assets:Stock  3 Z {{1000.00 USD}}
  Assets:Bank

2024-01-06 * "compound cost"
  Assets:Stock  17.125 ACME {286.04 # 2.75 USD}
  Assets:Bank

2024-01-07 * "total-cost lot sold whole"
  Assets:Stock  -3 Z {} @ 400.00 USD
  Assets:Bank  1200.00 USD
  Income:Gains

2024-01-08 * "units through price"
  Assets:Stock  11 HOOL {78.15 USD}
  Assets:Cash  EUR @ (1 / 3.75) USD

2024-01-09 * "units through cost"
  Assets:Bank  -859.65 USD
  Assets:Fund  EUR {(1 / 3.75) USD}

2024-02-01 * "average buy 1"
  Assets:Avg  1 W {10.00 USD}
  Assets:Bank

2024-02-02 * "average buy 2"
  Assets:Avg  2 W {11.00 USD}
  Assets:Bank

2024-02-03 * "average sell"
  Assets:Avg  -1 W {}
  Assets:Bank  12.00 USD
  Income:Gains

2024-02-04 * "average sell rest"
  Assets:Avg  -2 W {}
  Assets:Bank  24.00 USD
  Income:Gains
"#;

/// One booked posting: `(narration, account, units, cost, price, weight)`,
/// each number the full `Decimal` string. `cost` is the per-unit cost, then
/// ` / total T` when booking keeps the lot's exact total beside it.
type Row = (
    &'static str,
    &'static str,
    &'static str,
    Option<&'static str>,
    Option<&'static str>,
    &'static str,
);

/// rledger's booked values. The comment above each case is beancount 3.2.3's
/// result for the same posting, where it differs.
const BOOKED: &[Row] = &[
    // Price interpolation by division, `10 / 3`. beancount: price
    // 3.333333333333333333333333333 (28 digits), weight
    // 9.999999999999999999999999999, and `Transaction does not balance:
    // (-0.000000000000000000000000001 USD)`. rledger keeps the 29th digit, so
    // its interpolation balances.
    (
        "interpolated price",
        "Assets:X",
        "3",
        None,
        Some("3.3333333333333333333333333333"),
        "10.000000000000000000000000000",
    ),
    (
        "interpolated price",
        "Assets:Bank",
        "-10",
        None,
        None,
        "-10",
    ),
    // Cost interpolation by division. beancount: the same per-unit cost, but
    // weight 9.999999999999999999999999999 and the same unbalanced error;
    // rledger keeps the exact total 10.
    (
        "interpolated cost",
        "Assets:Stock",
        "3",
        Some("3.333333333333333333333333333 / total 10"),
        None,
        "10",
    ),
    ("interpolated cost", "Assets:Bank", "-10", None, None, "-10"),
    // `@@` total price. beancount: the same per-unit price and weight; the
    // elided leg is -999.9999999999999999999999999. rledger interpolates the
    // elided leg from the total as written.
    (
        "total price",
        "Assets:X",
        "3",
        None,
        Some("333.3333333333333333333333333"),
        "999.9999999999999999999999999",
    ),
    (
        "total price",
        "Assets:Bank",
        "-1000.00",
        None,
        None,
        "-1000.00",
    ),
    // `{{T}}` total cost. beancount: the same per-unit cost, weight
    // 999.9999999999999999999999999, elided leg -999.9999999999999999999999999.
    (
        "total cost",
        "Assets:Stock",
        "3",
        Some("333.3333333333333333333333333 / total 1000.00"),
        None,
        "1000.00",
    ),
    (
        "total cost",
        "Assets:Bank",
        "-1000.00",
        None,
        None,
        "-1000.00",
    ),
    // `{per # total}` compound cost: `(2.75 + 286.04 × 17.125) / 17.125`.
    // beancount: the same per-unit cost, weight and elided leg
    // ±4901.185000000000000000000001 (the 28th digit).
    (
        "compound cost",
        "Assets:Stock",
        "17.125",
        Some("286.2005839416058394160583942 / total 4901.18500"),
        None,
        "4901.18500",
    ),
    (
        "compound cost",
        "Assets:Bank",
        "-4901.18500",
        None,
        None,
        "-4901.18500",
    ),
    // The `{{T}}` lot sold whole. beancount: the same per-unit cost, weight
    // -999.9999999999999999999999999; the gain -200.00 in both.
    (
        "total-cost lot sold whole",
        "Assets:Stock",
        "-3",
        Some("333.3333333333333333333333333 / total 1000.00"),
        Some("400.00"),
        "-1000.00",
    ),
    (
        "total-cost lot sold whole",
        "Assets:Bank",
        "1200.00",
        None,
        None,
        "1200.00",
    ),
    (
        "total-cost lot sold whole",
        "Income:Gains",
        "-200.00",
        None,
        None,
        "-200.00",
    ),
    // Units solved through a price, `859.65 / 0.2666666666666666666666666667`,
    // divided as beancount divides it: 28 significant digits (#3452). The
    // same units and weight in beancount, which then reports `Transaction does
    // not balance: (-1E-25 USD)`; the exact balance check allows a solved
    // number half its last place (B-4), so rledger does not.
    (
        "units through price",
        "Assets:Cash",
        "-3223.687500000000000000000000",
        None,
        Some("0.2666666666666666666666666667"),
        "-859.6500000000000000000000001",
    ),
    // Units solved through a per-unit cost, the same division. beancount: the
    // same units and weight, and no error.
    (
        "units through cost",
        "Assets:Fund",
        "3223.687500000000000000000000",
        Some("0.2666666666666666666666666667"),
        None,
        "859.6500000000000000000000001",
    ),
    (
        "units through cost",
        "Assets:Bank",
        "-859.65",
        None,
        None,
        "-859.65",
    ),
    // AVERAGE booking divides the pool's cost by its units, `32.00 / 3`.
    // beancount 3.2.3 refuses the sale (`AVERAGE method is not supported`,
    // §20), so it has no number here; Python's 28-digit division gives
    // 10.66666666666666666666666667, and 2 × that 21.33333333333333333333333334.
    // rledger keeps a 29-digit per-unit cost and, beside it, each sale's
    // total; the second sale's total is the pool's remainder, so the two
    // sales' weights add up to the 32.00 the pool cost.
    (
        "average sell",
        "Assets:Avg",
        "-1",
        Some("10.666666666666666666666666667 / total 10.66666666666666666666666667"),
        None,
        "-10.66666666666666666666666667",
    ),
    ("average sell", "Income:Gains", "-1.33", None, None, "-1.33"),
    (
        "average sell rest",
        "Assets:Avg",
        "-2",
        Some("10.666666666666666666666666667 / total 21.33333333333333333333333333"),
        None,
        "-21.33333333333333333333333333",
    ),
    (
        "average sell rest",
        "Income:Gains",
        "-2.67",
        None,
        None,
        "-2.67",
    ),
];

fn write_ledger() -> tempfile::NamedTempFile {
    let mut f = tempfile::Builder::new()
        .prefix("exact-quotient-digits-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(LEDGER.as_bytes()).expect("write ledger");
    f
}

fn transaction<'a>(ledger: &'a Ledger, narration: &str) -> &'a Transaction {
    ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            Directive::Transaction(t) if t.narration.as_str() == narration => Some(t),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no transaction {narration:?}"))
}

fn cost_string(number: &CostNumber) -> String {
    match number {
        CostNumber::PerUnit { value } => value.to_string(),
        CostNumber::PerUnitFromTotal(b) => format!("{} / total {}", b.per_unit, b.total),
        CostNumber::Total { .. } | CostNumber::Compound { .. } => {
            panic!("cost left unbooked: {number:?}")
        }
    }
}

/// The booked value of every posting in [`BOOKED`], every digit.
#[test]
fn test_booked_quotients_keep_every_digit() {
    let file = write_ledger();
    let ledger = load(file.path(), &LoadOptions::default()).expect("the ledger loads");
    // These interpolations balance here; beancount refuses the first two and
    // the units solved through a price (above).
    let errors: Vec<String> = ledger.errors.iter().map(|e| format!("{e:?}")).collect();
    assert!(errors.is_empty(), "{errors:#?}");

    for &(narration, account, units, cost, price, weight) in BOOKED {
        let posting = transaction(&ledger, narration)
            .postings
            .iter()
            .find(|p| p.account.as_str() == account)
            .unwrap_or_else(|| panic!("{narration}: no {account} posting"));
        let got = (
            posting.amount().map(|a| a.number.to_string()),
            posting
                .cost
                .as_deref()
                .and_then(|c| c.number.as_ref())
                .map(cost_string),
            posting
                .price
                .as_deref()
                .and_then(|p| p.amount.as_ref())
                .and_then(|a| a.as_amount())
                .map(|a| a.number.to_string()),
            rustledger_booking::posting_weight(posting).map(|w| w.number.to_string()),
        );
        let want = (
            Some(units.to_string()),
            cost.map(str::to_string),
            price.map(str::to_string),
            Some(weight.to_string()),
        );
        assert_eq!(
            got, want,
            "{narration} / {account}: (units, cost, price, weight)"
        );
    }
}

fn rledger_query(bin: &Path, file: &Path, bql: &str) -> String {
    let out = Command::new(bin)
        .args(["query", "--no-cache", "-f", "csv"])
        .arg(file)
        .arg(bql)
        .output()
        .expect("run rledger query");
    assert!(
        out.status.success(),
        "rledger query failed: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// What `rledger query` shows of the same postings: `str()` of each column
/// prints the value whole, as the library holds it (the cost column shows
/// only the per-unit cost, never the kept total).
#[test]
fn test_query_prints_every_digit_of_the_quotients() {
    let file = write_ledger();
    let got = rledger_query(
        &common::rledger_binary(),
        file.path(),
        "SELECT narration, account, str(number), str(cost_number), \
         str(number(price)), str(number(weight)) \
         WHERE cost_number IS NOT NULL OR price IS NOT NULL OR narration ~ 'interpolated'",
    );
    assert_eq!(
        got,
        "narration,account,str(number),str(cost_number),str(number(price)),str(number(weight))\n\
         interpolated price,Assets:X,3,,3.3333333333333333333333333333,10.000000000000000000000000000\n\
         interpolated price,Assets:Bank,-10,,,-10\n\
         interpolated cost,Assets:Stock,3,3.333333333333333333333333333,,10\n\
         interpolated cost,Assets:Bank,-10,,,-10\n\
         total price,Assets:X,3,,333.3333333333333333333333333,999.9999999999999999999999999\n\
         total cost,Assets:Stock,3,333.3333333333333333333333333,,1000.00\n\
         compound cost,Assets:Stock,17.125,286.2005839416058394160583942,,4901.18500\n\
         total-cost lot sold whole,Assets:Stock,-3,333.3333333333333333333333333,400.00,-1000.00\n\
         units through price,Assets:Stock,11,78.15,,859.65\n\
         units through price,Assets:Cash,-3223.687500000000000000000000,,0.2666666666666666666666666667,-859.6500000000000000000000001\n\
         units through cost,Assets:Fund,3223.687500000000000000000000,0.2666666666666666666666666667,,859.6500000000000000000000001\n\
         average buy 1,Assets:Avg,1,10.00,,10.00\n\
         average buy 2,Assets:Avg,2,11.00,,22.00\n\
         average sell,Assets:Avg,-1,10.666666666666666666666666667,,-10.66666666666666666666666667\n\
         average sell rest,Assets:Avg,-2,10.666666666666666666666666667,,-21.33333333333333333333333333\n"
    );
}

/// `PRINT` renders the booked transactions with every digit of the quotients
/// and the elided legs rledger interpolated exactly (beancount books those
/// three legs at `-999.9999999999999999999999999 USD` twice and
/// `-4901.185000000000000000000001 USD`). A lot whose per-unit cost times its
/// units is not its total prints as the total, the form that reads back as
/// the same lot (#3462); beancount prints the rounded per-unit cost
/// (`{333.3333333333333333333333333 USD, 2024-01-05}`).
#[test]
fn test_print_renders_every_digit_of_the_quotients() {
    let file = write_ledger();
    let got = rledger_query(
        &common::rledger_binary(),
        file.path(),
        "PRINT FROM date >= 2024-01-02 AND date <= 2024-01-06",
    );
    let lines: Vec<&str> = got
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("Assets:"))
        .collect();
    assert_eq!(
        lines,
        [
            "Assets:X       3 X @ 3.3333333333333333333333333333 USD",
            "Assets:Bank  -10 USD",
            "Assets:Stock    3 Y {{10 USD, 2024-01-03}}",
            "Assets:Bank   -10 USD",
            "Assets:X            3 HOOL @ 333.3333333333333333333333333 USD",
            "Assets:Bank  -1000.00 USD",
            "Assets:Stock         3 Z {{1000.00 USD, 2024-01-05}}",
            "Assets:Bank   -1000.00 USD",
            "Assets:Stock       17.125 ACME {{4901.18500 USD, 2024-01-06}}",
            "Assets:Bank   -4901.18500 USD",
        ]
    );
}
