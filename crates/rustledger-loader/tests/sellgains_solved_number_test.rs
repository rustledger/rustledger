//! `sellgains` allows a number booking solved its own rounding, as the
//! balance check does (#3427, after #3421 / #3423).
//!
//! `DYNE {135.6559 USD} @ 135.6559 USD` against `-1843 USD` books units of a
//! division that does not terminate; their priced value misses `1843` in its
//! last digit, and every amount is a whole number, so USD has no tolerance.
//! The balance check allows that rounding; `sellgains`, comparing the same
//! product with the same cash, reported it. Each verdict below was checked
//! with bean-check 3.2.3; where beancount's own 28-digit rounding decides
//! differently, the comment says so.

use proptest::prelude::*;
use rust_decimal::Decimal;
use rustledger_core::{Directive, Transaction};
use rustledger_loader::{Ledger, LoadOptions, VirtualFileSystem, load_with_fs};
use std::path::Path;

const SELLGAINS: &str = "plugin \"beancount.plugins.sellgains\"\n";

const OPENS: &str = "\
2020-01-01 open Assets:Stock
2020-01-01 open Assets:Lots \"FIFO\"
2020-01-01 open Assets:Cash
2020-01-01 open Assets:Eur
2020-01-01 open Income:Gains
";

fn load(source: &str) -> Ledger {
    let mut fs = VirtualFileSystem::new();
    fs.add_file("main.beancount", source.to_string());
    load_with_fs(
        Path::new("main.beancount"),
        &LoadOptions::default(),
        Box::new(fs),
    )
    .expect("the ledger loads")
}

fn errors(ledger: &Ledger) -> Vec<String> {
    ledger
        .errors
        .iter()
        .map(|e| format!("{}: {}", e.code, e.message))
        .collect()
}

/// The errors of `body` (after the opens) without plugins, which is the
/// balance check's verdict, and with `sellgains`.
fn verdicts(body: &str) -> (Vec<String>, Vec<String>) {
    let plain = load(&format!("{OPENS}{body}"));
    let judged = load(&format!("{SELLGAINS}{OPENS}{body}"));
    (errors(&plain), errors(&judged))
}

fn transaction<'l>(ledger: &'l Ledger, narration: &str) -> &'l Transaction {
    ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            Directive::Transaction(t) if t.narration.as_str() == narration => Some(t),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no transaction {narration:?}"))
}

/// The issue's ledger: no error, as in beancount, and the units it books
/// are beancount's to its 28 digits (`13.58584477343042211949498695`).
#[test]
fn test_sellgains_units_solved_through_the_cost_pass() {
    let body = "2021-03-20 * \"Cost only\"\n  \
                Assets:Stock  DYNE {135.6559 USD} @ 135.6559 USD\n  \
                Assets:Cash  -1843 USD\n";
    let ledger = load(&format!("{SELLGAINS}{OPENS}{body}"));
    assert_eq!(errors(&ledger), [] as [String; 0]);
    let stock = transaction(&ledger, "Cost only")
        .postings
        .iter()
        .find(|p| p.account.as_str() == "Assets:Stock")
        .and_then(|p| p.amount())
        .expect("units booked");
    assert_eq!(stock.currency.as_str(), "DYNE");
    assert_eq!(
        stock.number.round_sf(28),
        Some("13.58584477343042211949498695".parse::<Decimal>().unwrap())
    );
}

/// The shapes that broke, each judged by `sellgains` and by the balance
/// check (drift guard): where the priced value is the weight (price equal
/// to cost, no Income leg), `sellgains` reports exactly what the balance
/// check does; where the author wrote a price apart from the cost or
/// proceeds apart from the price, it reports exactly what it did before.
#[test]
fn test_sellgains_solved_number_shapes_agree_with_the_balance_check() {
    let cases: [(&str, &str, &[&str]); 7] = [
        (
            "units solved through the cost, a quotient that does not terminate",
            "2021-03-20 * \"x\"\n  Assets:Stock  DYNE {135.6559 USD} @ 135.6559 USD\n  \
             Assets:Cash  -1843 USD\n",
            &[],
        ),
        (
            // beancount reports this one: its 28-digit weight of the
            // proceeds is 9.999999999999999999999999999 USD, its own rounding
            // (deliberate: the number the author wrote is 10 USD).
            "proceeds solved through a price, a quotient that does not terminate",
            "2021-01-01 * \"buy\"\n  Assets:Stock  10 DYNE {7 USD}\n  Assets:Cash  -70 USD\n\
             2021-03-20 * \"x\"\n  Assets:Stock  -1 DYNE {7 USD} @ 7 USD\n  \
             Assets:Eur  EUR @ 3 USD\n",
            &[],
        ),
        (
            "the cost solved, `{}`",
            "2021-03-20 * \"x\"\n  Assets:Stock  10 DYNE {} @ 135.6559 USD\n  \
             Assets:Cash  -1356.559 USD\n",
            &[],
        ),
        (
            // #2657: the units of a sale elided, solved through the lot's
            // cost. (One whose units do not terminate is refused by booking,
            // E4004, a separate matter.)
            "an elided-units sale",
            "2021-01-01 * \"buy\"\n  Assets:Lots  100 DYNE {3 USD}\n  Assets:Cash  -300 USD\n\
             2021-03-20 * \"x\"\n  Assets:Lots  DYNE {3 USD} @ 3 USD\n  Assets:Cash  30 USD\n",
            &[],
        ),
        (
            // The balance check takes the cost; the typo in the proceeds is
            // what `sellgains` is for.
            "the cost solved, a typo in the proceeds",
            "2021-03-20 * \"x\"\n  Assets:Stock  10 DYNE {} @ 135 USD\n  \
             Assets:Cash  -1346 USD\n",
            &[
                "PLUGIN: Invalid price vs. proceeds/gains: (-1350 USD) vs. (-1346 USD); difference: (-4 USD)",
            ],
        ),
        (
            // Units solved to an exact 2 have no rounding to allow, however
            // coarse their last place.
            "units solved exactly, a price apart from the cost",
            "2021-03-20 * \"x\"\n  Assets:Stock  DYNE {5 USD} @ 6 USD\n  Assets:Cash  -10 USD\n",
            &[
                "PLUGIN: Invalid price vs. proceeds/gains: (-12 USD) vs. (-10 USD); difference: (-2 USD)",
            ],
        ),
        (
            // A price a digit apart from the cost, beside units that do not
            // terminate: far more than their rounding. The units are
            // beancount's 28-digit quotient (#3452), and the priced value is
            // their exact product; beancount rounds that product to 28 digits
            // and prints `-1843.001358584477343042211950 USD`.
            "units solved through the cost, a price a digit apart",
            "2021-03-20 * \"x\"\n  Assets:Stock  DYNE {135.6559 USD} @ 135.6560 USD\n  \
             Assets:Cash  -1843 USD\n",
            &[
                "PLUGIN: Invalid price vs. proceeds/gains: (-1843.0013585844773430422119497 USD) vs. (-1843 USD); difference: (-0.0013585844773430422119497 USD)",
            ],
        ),
    ];
    for (what, body, expected) in cases {
        let (balance, sellgains) = verdicts(body);
        assert_eq!(balance, [] as [String; 0], "{what}: the balance check");
        assert_eq!(sellgains, expected, "{what}: sellgains");
    }
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(64))]

    /// Drift guard: with the price equal to the cost and no Income leg, the
    /// priced value `sellgains` compares is the weight the balance check
    /// sums, so the two must agree on every ledger: units solved through
    /// `{c} @ c` against whole cash, or proceeds solved through `EUR @ q`
    /// beside a written lot. Agreeing means `sellgains` adds no error to
    /// what the balance check reports.
    #[test]
    fn prop_sellgains_agrees_with_the_balance_check_where_price_is_cost(
        cost_mantissa in 1i64..100_000_000,
        cost_scale in 0u32..8,
        cash in 1i64..10_000_000,
        rate in 2i64..100_000,
        units_solved in any::<bool>(),
    ) {
        let cost = Decimal::new(cost_mantissa, cost_scale);
        let body = if units_solved {
            format!(
                "2021-03-20 * \"x\"\n  Assets:Stock  DYNE {{{cost} USD}} @ {cost} USD\n  \
                 Assets:Cash  -{cash} USD\n"
            )
        } else {
            format!(
                "2021-01-01 * \"buy\"\n  Assets:Stock  1 DYNE {{{cost} USD}}\n  \
                 Assets:Cash  -{cost} USD\n\
                 2021-03-20 * \"x\"\n  Assets:Stock  -1 DYNE {{{cost} USD}} @ {cost} USD\n  \
                 Assets:Eur  EUR @ {rate} USD\n"
            )
        };
        let (balance, sellgains) = verdicts(&body);
        prop_assert_eq!(sellgains, balance, "{}", body);
    }
}
