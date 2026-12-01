//! `option "use_total_cost_lot_matching"` end to end (beancount#1055,
//! rustledger#3008): the loader reads the option, books with it, and the
//! balance check and a post-booking plugin see what it booked.
//!
//! The booking semantics are pinned in rustledger-booking's
//! `total_cost_lot_matching_test.rs`; these check the plumbing around them.

use rust_decimal_macros::dec;
use rustledger_core::Directive;
use rustledger_loader::{Ledger, LoadOptions, load};
use std::io::Write;

fn load_source(source: &str) -> Ledger {
    let mut f = tempfile::Builder::new()
        .prefix("total-cost-lot-matching-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    load(f.path(), &LoadOptions::default()).expect("the ledger loads")
}

/// `(code, message)` of every error the load reports.
fn errors(source: &str) -> Vec<(String, String)> {
    load_source(source)
        .errors
        .iter()
        .map(|e| (e.code.clone(), e.message.clone()))
        .collect()
}

fn codes(source: &str) -> Vec<String> {
    errors(source).into_iter().map(|(code, _)| code).collect()
}

const OPENS: &str = "\
2015-01-01 open Assets:Account1
2015-01-01 open Assets:Other
";

/// Upstream's dividend-reinvestment case: the sale states its basis to the
/// cent, which no lot is booked at.
const REINVESTED: &str = "
2015-10-01 * \"Dividend reinvestment\"
  Assets:Account1      1.234 HOOL {{123.45 USD}}
  Assets:Other       -123.45 USD

2015-10-02 * \"Sell one share\"
  Assets:Account1         -1 HOOL {{100.04 USD, 2015-10-01}}
  Assets:Other        100.04 USD
";

const ON: &str = "option \"use_total_cost_lot_matching\" \"TRUE\"\n";

#[test]
fn test_load_total_cost_lot_matching_books_a_rounded_total_when_set() {
    assert_eq!(
        codes(&format!("{ON}{OPENS}{REINVESTED}")),
        Vec::<String>::new()
    );
    // Off, or not set: exact matching, as before the option existed.
    for off in ["option \"use_total_cost_lot_matching\" \"FALSE\"\n", ""] {
        assert_eq!(
            codes(&format!("{off}{OPENS}{REINVESTED}")),
            ["E4001"],
            "{off:?}"
        );
    }
}

/// Two shares of a 3-share lot bought for 1000.00 USD, sold in one
/// transaction, each stated to the cent. At the lot's per-unit cost the sale
/// would leave 0.0067 USD, past the 0.005 the cash leg tolerates; it weighs
/// the totals as written, and balances.
#[test]
fn test_load_total_cost_lot_matching_balances_by_the_stated_totals() {
    let ledger = "
2015-06-25 * \"Buy\"
  Assets:Account1      3 HOOL {{1000.00 USD}}
  Assets:Other  -1000.00 USD

2015-10-02 * \"Sell two shares\"
  Assets:Account1     -1 HOOL {{333.33 USD}}
  Assets:Account1     -1 HOOL {{333.33 USD}}
  Assets:Other    666.66 USD
";
    assert_eq!(errors(&format!("{ON}{OPENS}{ledger}")), Vec::new());
}

/// A post-booking plugin that rebuilds a booked cost (`implicit_prices`
/// reads every posting's) accepts the stated-total sale: the lot's per-unit
/// cost beside the total as written is a pair it takes, not an invalid one.
#[test]
fn test_load_total_cost_lot_matching_survives_implicit_prices() {
    let sale_with_price = "
2015-10-01 * \"Dividend reinvestment\"
  Assets:Account1      1.234 HOOL {{123.45 USD}}
  Assets:Other       -123.45 USD

2015-10-02 * \"Sell one share\"
  Assets:Account1         -1 HOOL {{100.04 USD, 2015-10-01}} @ 110.00 USD
  Assets:Other        110.00 USD
  Income:Gains
";
    let source = format!(
        "{ON}plugin \"beancount.plugins.implicit_prices\"\n{OPENS}\
         2015-01-01 open Income:Gains\n{sale_with_price}"
    );
    let ledger = load_source(&source);
    let found: Vec<(String, String)> = ledger
        .errors
        .iter()
        .map(|e| (e.code.clone(), e.message.clone()))
        .collect();
    assert_eq!(found, Vec::new());
    let prices: Vec<String> = ledger
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Price(p) => Some(format!("{} {}", p.currency, p.amount)),
            _ => None,
        })
        .collect();
    assert!(
        prices.contains(&"HOOL 110.00 USD".to_string()),
        "{prices:?}"
    );
}

/// Set in an included file, it is ignored like every option that changes how
/// the ledger books (`booking_method` too, #2151), so a sub-ledger cannot
/// change its includer's lots: the sale still finds no lot.
#[test]
fn test_load_total_cost_lot_matching_from_an_include_is_ignored() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(dir.path().join("inc.beancount"), ON).expect("write include");
    let main = dir.path().join("main.beancount");
    std::fs::write(
        &main,
        format!("include \"inc.beancount\"\n{OPENS}{REINVESTED}"),
    )
    .expect("write main");
    let ledger = load(&main, &LoadOptions::default()).expect("loads");
    assert!(!ledger.options.use_total_cost_lot_matching);
    let found: Vec<&str> = ledger.errors.iter().map(|e| e.code.as_str()).collect();
    assert_eq!(found, ["E4001"]);
}

/// A plugin that MODIFIES the sale hands it back to be converted, booked cost
/// and all. With the option on, the stated-total pair is accepted there: no
/// "invariant violated", no discarded changes, and the plugin's rename lands.
/// (Without the option no such pair is ever booked, and the conversion keeps
/// the strict check: see rustledger-plugin's `stated_total_ingress_test.rs`.)
#[test]
fn test_load_total_cost_lot_matching_survives_a_modifying_plugin() {
    let source = format!(
        "{ON}plugin \"beancount_reds_plugins.capital_gains_classifier.gain_loss\" \"{{
  'Income.*:Capital-Gains': [':Capital-Gains', ':Capital-Gains:Gains', ':Capital-Gains:Losses']
}}\"
{OPENS}2015-01-01 open Income:Capital-Gains
2015-01-01 open Income:Capital-Gains:Gains
2015-01-01 open Income:Capital-Gains:Losses

2015-10-01 * \"Dividend reinvestment\"
  Assets:Account1      1.234 HOOL {{{{123.45 USD}}}}
  Assets:Other       -123.45 USD

2015-10-02 * \"Sell one share\"
  Assets:Account1         -1 HOOL {{{{100.04 USD, 2015-10-01}}}} @ 110.00 USD
  Assets:Other        110.00 USD
  Income:Capital-Gains
"
    );
    let ledger = load_source(&source);
    let found: Vec<(String, String)> = ledger
        .errors
        .iter()
        .map(|e| (e.code.clone(), e.message.clone()))
        .collect();
    assert_eq!(found, Vec::new());
    let renamed = ledger.directives.iter().any(|d| match &d.value {
        Directive::Transaction(t) => t
            .postings
            .iter()
            .any(|p| p.account.as_str() == "Income:Capital-Gains:Gains"),
        _ => false,
    });
    assert!(renamed, "the plugin's modification was kept");
}

// ===== Upstream's whole-ledger tests (the proposer's `tjm/total_cost`) =====

/// The booked transactions of a load, in order.
fn transactions(ledger: &Ledger) -> Vec<&rustledger_core::Transaction> {
    ledger
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .collect()
}

/// The `index`th posting of `txn` on `account`.
fn posting<'a>(
    txn: &'a rustledger_core::Transaction,
    account: &str,
    index: usize,
) -> &'a rustledger_core::Posting {
    txn.postings
        .iter()
        .filter(|p| p.account.as_str() == account)
        .nth(index)
        .unwrap_or_else(|| panic!("posting {index} on {account}"))
}

/// What a booked posting held at cost weighs, by the canonical weight.
fn cost_weight(p: &rustledger_core::Posting) -> rustledger_core::Decimal {
    let units = p.amount().expect("booked units").number;
    let number = p
        .cost
        .as_deref()
        .and_then(|c| c.number)
        .expect("a booked cost");
    rustledger_booking::cost_number_weight(units, &number).expect("in range")
}

/// A posting's units, as written or interpolated.
fn units(p: &rustledger_core::Posting) -> rustledger_core::Decimal {
    p.amount().expect("units").number
}

/// `test_total_cost_matching_tolerance_is_bounded_and_opt_in` (the proposer's
/// fifth test, #3008): two shares bought for `{{200.00 USD}}`, one sold. The
/// purchase and the sale each round by up to half a cent, so a sale stated a
/// whole cent from the lot's 100.00 still names it; two cents do not, nor
/// does a total stated to the tenth of a cent (`100.010`), nor any of it with
/// the option off.
#[test]
fn test_load_total_cost_lot_matching_tolerance_is_bounded_and_opt_in() {
    for (enabled, spec, accepted) in [
        ("TRUE", "{{100.01 USD, 2015-09-29}}", true),
        ("TRUE", "{{100.02 USD, 2015-09-29}}", false),
        ("TRUE", "{{100.010 USD, 2015-09-29}}", false),
        ("FALSE", "{{100.01 USD, 2015-09-29}}", false),
    ] {
        let source = format!(
            "option \"use_total_cost_lot_matching\" \"{enabled}\"

2015-01-01 open Assets:Stock HOOL
2015-01-01 open Assets:Cash USD

2015-09-29 * \"Purchase\"
  Assets:Stock  2 HOOL {{{{200.00 USD, 2015-09-29}}}}
  Assets:Cash  -200.00 USD

2015-10-14 * \"Sale\"
  Assets:Stock  -1 HOOL {spec}
  Assets:Cash
"
        );
        let found = codes(&source);
        if accepted {
            assert_eq!(found, Vec::<String>::new(), "{enabled} {spec}");
        } else {
            // E4001: no lot matches, upstream's `ReductionError`.
            assert_eq!(found, ["E4001"], "{enabled} {spec}");
        }
    }
}

/// The proposer's two-lot example (#3008): with exact arithmetic and the
/// one-cent window, only the second lot matches the sale, and the sale books
/// against it. (Rounded to 28 digits first, the first lot would match too,
/// and only the closest-lot preference would set it aside.)
const TWO_LOTS: &str = "option \"use_total_cost_lot_matching\" \"TRUE\"
2013-01-01 open Assets:Stock HOOL
2013-01-01 open Assets:Cash USD
2013-01-01 open Income:Gains USD

2013-02-01 * \"Buy first lot\"
  Assets:Stock   0.1650 HOOL {{2.10 USD}}
  Assets:Cash   -2.10 USD

2013-02-01 * \"Buy second lot\"
  Assets:Stock   0.1485 HOOL {{1.88 USD}}
  Assets:Cash   -1.88 USD
";

#[test]
fn test_load_total_cost_lot_matching_exact_product_picks_the_second_lot() {
    let second = rustledger_core::py_div(dec!(1.88), dec!(0.1485)).expect("representable");
    let first = rustledger_core::py_div(dec!(2.10), dec!(0.1650)).expect("representable");

    // As written: the cash leg is interpolated.
    let source = format!(
        "{TWO_LOTS}
2015-07-27 * \"Sell\"
  Assets:Stock  -0.1485 HOOL {{{{1.88 USD, 2013-02-01}}}}
  Assets:Cash
"
    );
    let ledger = load_source(&source);
    assert_eq!(errors(&source), Vec::new());
    let txns = transactions(&ledger);
    let sale = txns.last().expect("the sale");
    let sold = posting(sale, "Assets:Stock", 0);
    let cost = sold.cost.as_deref().expect("booked");
    let number = cost.number.expect("a number");
    assert_eq!(number.per_unit(), Some(second), "the second lot");
    assert_eq!(number.total(), Some(dec!(1.88)));
    assert_eq!(
        cost.date,
        Some(rustledger_core::naive_date(2013, 2, 1).expect("date"))
    );
    assert_eq!(cost_weight(sold), dec!(-1.88));
    assert_eq!(units(posting(sale, "Assets:Cash", 0)), dec!(1.88));
    assert_ne!(number.per_unit(), Some(first));

    // Sold at a price, the gain is the proceeds less the 1.88 basis of the
    // second lot: 0.1485 × 15.00 = 2.2275, a gain of 0.3475 (booked as
    // -0.3475 USD of income). The first lot's 0.1485 shares would have cost
    // 1.89, and a gain of 0.3375: the cent the proposer describes.
    let priced = format!(
        "{TWO_LOTS}
2015-07-27 * \"Sell\"
  Assets:Stock  -0.1485 HOOL {{{{1.88 USD, 2013-02-01}}}} @ 15.00 USD
  Assets:Cash    2.2275 USD
  Income:Gains
"
    );
    let ledger = load_source(&priced);
    assert_eq!(errors(&priced), Vec::new());
    let txns = transactions(&ledger);
    let sale = txns.last().expect("the sale");
    let sold = posting(sale, "Assets:Stock", 0);
    assert_eq!(
        sold.cost
            .as_deref()
            .and_then(|c| c.number)
            .and_then(|n| n.per_unit()),
        Some(second)
    );
    assert_eq!(units(posting(sale, "Income:Gains", 0)), dec!(-0.3475));
}

/// `test_reduce__compound_cost_uses_full_total_for_weight`: `-2 HOOL {10 # 5
/// USD}` against a 12.50 USD lot weighs 25 USD, with the option on or off.
/// Upstream also books `number_total = 25` on the sale with the option on;
/// here a `{a # b}` with a non-zero `a` keeps no stated total, by design and
/// as the proposer agreed in #3008 (only a total-only spec states its
/// weight). The weight is the same 25 either way.
#[test]
fn test_load_total_cost_lot_matching_compound_cost_weighs_its_full_total() {
    for enabled in ["TRUE", "FALSE"] {
        let source = format!(
            "option \"use_total_cost_lot_matching\" \"{enabled}\"

2015-01-01 open Assets:Stock HOOL
2015-01-01 open Assets:Cash USD

2015-09-29 * \"Purchase\"
  Assets:Stock   3 HOOL {{12.50 USD}}
  Assets:Cash  -37.50 USD

2015-10-14 * \"Sale\"
  Assets:Stock  -2 HOOL {{10 # 5 USD}}
  Assets:Cash
"
        );
        let ledger = load_source(&source);
        assert_eq!(errors(&source), Vec::new(), "{enabled}");
        let txns = transactions(&ledger);
        let sale = txns.last().expect("the sale");
        let sold = posting(sale, "Assets:Stock", 0);
        assert_eq!(cost_weight(sold), dec!(-25), "{enabled}");
        assert_eq!(
            units(posting(sale, "Assets:Cash", 0)),
            dec!(25),
            "{enabled}"
        );
        let number = sold.cost.as_deref().and_then(|c| c.number);
        assert_eq!(number.and_then(|n| n.total()), None, "{enabled}");
    }
}

/// `test_total_cost_weight_is_opt_in_for_acquisition_and_reduction`: three
/// shares bought for `{{100.00 USD}}` and sold for `{{100.00 USD}}` weigh
/// 100.00 each way with the option on. Off, upstream weighs the 28-digit
/// per-unit cost, 99.99999999999999999999999999; rledger keeps a `{{T}}`
/// augmentation's total (#1026) and a sale that drains a lot weighs the lot's
/// whole total (#2425), so it weighs 100.00 off too. That is long-standing
/// default behavior, more exact than beancount's, and the option does not
/// change it.
#[test]
fn test_load_total_cost_lot_matching_weighs_the_stated_total_both_ways() {
    for enabled in ["TRUE", "FALSE"] {
        let source = format!(
            "option \"use_total_cost_lot_matching\" \"{enabled}\"
2013-01-01 open Assets:Stock HOOL
2013-01-01 open Assets:Cash USD

2015-09-29 * \"Purchase\"
  Assets:Stock   3 HOOL {{{{100.00 USD}}}}
  Assets:Cash  -100.00 USD

2015-10-14 * \"Sale\"
  Assets:Stock  -3 HOOL {{{{100.00 USD}}}}
  Assets:Cash   100.00 USD
"
        );
        let ledger = load_source(&source);
        assert_eq!(errors(&source), Vec::new(), "{enabled}");
        let txns = transactions(&ledger);
        let [buy, sell] = txns[..] else {
            panic!("two transactions")
        };
        assert_eq!(cost_weight(posting(buy, "Assets:Stock", 0)), dec!(100.00));
        assert_eq!(cost_weight(posting(sell, "Assets:Stock", 0)), dec!(-100.00));
    }
}

/// `test_total_cost_matching_rounds_exact_product_once`: three shares at
/// `0.3350000000000000000000000001` come to `1.0050000000000000000000000003`.
/// Upstream (half a unit, rounded once) matches 1.01 and not 1.00. With the
/// one-cent window of #3008 both are within a cent: the product is a hair
/// under half a cent from 1.01 and a hair over it from 1.00; 0.99, about a
/// cent and a half away, is not. Off, 1.01 is no lot's exact cost.
#[test]
fn test_load_total_cost_lot_matching_product_within_a_cent() {
    for (enabled, total, matches) in [
        ("TRUE", "1.01", true),
        ("TRUE", "1.00", true),
        ("TRUE", "0.99", false),
        ("FALSE", "1.01", false),
    ] {
        let source = format!(
            "option \"use_total_cost_lot_matching\" \"{enabled}\"
2013-01-01 open Assets:Stock HOOL
2013-01-01 open Assets:Cash USD

2015-09-29 * \"Purchase\"
  Assets:Stock  3 HOOL {{0.3350000000000000000000000001 USD}}
  Assets:Cash

2015-10-14 * \"Sale\"
  Assets:Stock -3 HOOL {{{{{total} USD}}}}
  Assets:Cash
"
        );
        let ledger = load_source(&source);
        let found: Vec<&str> = ledger.errors.iter().map(|e| e.code.as_str()).collect();
        if matches {
            assert_eq!(found, Vec::<&str>::new(), "{enabled} {total}");
            let txns = transactions(&ledger);
            let sale = txns.last().expect("the sale");
            let cash: rustledger_core::Decimal = total.parse().expect("a number");
            assert_eq!(units(posting(sale, "Assets:Cash", 0)), cash, "{total}");
        } else {
            assert_eq!(found, ["E4001"], "{enabled} {total}");
        }
    }
}
