//! `option "use_total_cost_lot_matching"` end to end (beancount#1055,
//! rustledger#3008): the loader reads the option, books with it, and the
//! balance check and a post-booking plugin see what it booked.
//!
//! The booking semantics are pinned in rustledger-booking's
//! `total_cost_lot_matching_test.rs`; these check the plumbing around them.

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
