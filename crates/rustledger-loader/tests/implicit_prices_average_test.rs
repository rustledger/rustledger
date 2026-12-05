//! `implicit_prices` over an `AVERAGE` account, end to end: booking writes a
//! sale from the pool at the pool's average, and the plugin must read that
//! posting as the sale it is, whether the account books `AVERAGE` by its
//! `open` or by `option "booking_method"`. It emitted the average as a price
//! on every sale written without `@`, which a `FIFO` sale never gets (found
//! by the random-ledger Python differential, scripts/random-ledger-diff.py).

use rust_decimal::Decimal;
use rust_decimal_macros::dec;
use rustledger_core::Directive;
use rustledger_loader::{LoadOptions, load};

/// `(date, commodity, number)` of every price the loaded ledger holds.
fn prices(source: &str) -> Vec<(String, String, Decimal)> {
    let dir = tempfile::TempDir::new().expect("create tempdir");
    let path = dir.path().join("ledger.beancount");
    std::fs::write(&path, source).expect("write fixture");
    let ledger = load(&path, &LoadOptions::default()).expect("the ledger loads");
    let errors: Vec<_> = ledger.errors.iter().map(|e| &e.message).collect();
    assert!(errors.is_empty(), "{errors:?}");
    ledger
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Price(p) => {
                Some((p.date.to_string(), p.currency.to_string(), p.amount.number))
            }
            _ => None,
        })
        .collect()
}

fn ledger(option: &str, method: &str, booking: &str) -> String {
    format!(
        r#"{option}
plugin "beancount.plugins.implicit_prices"

2020-01-01 open Assets:Cash USD
2020-01-01 open Assets:Broker X{booking}
2020-01-01 open Income:Gains USD

2020-01-02 * "buy at 100"
  Assets:Broker   10 X {{100 USD}}
  Assets:Cash

2020-01-03 * "buy at 110"
  Assets:Broker   10 X {{110 USD}}
  Assets:Cash

2020-01-04 * "sell five, no price ({method})"
  Assets:Broker   -5 X {{}}
  Assets:Cash    600 USD
  Income:Gains
"#
    )
}

fn purchases() -> Vec<(String, String, Decimal)> {
    vec![
        ("2020-01-02".into(), "X".into(), dec!(100)),
        ("2020-01-03".into(), "X".into(), dec!(110)),
    ]
}

#[test]
fn test_implicit_prices_average_sale_by_open_emits_no_price() {
    let source = ledger("", "AVERAGE", r#" "AVERAGE""#);
    assert_eq!(prices(&source), purchases());
}

#[test]
fn test_implicit_prices_average_sale_by_option_emits_no_price() {
    let source = ledger(r#"option "booking_method" "AVERAGE""#, "AVERAGE", "");
    assert_eq!(prices(&source), purchases());
}

/// The FIFO sale beside it, which never emitted one: the two agree.
#[test]
fn test_implicit_prices_fifo_sale_emits_no_price() {
    let source = ledger("", "FIFO", r#" "FIFO""#);
    assert_eq!(prices(&source), purchases());
}
