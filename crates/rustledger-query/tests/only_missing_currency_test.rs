//! `only(currency, inventory)` is bean-query's
//! `Inventory.get_currency_units`: the currency's units summed from
//! `Decimal()`, so an inventory holding none of it gives `0 <currency>`.
//!
//! Expected values are bean-query's (beanquery 0.2.0 on beancount 3.2.3) on
//! the same ledger: `number(only('USD', sum(position)))` is `0` on all three
//! accounts, and `currency()` of it `USD`.

use std::path::Path;

use rust_decimal_macros::dec;
use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
use rustledger_query::{Executor, Value, parse};

/// Assets:A never holds USD; Assets:C's USD nets away to no position.
const LEDGER: &str = r#"2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-01 open Assets:C

2024-01-02 * "t"
  Assets:A  1.50 EUR
  Assets:B

2024-01-03 * "u"
  Assets:C  2.00 USD
  Assets:B  -2.00 USD

2024-01-04 * "v"
  Assets:C  -2.00 USD
  Assets:B  2.00 USD
"#;

fn rows(query: &str) -> Vec<Vec<Value>> {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", LEDGER);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new("main.beancount"))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    executor
        .execute(&parse(query).expect("parses"))
        .expect("runs")
        .rows
}

#[test]
fn test_only_missing_or_netted_currency_is_unscaled_zero() {
    let rows = rows(
        "SELECT account, only('USD', sum(position)), \
         number(only('USD', sum(position))), currency(only('USD', sum(position))) \
         GROUP BY account ORDER BY account",
    );
    assert_eq!(rows.len(), 3);
    for row in &rows {
        let Value::Amount(amount) = &row[1] else {
            panic!("{:?}: not an amount: {:?}", row[0], row[1]);
        };
        assert_eq!(amount.currency.as_ref(), "USD", "{:?}", row[0]);
        // `0`, not `0.00`: bean-query sums no position at all, from `Decimal()`.
        assert_eq!(amount.number.to_string(), "0", "{:?}", row[0]);
        assert_eq!(row[2], Value::Number(dec!(0)), "{:?}", row[0]);
        assert_eq!(row[3], Value::String("USD".to_string()), "{:?}", row[0]);
    }
}

/// A currency the inventory holds is its units as written.
#[test]
fn test_only_held_currency_is_its_units() {
    let rows = rows("SELECT only('EUR', sum(position)) WHERE account = 'Assets:B'");
    let Value::Amount(amount) = &rows[0][0] else {
        panic!("not an amount: {:?}", rows[0][0]);
    };
    assert_eq!(amount.number.to_string(), "-1.50");
    assert_eq!(amount.currency.as_ref(), "EUR");
}
