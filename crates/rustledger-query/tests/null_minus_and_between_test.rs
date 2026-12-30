//! A unary minus and `BETWEEN` over a NULL operand are NULL, as in beanquery
//! 0.2.0, on every evaluation path: postings, a system table, an aggregate
//! and `HAVING` over each.

use rust_decimal::Decimal;
use rust_decimal_macros::dec;
use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

/// The cash postings have no cost, so `cost_number` is NULL on them.
const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Assets:Inv
2024-01-02 * "Buy"
  Assets:Inv      5 HOOL {100 USD}
  Assets:Cash  -500 USD
2024-01-03 * "Buy"
  Assets:Inv      5 HOOL {150 USD}
  Assets:Cash  -750 USD
"#;

fn run(ledger: &str, bql: &str) -> Vec<Vec<Value>> {
    let parsed = rustledger_parser::parse(ledger);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let directives: Vec<Directive> = parsed.directives.iter().map(|d| (**d).clone()).collect();
    let mut executor = Executor::new(&directives);
    executor
        .execute(&parse(bql).unwrap_or_else(|e| panic!("{bql:?}: {e}")))
        .unwrap_or_else(|e| panic!("{bql:?}: {e}"))
        .rows
}

const fn n(number: Decimal) -> Value {
    Value::Number(number)
}

const SOURCES: [&str; 2] = ["", "FROM #postings"];

#[test]
fn minus_null_is_null() {
    for from in SOURCES {
        assert_eq!(
            run(
                LEDGER,
                &format!("SELECT -cost_number {from} ORDER BY date, account")
            ),
            vec![
                vec![Value::Null],
                vec![n(dec!(-100))],
                vec![Value::Null],
                vec![n(dec!(-150))],
            ],
            "{from:?}"
        );
        assert_eq!(
            run(
                LEDGER,
                &format!(
                    "SELECT account, -max(cost_number) {from} GROUP BY account ORDER BY account"
                )
            ),
            vec![
                vec![Value::String("Assets:Cash".into()), Value::Null],
                vec![Value::String("Assets:Inv".into()), n(dec!(-150))],
            ],
            "{from:?}"
        );
        assert_eq!(
            run(
                LEDGER,
                &format!("SELECT account {from} GROUP BY account HAVING -max(cost_number) < 0")
            ),
            vec![vec![Value::String("Assets:Inv".into())]],
            "{from:?}"
        );
    }
}

#[test]
fn between_with_a_null_operand_is_null() {
    for from in SOURCES {
        assert_eq!(
            run(
                LEDGER,
                &format!("SELECT number {from} WHERE cost_number BETWEEN 90 AND 120")
            ),
            vec![vec![n(dec!(5))]],
            "{from:?}"
        );
        // A NULL written as a bound is refused, as bean-query refuses it
        // (`int BETWEEN NULL AND int`, #3507); a NULL value is NULL above.
        let query = parse(&format!("SELECT DISTINCT 1 BETWEEN NULL AND 2 {from}")).expect("parses");
        assert_eq!(
            Executor::new(&[])
                .execute(&query)
                .map(|_| ())
                .map_err(|e| e.to_string()),
            Err("operator \"int BETWEEN NULL AND int\" not supported".to_string()),
            "{from:?}"
        );
        assert_eq!(
            run(
                LEDGER,
                &format!(
                    "SELECT account, max(cost_number) BETWEEN 1 AND 200 {from} \
                     GROUP BY account ORDER BY account"
                )
            ),
            vec![
                vec![Value::String("Assets:Cash".into()), Value::Null],
                vec![Value::String("Assets:Inv".into()), Value::Boolean(true)],
            ],
            "{from:?}"
        );
        assert_eq!(
            run(
                LEDGER,
                &format!(
                    "SELECT account {from} GROUP BY account \
                     HAVING max(cost_number) BETWEEN 1 AND 200"
                )
            ),
            vec![vec![Value::String("Assets:Inv".into())]],
            "{from:?}"
        );
    }
}

/// A value that cannot be compared is still refused.
#[test]
fn a_mismatched_type_is_still_an_error() {
    let parsed = rustledger_parser::parse(LEDGER);
    let directives: Vec<Directive> = parsed.directives.iter().map(|d| (**d).clone()).collect();
    for bql in ["SELECT -account", "SELECT 1 WHERE date BETWEEN 1 AND 2"] {
        let query = parse(bql).expect("parses");
        assert!(Executor::new(&directives).execute(&query).is_err(), "{bql}");
    }
}
