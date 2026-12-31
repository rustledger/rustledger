//! A `custom` directive whose values put a negative number or amount straight
//! after a number prints so that it reads back as the same values.
//!
//! beancount's grammar reads a custom value list with `number_expr`, so a
//! `-` after a number continues an expression. beancount 3.2.3 parses:
//!
//! ```text
//!   custom "" 0 -1          ->  [-1]               (0 - 1, one value)
//!   custom "" 0 (-1)        ->  [0, -1]
//!   custom "" 0 -1 USD      ->  [-1 USD]           (one value)
//!   custom "" 0 (-1) USD    ->  [0, -1 USD]
//!   custom "" 1 USD -1      ->  [1 USD, -1]
//!   custom "" 1 USD (-1)    ->  [1 USD, -1]
//!   custom "" 1 USD -1 USD  ->  [1 USD, -1 USD]
//!   custom "" 0 0.00000000000000000000 -12,345,678.00 USD
//!                           ->  [0, -12345678.00000000000000000000 USD]
//! ```
//!
//! The printer used to write the values back separated by a blank only, so
//! the last line's `[0, -12345678.000… USD]` printed as
//! `0 -12345678.000… USD` and read back as one value.
//! `test_canonicalize_directives_on_generated_ledgers` found it.

use rust_decimal_macros::dec;
use rustledger_core::format::{FormatConfig, format_directives};
use rustledger_core::{Amount, Directive, MetaValue};
use rustledger_parser::format::canonicalize_directives;
use rustledger_parser::parse;

fn custom_values(src: &str) -> Vec<MetaValue> {
    let parsed = parse(src);
    assert!(parsed.errors.is_empty(), "{src:?}: {:?}", parsed.errors);
    assert_eq!(parsed.directives.len(), 1, "{src:?}");
    match &parsed.directives[0].value {
        Directive::Custom(c) => c.values.clone(),
        other => panic!("{src:?}: not a custom directive: {other:?}"),
    }
}

/// Each source line parses to the values beancount 3.2.3 reads from it,
/// prints as `printed` (through both the plain formatter and
/// `canonicalize_directives`), and the printed line parses back to the same
/// values.
#[test]
fn test_custom_negative_value_after_number_round_trips() {
    let usd = |n| MetaValue::Amount(Amount::new(n, "USD"));
    let cases: Vec<(&str, Vec<MetaValue>, &str)> = vec![
        // number, then negative number
        (
            "2000-01-01 custom \"\" 0 (-1)\n",
            vec![MetaValue::Number(dec!(0)), MetaValue::Number(dec!(-1))],
            "2000-01-01 custom \"\" 0 (-1)\n",
        ),
        // number, then negative amount
        (
            "2000-01-01 custom \"\" 0 (-1) USD\n",
            vec![MetaValue::Number(dec!(0)), usd(dec!(-1))],
            "2000-01-01 custom \"\" 0 (-1) USD\n",
        ),
        // the property's minimal input: `0.000… -12,345,678.00` is one value
        (
            "2000-01-01 custom \"\" 0 0.00000000000000000000 -12,345,678.00 USD\n",
            vec![
                MetaValue::Number(dec!(0)),
                usd(dec!(-12345678.00000000000000000000)),
            ],
            "2000-01-01 custom \"\" 0 (-12345678.00000000000000000000) USD\n",
        ),
        // amount, then negative number: the currency ends the expression
        (
            "2000-01-01 custom \"\" 1 USD -1\n",
            vec![usd(dec!(1)), MetaValue::Number(dec!(-1))],
            "2000-01-01 custom \"\" 1 USD -1\n",
        ),
        (
            "2000-01-01 custom \"\" 1 USD (-1)\n",
            vec![usd(dec!(1)), MetaValue::Number(dec!(-1))],
            "2000-01-01 custom \"\" 1 USD -1\n",
        ),
        // amount, then negative amount
        (
            "2000-01-01 custom \"\" 1 USD -1 USD\n",
            vec![usd(dec!(1)), usd(dec!(-1))],
            "2000-01-01 custom \"\" 1 USD -1 USD\n",
        ),
        // decimal number, then negative decimal number
        (
            "2000-01-01 custom \"\" 1.5 (-2.25) \"x\" -3\n",
            vec![
                MetaValue::Number(dec!(1.5)),
                MetaValue::Number(dec!(-2.25)),
                MetaValue::String("x".into()),
                MetaValue::Number(dec!(-3)),
            ],
            "2000-01-01 custom \"\" 1.5 (-2.25) \"x\" -3\n",
        ),
    ];
    let config = FormatConfig::default();
    for (src, values, printed) in cases {
        assert_eq!(custom_values(src), values, "parse of {src:?}");
        let parsed = parse(src);
        let directives: Vec<Directive> = parsed.directives.into_iter().map(|d| d.value).collect();
        let plain = format_directives(directives.iter(), &config);
        assert_eq!(plain, printed, "format_directives of {src:?}");
        let canonical = canonicalize_directives(directives.iter(), &config)
            .unwrap_or_else(|e| panic!("canonicalize {src:?}: {e:?}"));
        assert_eq!(canonical, printed, "canonicalize_directives of {src:?}");
        assert_eq!(custom_values(printed), values, "re-parse of {printed:?}");
    }
}

/// The unparenthesized forms really are one value, in rustledger as in
/// beancount 3.2.3, which is why the printer cannot write them.
#[test]
fn test_custom_negative_after_number_is_a_subtraction() {
    assert_eq!(
        custom_values("2000-01-01 custom \"\" 0 -1\n"),
        // A decimal, as beancount loads it (#3591).
        vec![MetaValue::Number(dec!(-1))]
    );
    assert_eq!(
        custom_values("2000-01-01 custom \"\" 0 -1 USD\n"),
        vec![MetaValue::Amount(Amount::new(dec!(-1), "USD"))]
    );
}
