//! An arithmetic expression in a number position evaluates with Python
//! `decimal`'s SCALE, as beancount's grammar computes it: a sum or difference
//! keeps the larger operand scale and a product the summed scale, a zero
//! operand included.
//!
//! `rust_decimal`'s `+`, `-` and `*` return the other operand unchanged when
//! one is zero, so `1.10 + 0.000` read as `1.10` and `0.000 * 1.10` as `0`,
//! where beancount reads `1.100` and `0.00000`. The scale is what display
//! precision and the inferred tolerance are read from, so the two then
//! differed on the same ledger. Every expected value below is beancount
//! 3.2.3's for the same expression, in each of the five places a number
//! expression stands: a custom value, posting units, an `@` price, a cost and
//! the `price` and `balance` directives.

use rustledger_core::{CostNumber, Directive, MetaValue};
use rustledger_parser::parse;

/// The number each position of a small ledger holds when every number in it
/// is `expr`, as its `to_string()` (which shows the scale).
fn numbers_for(expr: &str) -> Vec<String> {
    let src = format!(
        "2000-01-01 custom \"\" {expr}\n\
         2000-01-01 * \"x\"\n  Assets:A  {expr} USD @ {expr} EUR\n  Assets:B  1 X {{{expr} USD}}\n\
         2000-01-01 price X {expr} USD\n\
         2000-01-01 balance Assets:A {expr} USD\n"
    );
    let parsed = parse(&src);
    assert!(parsed.errors.is_empty(), "{src:?}: {:?}", parsed.errors);
    let mut out = Vec::new();
    for d in &parsed.directives {
        match &d.value {
            Directive::Custom(c) => match &c.values[..] {
                [MetaValue::Number(n)] => out.push(n.to_string()),
                [MetaValue::Int(i)] => out.push(i.to_string()),
                other => panic!("{expr}: custom values {other:?}"),
            },
            Directive::Transaction(t) => {
                let units = t.postings[0].units.as_ref().and_then(|u| u.as_amount());
                out.push(units.expect("units").number.to_string());
                let price = t.postings[0].price.as_ref().and_then(|p| p.amount());
                out.push(price.expect("price").number.to_string());
                match t.postings[1].cost.as_ref().and_then(|c| c.number) {
                    Some(CostNumber::PerUnit { value }) => out.push(value.to_string()),
                    other => panic!("{expr}: cost {other:?}"),
                }
            }
            Directive::Price(p) => out.push(p.amount.number.to_string()),
            Directive::Balance(b) => out.push(b.amount.number.to_string()),
            other => panic!("{other:?}"),
        }
    }
    out
}

#[test]
fn test_arith_expr_keeps_python_scale() {
    for (expr, want) in [
        ("1.10 + 0.000", "1.100"),
        ("0.000 + 1.10", "1.100"),
        ("0 + 1.00", "1.00"),
        ("0.00 + 0.0", "0.00"),
        ("0.000 + 0", "0.000"),
        ("1 - 1.000", "0.000"),
        ("1.10 - 1.10", "0.00"),
        ("0.000 * 1.10", "0.00000"),
        ("1.10 * 0.000", "0.00000"),
        ("0 * 1.00", "0.00"),
        ("2 * 0.00 + 1", "1.00"),
        ("1.10 * 1.10", "1.2100"),
        (
            "12345678.00 + 0.00000000000000000000",
            "12345678.00000000000000000000",
        ),
        ("0.00 / 4", "0.00"),
        ("10 / 4", "2.5"),
        // Python negates a zero to a POSITIVE zero.
        ("-(0.00)", "0.00"),
        ("-0.00 * 2", "0.00"),
    ] {
        let got = numbers_for(expr);
        assert_eq!(got, vec![want; 6], "{expr}");
    }
}

/// A negated zero literal in a custom value is a positive zero: beancount
/// 3.2.3 reads `custom "" -0.00` as `Decimal('0.00')`, `-0.00 USD` as
/// `0.00 USD`.
#[test]
fn test_custom_negated_zero_is_unsigned() {
    let parsed = parse("2000-01-01 custom \"\" -0.00 \"x\" -0.00 USD\n");
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let Directive::Custom(c) = &parsed.directives[0].value else {
        panic!("not a custom directive");
    };
    let [
        MetaValue::Number(n),
        MetaValue::String(_),
        MetaValue::Amount(a),
    ] = &c.values[..]
    else {
        panic!("{:?}", c.values);
    };
    assert_eq!(n.to_string(), "0.00");
    assert_eq!(a.number.to_string(), "0.00");
}
