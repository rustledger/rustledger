//! A number with more significant digits than rledger's decimal type holds
//! (about 28) is reported at the number, as rledger's own error, wherever it
//! stands (P10 in `docs/reference/compatibility.md`). beancount 3.2.3 reads
//! every input below with no syntax error: its decimals are arbitrary
//! precision.
//!
//! It used to be reported in an amount and an `@` price only. In a cost spec
//! (`{N USD}`, `{{N USD}}`) the number was dropped with no parse error, and
//! booking then reported a failed interpolation; on a `price` or `balance`
//! line the directive was dropped with a generic `unexpected input` over the
//! line; in a balance tolerance, a metadata, `custom` or `pushmeta` value the
//! number was dropped with no error at all.
//!
//! Each error carries [`NumberError::BeyondPrecision`], which is what the
//! error oracle's `decimal-precision` overlay matches, never the wording.

use rustledger_core::Directive;
use rustledger_parser::{NumberError, ParseErrorKind, parse};

/// 31 significant digits.
const N: &str = "1234567890123456789012345678901";

const OPENS: &str = "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n";

/// 32 decimal places: a non-zero amount `rust_decimal` would round to zero
/// (#3229). beancount reads it as `1E-32`.
const TINY: &str = "0.00000000000000000000000000000001";

/// 32 significant digits, 31 of them decimal places: `rust_decimal` rounds
/// it to `1.000000000000000000000000000`, not zero, so it loads rounded with
/// no error (#3229).
const LONG_FRACTION: &str = "1.0000000000000000000000000000001";

/// The one error `src` gives: at `n`, the P10 message for `what`.
fn assert_one_error_at_the_number(label: &str, src: &str, n: &str, what: &str) {
    let result = parse(src);
    assert_eq!(result.errors.len(), 1, "{label}: {:?}", result.errors);
    let e = &result.errors[0];
    assert_eq!(
        e.number_error,
        Some(NumberError::BeyondPrecision),
        "{label}: {e:?}"
    );
    assert_eq!(&src[e.span.start()..e.span.end()], n, "{label}: {e:?}");
    assert_eq!(
        e.kind,
        ParseErrorKind::SyntaxError(format!(
            "invalid number in {what} (likely exceeds 28-digit Decimal precision)"
        )),
        "{label}"
    );
}

/// The integer half (`N`) was always reported; a fraction that rounds a
/// non-zero number to zero (`TINY`) was not, so `1E-32 USD` loaded as zero
/// (#3229). Both are reported now, the same way, in every context.
#[test]
fn test_parse_reports_a_number_beyond_precision_in_every_context() {
    for n in [N, TINY] {
        assert_every_context_reports(n);
    }
}

fn assert_every_context_reports(n: &str) {
    let txn =
        |posting: &str| format!("{OPENS}2024-01-02 * \"t\"\n  Assets:A  {posting}\n  Assets:B\n");
    let cases: Vec<(&str, String, &str)> = vec![
        // These two were reported before, with this wording.
        ("amount", txn(&format!("{n} USD")), "amount"),
        ("unit price", txn(&format!("1 HOOL @ {n} USD")), "amount"),
        ("total price", txn(&format!("1 HOOL @@ {n} USD")), "amount"),
        (
            "expression in an amount",
            txn(&format!("1+{n} USD")),
            "amount",
        ),
        ("per-unit cost", txn(&format!("1 HOOL {{{n} USD}}")), "cost"),
        (
            "total cost",
            txn(&format!("1 HOOL {{{{{n} USD}}}}")),
            "cost",
        ),
        (
            "cost with a date",
            txn(&format!("1 HOOL {{{n} USD, 2024-01-01}}")),
            "cost",
        ),
        (
            "compound cost, per-unit side",
            txn(&format!("1 HOOL {{{n} # 1 USD}}")),
            "cost",
        ),
        (
            "compound cost, total side",
            txn(&format!("1 HOOL {{1 # {n} USD}}")),
            "cost",
        ),
        (
            "expression in a cost",
            txn(&format!("1 HOOL {{1+{n} USD}}")),
            "cost",
        ),
        (
            "price directive",
            format!("2024-01-01 price HOOL {n} USD\n"),
            "amount",
        ),
        (
            "negative price directive",
            format!("2024-01-01 price HOOL -{n} USD\n"),
            "amount",
        ),
        (
            "expression in a price directive",
            format!("2024-01-01 price HOOL 1+{n} USD\n"),
            "amount",
        ),
        (
            "balance",
            format!("{OPENS}2024-01-02 balance Assets:A {n} USD\n"),
            "amount",
        ),
        (
            "balance tolerance",
            format!("{OPENS}2024-01-02 balance Assets:A 1 ~ {n} USD\n"),
            "amount",
        ),
        (
            "directive metadata",
            format!("2024-01-01 open Assets:C\n  kk: {n}\n"),
            "metadata value",
        ),
        (
            "metadata amount",
            format!("2024-01-01 open Assets:C\n  kk: {n} USD\n"),
            "metadata value",
        ),
        (
            "expression in metadata",
            format!("2024-01-01 open Assets:C\n  kk: 1+{n}\n"),
            "metadata value",
        ),
        (
            "posting metadata",
            format!("{OPENS}2024-01-02 * \"t\"\n  Assets:A  1 USD\n    kk: {n}\n  Assets:B\n"),
            "metadata value",
        ),
        (
            "custom value",
            format!("2024-01-01 custom \"b\" {n} USD\n"),
            "custom value",
        ),
        (
            "expression in a custom value",
            format!("2024-01-01 custom \"b\" 1+{n}\n"),
            "custom value",
        ),
        (
            "pushmeta value",
            format!("pushmeta kk: {n}\n2024-01-01 open Assets:C\npopmeta kk:\n"),
            "pushmeta value",
        ),
    ];
    for (label, src, what) in &cases {
        assert_one_error_at_the_number(label, src, n, what);
    }
}

/// The cost of a posting whose cost number is beyond precision is unknown,
/// as before; the transaction is kept, and the error now says why.
#[test]
fn test_parse_keeps_a_cost_beyond_precision_unknown() {
    let src = format!("{OPENS}2024-01-02 * \"t\"\n  Assets:A  1 HOOL {{{N} USD}}\n  Assets:B\n");
    let result = parse(&src);
    let txn = result
        .directives
        .iter()
        .find_map(|d| match &d.value {
            Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .expect("the transaction is kept");
    let cost = txn.postings[0].cost.as_ref().expect("a cost spec");
    assert_eq!(cost.number, None, "{cost:?}");
}

/// 28 digits fit, so nothing is reported, wherever the number stands.
#[test]
fn test_parse_accepts_28_digits_in_every_context() {
    let n = "1234567890123456789012345678";
    for src in [
        format!("{OPENS}2024-01-02 * \"t\"\n  Assets:A  1 HOOL {{{n} USD}}\n  Assets:B\n"),
        format!("2024-01-01 price HOOL {n} USD\n"),
        format!("{OPENS}2024-01-02 balance Assets:A 1 ~ {n} USD\n"),
        format!("2024-01-01 open Assets:C\n  kk: {n}\n"),
        format!("2024-01-01 custom \"b\" {n} USD\n"),
    ] {
        let result = parse(&src);
        assert!(result.errors.is_empty(), "{src:?}: {:?}", result.errors);
    }
}

/// An expression with no value for another reason keeps its own error and
/// discriminator.
#[test]
fn test_parse_marks_an_unevaluable_expression() {
    for src in [
        format!("{OPENS}2024-01-02 * \"t\"\n  Assets:A  1/0 USD\n  Assets:B\n"),
        "2024-01-01 open Assets:C\n  kk: 1/0\n".to_string(),
        "2024-01-01 custom \"b\" 1/0\n".to_string(),
        "pushmeta kk: 1/0\n2024-01-01 open Assets:C\npopmeta kk:\n".to_string(),
    ] {
        let result = parse(&src);
        assert_eq!(result.errors.len(), 1, "{src:?}: {:?}", result.errors);
        let e = &result.errors[0];
        assert_eq!(
            e.number_error,
            Some(NumberError::UnevaluableExpression),
            "{src:?}: {e:?}"
        );
        assert!(
            e.to_string().contains("invalid arithmetic expression in "),
            "{e}"
        );
    }
}

/// On a line beancount reports an error on (here its `Invalid token: '$'`),
/// that error is the line's: the number's does not take its place.
#[test]
fn test_parse_reports_beancounts_error_on_a_line_it_reports() {
    let src = format!("{OPENS}2024-01-02 * \"t\"\n  Assets:A  {N} USD $\n  Assets:B\n");
    let result = parse(&src);
    assert_eq!(result.errors.len(), 1, "{:?}", result.errors);
    assert_eq!(
        result.errors[0].kind,
        ParseErrorKind::SyntaxError("unexpected input: invalid token '$'".to_string())
    );
}

/// #3229 refuses only a non-zero number that would round to zero. 28
/// decimal places fit exactly; zeros past the 28th change nothing (`1` with
/// 30 zero places is `1`, and zero written with 30 places is zero); a number
/// the general path reads (thousands separators) is held to the same rule as
/// a plain one. A long fraction that stays non-zero loads rounded to fit, as
/// before, with no error: `LONG_FRACTION`, a float repr
/// (`beancount-boilerplate-cn`'s prices), and a 29-place number whose
/// rounding keeps a digit.
#[test]
fn test_parse_accepts_a_fraction_that_fits_or_stays_non_zero() {
    for (n, expected) in [
        (
            "0.0000000000000000000000000001",
            "0.0000000000000000000000000001",
        ),
        ("1.000000000000000000000000000000", "1"),
        ("0.000000000000000000000000000000", "0"),
        (LONG_FRACTION, "1"),
        (
            "0.9990799999999999680966311643715016543865203857421875",
            "0.9990799999999999680966311644",
        ),
        (
            "0.00000000000000000000000000015",
            "0.0000000000000000000000000002",
        ),
        (
            "1,234,567,890.123456789012345678",
            "1234567890.123456789012345678",
        ),
    ] {
        let src = format!("{OPENS}2024-01-02 * \"t\"\n  Assets:A  {n} USD\n  Assets:B\n");
        let result = parse(&src);
        assert!(result.errors.is_empty(), "{n}: {:?}", result.errors);
        let number = result
            .directives
            .iter()
            .find_map(|d| match &d.value {
                Directive::Transaction(t) => t.postings[0].amount().map(|a| a.number),
                _ => None,
            })
            .expect("the posting's amount");
        assert_eq!(number.normalize().to_string(), expected, "{n}");
    }
}

/// A non-zero amount is never loaded as zero (#3229): `1E-32 USD` used to
/// load as `0E-28 USD`. The posting keeps no amount and the error says why;
/// the number is not replaced by a rounded one.
///
/// The negative posting is the sign case. Rounding cannot flip a sign (the
/// `NUMBER` token is unsigned and its magnitude never rounds below zero), so
/// the only wrong sign it could produce is a negative zero, and that is the
/// same become-zero error, at the number.
#[test]
fn test_parse_does_not_load_a_tiny_amount_as_zero() {
    let src =
        format!("{OPENS}2024-01-02 * \"t\"\n  Assets:A  {TINY} USD\n  Assets:B -{TINY} USD\n");
    let result = parse(&src);
    assert_eq!(result.errors.len(), 2, "{:?}", result.errors);
    for e in &result.errors {
        assert_eq!(e.number_error, Some(NumberError::BeyondPrecision), "{e:?}");
        assert_eq!(&src[e.span.start()..e.span.end()], TINY, "{e:?}");
    }
    for d in &result.directives {
        if let Directive::Transaction(t) = &d.value {
            for p in &t.postings {
                assert!(
                    p.amount().is_none_or(|a| !a.number.is_zero()),
                    "a zero amount was loaded: {p:?}"
                );
            }
        }
    }
}
