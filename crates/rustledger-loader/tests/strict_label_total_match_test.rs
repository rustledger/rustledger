//! STRICT and `STRICT_WITH_SIZE` over lots that share cost and date and differ
//! only by label (#3267).
//!
//! Booking accepted a sale of the total of such lots, by STRICT's total-match
//! exception, and wrote one booked posting per lot. Replaying the booked
//! posting of the UNLABELED lot then failed: its spec has no label, a missing
//! label matches any label, so it matched the labelled lot as well and STRICT
//! called the two ambiguous (E4003). Beancount keys a position by its whole
//! cost, label included, so each of its booked postings names one position.
//!
//! Every expectation below is bean-check 3.2.3's, run as a black box on the
//! same ledger: its verdict and, when it accepts, the postings it books. The
//! rule it follows: positions are keyed by the whole cost (number, currency,
//! date, label), so lots identical in all four are ONE position. When more
//! than one position matches, STRICT accepts only a reduction of exactly
//! their total; `STRICT_WITH_SIZE` first takes the oldest position of exactly
//! the reduction's size, then falls back to the same total rule. Anything
//! else is ambiguous, a sale past the total included.

use rustledger_core::{Decimal, Directive};
use rustledger_loader::{LoadOptions, load};
use std::io::Write;
use std::str::FromStr;

const COST: &str = "194.0308 EUR";
const DATE: &str = "2020-09-07";

/// What a sale comes to: the booked `(units, label)` of each posting on
/// `Assets:B`, or the code of the error it is refused with.
type Outcome = Result<Vec<(Decimal, Option<String>)>, String>;

/// A ledger booked by `method` that buys `lots` (`(units, label, date)`, all
/// at [`COST`]) and then sells `-sell X {spec}`.
fn source(method: &str, lots: &[(u32, Option<&str>, &str)], sell: u32, spec: &str) -> String {
    let mut s = format!(
        "option \"booking_method\" \"{method}\"\n\
         2020-01-01 open Assets:B\n\
         2020-01-01 open Assets:Cash\n\
         2020-01-01 open Income:Gains\n"
    );
    for (units, label, date) in lots {
        let label = label.map_or(String::new(), |l| format!(", \"{l}\""));
        s += &format!(
            "2020-12-17 * \"buy\"\n  Assets:B  {units} X {{{COST}, {date}{label}}}\n  Assets:Cash\n"
        );
    }
    s += &format!(
        "2020-12-23 * \"sell\"\n  Assets:B  -{sell} X {spec}\n  Assets:Cash  0 EUR\n  Income:Gains\n"
    );
    s
}

fn outcome(source: &str) -> Outcome {
    let mut f = tempfile::Builder::new()
        .prefix("strict-label-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    let ledger = load(f.path(), &LoadOptions::default()).expect("the ledger loads");
    if let Some(e) = ledger.errors.first() {
        assert_eq!(ledger.errors.len(), 1, "one error: {:?}", ledger.errors);
        return Err(e.code.clone());
    }
    let mut booked = Vec::new();
    for d in &ledger.directives {
        if let Directive::Transaction(txn) = &d.value
            && txn.narration.as_str() == "sell"
        {
            for p in txn
                .postings
                .iter()
                .filter(|p| p.account.as_str() == "Assets:B")
            {
                let cost = p.cost.as_deref().expect("a booked sale is at cost");
                booked.push((
                    p.amount().expect("booked postings are complete").number,
                    cost.label.as_ref().map(ToString::to_string),
                ));
            }
        }
    }
    Ok(booked)
}

fn ok(postings: &[(i64, Option<&str>)]) -> Outcome {
    Ok(postings
        .iter()
        .map(|(n, l)| (Decimal::from(*n), l.map(str::to_string)))
        .collect())
}

fn err(code: &str) -> Outcome {
    Err(code.to_string())
}

const AMBIGUOUS: &str = "E4003";
const NOT_ENOUGH: &str = "E4002";

/// 45 unlabeled and 36 labelled, at the same cost and date.
const LABEL_ONLY: &[(u32, Option<&str>, &str)] = &[(45, None, DATE), (36, Some("lot79"), DATE)];
/// Two labels, no unlabeled lot.
const TWO_LABELS: &[(u32, Option<&str>, &str)] = &[(45, Some("a"), DATE), (36, Some("b"), DATE)];
/// Three lots: one unlabeled, two labelled.
const THREE: &[(u32, Option<&str>, &str)] = &[
    (10, None, DATE),
    (20, Some("a"), DATE),
    (30, Some("b"), DATE),
];
/// Two identical unlabeled lots (one position to beancount, of 30) beside a
/// labelled one.
const MIXED: &[(u32, Option<&str>, &str)] =
    &[(10, None, DATE), (20, None, DATE), (5, Some("x"), DATE)];

fn check(method: &str, lots: &[(u32, Option<&str>, &str)], sell: u32, spec: &str, want: &Outcome) {
    let source = source(method, lots, sell, spec);
    assert_eq!(
        &outcome(&source),
        want,
        "{method}, -{sell} X {spec}:\n{source}"
    );
}

/// The ledger the random-ledger generator found (#3258, seed 22), verbatim.
#[test]
fn test_strict_total_of_lots_differing_only_by_label_books() {
    let source = r#"option "booking_method" "STRICT"
2020-01-01 open Assets:Broker:Euro
2020-01-01 open Assets:Bank:Euro
2020-01-01 open Income:Gains
2020-12-17 * "buy"
  Assets:Broker:Euro  45 EUSTK {194.0308 EUR, 2020-09-07}
  Assets:Bank:Euro
2020-12-17 * "buy"
  Assets:Broker:Euro  36 EUSTK {194.0308 EUR, 2020-09-07, "lot79"}
  Assets:Bank:Euro
2020-12-23 * "Sell"
  Assets:Broker:Euro  -81 EUSTK {}
  Assets:Bank:Euro  17000 EUR
  Income:Gains
"#;
    let mut f = tempfile::Builder::new()
        .prefix("strict-label-repro-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    let ledger = load(f.path(), &LoadOptions::default()).expect("the ledger loads");
    let errors: Vec<_> = ledger.errors.iter().map(|e| &e.message).collect();
    assert!(
        errors.is_empty(),
        "beancount accepts this ledger: {errors:?}"
    );
    // And the sale really drained both lots, at the gain beancount books.
    let gain: Decimal = ledger
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Transaction(t) if t.narration.as_str() == "Sell" => Some(t),
            _ => None,
        })
        .flat_map(|t| t.postings.iter())
        .filter(|p| p.account.as_str() == "Income:Gains")
        .map(|p| p.amount().expect("interpolated").number)
        .sum();
    assert_eq!(gain, Decimal::from_str("-1283.5052").expect("decimal"));
}

#[test]
fn test_strict_label_only_lots_total_and_partial() {
    for method in ["STRICT", "STRICT_WITH_SIZE"] {
        let total = ok(&[(-45, None), (-36, Some("lot79"))]);
        check(method, LABEL_ONLY, 81, "{}", &total);
        // The total, however the spec narrows to both lots.
        check(method, LABEL_ONLY, 81, &format!("{{{COST}}}"), &total);
        check(method, LABEL_ONLY, 81, &format!("{{{DATE}}}"), &total);
        check(
            method,
            LABEL_ONLY,
            81,
            &format!("{{{COST}, {DATE}}}"),
            &total,
        );
        // Not the total: ambiguous, a sale past it included.
        for sell in [50, 20, 90] {
            check(method, LABEL_ONLY, sell, "{}", &err(AMBIGUOUS));
        }
        check(
            method,
            LABEL_ONLY,
            50,
            &format!("{{{COST}}}"),
            &err(AMBIGUOUS),
        );
        check(
            method,
            LABEL_ONLY,
            50,
            &format!("{{{DATE}}}"),
            &err(AMBIGUOUS),
        );
    }
}

/// A spec the user WRITES without a label still matches every label, so the
/// booked form of the unlabeled lot, written by hand, is ambiguous: the fix
/// is confined to replaying booked postings.
#[test]
fn test_strict_written_spec_without_label_stays_ambiguous() {
    for method in ["STRICT", "STRICT_WITH_SIZE"] {
        let full = format!("{{{COST}, {DATE}}}");
        // Of the size of one lot: STRICT_WITH_SIZE takes it, STRICT refuses.
        let want = if method == "STRICT" {
            err(AMBIGUOUS)
        } else {
            ok(&[(-45, None)])
        };
        check(method, LABEL_ONLY, 45, &full, &want);
    }
    // Sizes no lot has are ambiguous under both.
    check(
        "STRICT_WITH_SIZE",
        LABEL_ONLY,
        50,
        &format!("{{{COST}, {DATE}}}"),
        &err(AMBIGUOUS),
    );
}

#[test]
fn test_strict_label_only_lots_of_one_lots_size() {
    check("STRICT", LABEL_ONLY, 45, "{}", &err(AMBIGUOUS));
    check("STRICT", LABEL_ONLY, 36, "{}", &err(AMBIGUOUS));
    check(
        "STRICT_WITH_SIZE",
        LABEL_ONLY,
        45,
        "{}",
        &ok(&[(-45, None)]),
    );
    check(
        "STRICT_WITH_SIZE",
        LABEL_ONLY,
        36,
        "{}",
        &ok(&[(-36, Some("lot79"))]),
    );
}

#[test]
fn test_strict_two_labels_no_unlabeled_lot() {
    let total = ok(&[(-45, Some("a")), (-36, Some("b"))]);
    check("STRICT", TWO_LABELS, 81, "{}", &total);
    check("STRICT", TWO_LABELS, 45, "{}", &err(AMBIGUOUS));
    check("STRICT", TWO_LABELS, 50, "{}", &err(AMBIGUOUS));
    check("STRICT_WITH_SIZE", TWO_LABELS, 81, "{}", &total);
    check(
        "STRICT_WITH_SIZE",
        TWO_LABELS,
        45,
        "{}",
        &ok(&[(-45, Some("a"))]),
    );
    check("STRICT_WITH_SIZE", TWO_LABELS, 50, "{}", &err(AMBIGUOUS));
}

#[test]
fn test_strict_three_lots() {
    let total = ok(&[(-10, None), (-20, Some("a")), (-30, Some("b"))]);
    check("STRICT", THREE, 60, "{}", &total);
    for sell in [10, 20, 30, 40, 50] {
        check("STRICT", THREE, sell, "{}", &err(AMBIGUOUS));
    }
    check("STRICT_WITH_SIZE", THREE, 60, "{}", &total);
    check("STRICT_WITH_SIZE", THREE, 10, "{}", &ok(&[(-10, None)]));
    check(
        "STRICT_WITH_SIZE",
        THREE,
        20,
        "{}",
        &ok(&[(-20, Some("a"))]),
    );
    check(
        "STRICT_WITH_SIZE",
        THREE,
        30,
        "{}",
        &ok(&[(-30, Some("b"))]),
    );
    check("STRICT_WITH_SIZE", THREE, 40, "{}", &err(AMBIGUOUS));
    check("STRICT_WITH_SIZE", THREE, 50, "{}", &err(AMBIGUOUS));
}

/// Two identical unlabeled lots are one position of 30 to beancount, so 30
/// is a size that matches and 10 or 20 is not.
#[test]
fn test_strict_mixed_labelled_and_unlabeled_lots() {
    let total = ok(&[(-30, None), (-5, Some("x"))]);
    check("STRICT", MIXED, 35, "{}", &total);
    for sell in [30, 10, 20, 5, 25] {
        check("STRICT", MIXED, sell, "{}", &err(AMBIGUOUS));
    }
    check("STRICT_WITH_SIZE", MIXED, 35, "{}", &total);
    check("STRICT_WITH_SIZE", MIXED, 30, "{}", &ok(&[(-30, None)]));
    check("STRICT_WITH_SIZE", MIXED, 5, "{}", &ok(&[(-5, Some("x"))]));
    for sell in [10, 20, 25] {
        check("STRICT_WITH_SIZE", MIXED, sell, "{}", &err(AMBIGUOUS));
    }
}

#[test]
fn test_strict_reduction_naming_the_label() {
    for method in ["STRICT", "STRICT_WITH_SIZE"] {
        check(
            method,
            LABEL_ONLY,
            36,
            "{\"lot79\"}",
            &ok(&[(-36, Some("lot79"))]),
        );
        check(
            method,
            LABEL_ONLY,
            20,
            "{\"lot79\"}",
            &ok(&[(-20, Some("lot79"))]),
        );
        let full = format!("{{{COST}, {DATE}, \"lot79\"}}");
        check(method, LABEL_ONLY, 36, &full, &ok(&[(-36, Some("lot79"))]));
        // Past the labelled lot: not enough, never the unlabeled one too.
        check(method, LABEL_ONLY, 40, "{\"lot79\"}", &err(NOT_ENOUGH));
        check(method, LABEL_ONLY, 81, "{\"lot79\"}", &err(NOT_ENOUGH));
    }
}

/// The controls: lots that differ in date always booked.
#[test]
fn test_strict_lots_differing_in_date() {
    let lots: &[(u32, Option<&str>, &str)] = &[(45, None, DATE), (36, None, "2020-09-08")];
    let labelled: &[(u32, Option<&str>, &str)] = &[(45, None, DATE), (36, Some("l"), "2020-09-08")];
    for method in ["STRICT", "STRICT_WITH_SIZE"] {
        check(method, lots, 81, "{}", &ok(&[(-45, None), (-36, None)]));
        check(
            method,
            labelled,
            81,
            "{}",
            &ok(&[(-45, None), (-36, Some("l"))]),
        );
        check(method, lots, 50, "{}", &err(AMBIGUOUS));
    }
}
