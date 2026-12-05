//! The loader lists its findings in the order `bean-check` (beancount 3.2.3)
//! lists them: pass by pass (booking, documents, the user's plugins, pad,
//! balance, then the validation passes), and within a pass in entry order
//! (#3231). Each expected list below is bean-check's order on the same
//! ledger, restricted to the findings both report.

#![cfg(all(feature = "validation", feature = "plugins"))]

use rustledger_loader::{LoadOptions, load};

/// `(code, line)` of every error, in the order the loader reports them.
fn codes_and_lines(source: &str) -> Vec<(String, usize)> {
    let dir = tempfile::tempdir().expect("tempdir");
    let ledger_path = dir.path().join("ledger.beancount");
    std::fs::write(&ledger_path, source).expect("write ledger");
    let ledger = load(&ledger_path, &LoadOptions::default()).expect("loads");
    ledger
        .errors
        .iter()
        .map(|e| (e.code.clone(), e.location.as_ref().map_or(0, |l| l.line)))
        .collect()
}

fn pairs(v: &[(&str, usize)]) -> Vec<(String, usize)> {
    v.iter().map(|(c, l)| ((*c).to_string(), *l)).collect()
}

/// The issue's ledger: beancount checks balances before it looks for
/// unknown accounts, whatever their dates.
#[test]
fn test_process_lists_a_failed_balance_before_an_earlier_unknown_account() {
    let source = "\
2024-01-01 open Assets:A
2024-01-03 * \"x\"
  Assets:A  1 USD
  Assets:Nope
2024-01-04 balance Assets:A  5 USD
";
    assert_eq!(
        codes_and_lines(source),
        pairs(&[("E2001", 5), ("E1001", 2)])
    );
}

/// Documents, balances, then open/close, active accounts, currency
/// constraints and transaction balances, each in entry order.
#[test]
fn test_process_lists_validation_passes_in_beancount_order() {
    let source = "\
option \"operating_currency\" \"USD\"
2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-01 open Assets:C  USD
2024-01-01 open Assets:A
2024-01-02 * \"unbalanced\"
  Assets:A  1 USD
  Assets:B  -2 USD
2024-01-03 * \"unknown1\"
  Assets:A  1 USD
  Assets:Nope
2024-01-03 * \"currency\"
  Assets:C  1 EUR
  Assets:A
2024-01-04 balance Assets:A  5 USD
2024-01-05 document Assets:A \"/nonexistent/doc.pdf\"
2024-01-06 note Assets:Nope2 \"n\"
2024-01-07 pad Assets:B Assets:Nope3
2024-01-08 * \"unknown2\"
  Assets:A  1 USD
  Assets:Nope4
2024-01-09 balance Assets:B  7 USD
2024-01-10 close Assets:A
2024-01-11 * \"after close\"
  Assets:A  1 USD
  Assets:B
2024-01-12 balance Assets:A  1 USD
2024-01-12 balance Assets:Zed  1 USD
";
    assert_eq!(
        codes_and_lines(source),
        pairs(&[
            ("E8001", 16),
            ("E2001", 15),
            ("E2001", 27),
            ("E2001", 28),
            ("E1002", 5),
            // rledger's own: `Assets:A` is closed holding a balance, which
            // beancount does not check. With the other open/close findings.
            ("E1004", 23),
            ("E1001", 9),
            ("E1001", 17),
            ("E1001", 18),
            ("E1001", 19),
            ("E1003", 24),
            ("E1001", 28),
            ("E5002", 12),
            ("E3001", 6),
        ])
    );
}

/// The user's plugins run after `ops.documents` and before `ops.pad` and
/// `ops.balance`; duplicate balances, then duplicate commodities, come last.
#[test]
fn test_process_lists_plugin_pad_and_duplicate_findings_in_beancount_order() {
    let source = "\
plugin \"beancount.plugins.leafonly\"
2024-01-01 open Assets:A
2024-01-01 open Assets:A:Sub
2024-01-01 open Assets:B
2024-01-01 open Equity:O
2024-01-02 * \"x\"
  Assets:A  1 USD
  Assets:B
2024-01-03 pad Assets:B Equity:O
2024-01-04 balance Assets:A  5 USD
2024-01-05 pad Assets:A:Sub Equity:O
2024-01-06 document Assets:A \"/nonexistent/doc.pdf\"
2024-01-07 balance Assets:B  -1 USD
2024-01-08 * \"y\"
  Assets:A  1 USD
  Assets:Nope
2024-01-09 commodity USD
2024-01-09 commodity USD
2024-01-10 balance Assets:B  -1 USD
2024-01-10 balance Assets:B  -2 USD
";
    assert_eq!(
        codes_and_lines(source),
        pairs(&[
            ("E8001", 12),
            ("PLUGIN", 2),
            ("E2003", 9),
            ("E2003", 11),
            ("E2001", 10),
            ("E2001", 20),
            ("E1001", 14),
            ("E2006", 20),
            ("E5004", 18),
        ])
    );
}

/// An ambiguous elision is a booking error to beancount, listed first;
/// a transaction that does not balance is its last pass. (E3004, a single
/// posting, is rledger's own and stays beside its E3001.)
#[test]
fn test_process_lists_booking_errors_first_and_unbalanced_last() {
    let source = "\
2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-01 open Assets:C
2024-01-02 * \"two elided\"
  Assets:A  1 USD
  Assets:B
  Assets:C
2024-01-03 * \"single\"
  Assets:A  1 USD
2024-01-04 * \"empty\"
2024-01-05 balance Assets:A  0 USD
2024-01-06 * \"bad\"
  Assets:Nope  1 USD
  Assets:A
2024-01-07 close Assets:A
";
    assert_eq!(
        codes_and_lines(source),
        pairs(&[
            ("E3002", 7),
            ("E2001", 11),
            ("E1001", 12),
            ("E3004", 8),
            ("E3001", 8),
        ])
    );
}

/// Within one transaction, its unknown accounts in account order, once each,
/// as bean-check lists them (it checks the sorted set of accounts the entry
/// references), whatever order the postings name them in.
#[test]
fn test_process_lists_a_transactions_unknown_accounts_in_account_order() {
    let source = "\
2024-01-01 open Assets:A
2024-01-02 *
  Liabilities:Nope  1 USD
  Assets:Nope  1 USD
  Liabilities:Nope  1 USD
  Assets:A
";
    let ledger_errors = codes_and_lines(source);
    assert_eq!(ledger_errors, pairs(&[("E1001", 2), ("E1001", 2)]));
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("ledger.beancount");
    std::fs::write(&path, source).expect("write");
    let ledger = load(&path, &LoadOptions::default()).expect("loads");
    let messages: Vec<&str> = ledger.errors.iter().map(|e| e.message.as_str()).collect();
    assert!(
        messages[0].contains("Assets:Nope") && messages[1].contains("Liabilities:Nope"),
        "{messages:?}"
    );
}

/// A `close` of an account that was never opened, or that is closed twice,
/// is beancount's open-and-close pass ("Unopened account … is being
/// closed", "Duplicate close directive"), listed in entry order with the
/// duplicate `open`s, ahead of the unknown accounts its active-accounts pass
/// finds. The same codes on a posting stay in that later pass. Before, a
/// `close`'s E1001 and E1003 were listed with the postings', after every
/// duplicate `open` (`parser-lima/examples_data_error-validation`).
#[test]
fn test_process_lists_a_closes_account_errors_in_the_open_close_pass() {
    let source = "\
2024-01-01 close Assets:Never
2024-01-02 open Assets:A
2024-01-02 open Assets:C
2024-01-03 * \"x\"
  Assets:C  1 USD
  Assets:Nope
2024-01-04 open Assets:A
2024-01-05 close Assets:A
2024-01-06 close Assets:A
2024-01-07 open Assets:B
2024-01-08 open Assets:B
2024-01-09 close Assets:Later
2024-01-10 open Assets:Later
2024-01-11 * \"y\"
  Assets:C  1 USD
  Assets:A
";
    assert_eq!(
        codes_and_lines(source),
        pairs(&[
            ("E1001", 1),
            ("E1002", 7),
            ("E1003", 9),
            ("E1002", 11),
            ("E1001", 12),
            ("E1001", 4),
            ("E1003", 14),
        ])
    );
}

/// A failed `balance` on an account that was never opened: bean-check's
/// balance pass reports its own "Invalid reference to unknown account" just
/// before the `Balance failed`, and its account check reports the same
/// reference again, in entry order with the other unknown accounts.
/// Deliberately reported once here (compatibility.md, V-5): the `E2001` with
/// the balances, then one `E1001` with the unknown accounts.
#[test]
fn test_process_reports_a_failed_balances_unknown_account_once() {
    let source = "\
2024-01-01 open Assets:A
2024-01-02 balance Assets:Nope  5 USD
2024-01-03 * \"x\"
  Assets:A  1 USD
  Assets:Nope2
";
    assert_eq!(
        codes_and_lines(source),
        pairs(&[("E2001", 2), ("E1001", 2), ("E1001", 3)])
    );
}
