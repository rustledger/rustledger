//! Every input row is accounted for, exactly once (#3398).
//!
//! The built-in importers promise that each CSV data row and each OFX
//! `STMTTRN` ends up as exactly one of:
//!
//! - a directive, whose `sources` entry names the row, or
//! - one diagnostic whose code's status is skipped or rejected, at the row.
//!
//! The rows `skip_rows` skips are outside that range: the user asked for
//! them to be ignored, so they get no diagnostic and count as no data row.
//!
//! The properties generate statements whose rows each carry one known
//! outcome, and check the invariant, the code each row gets, and the
//! locators (CSV data row and physical line; OFX index and FITID). The
//! fixtures pin one example of every code the importers emit.

use proptest::prelude::*;
use rustledger_importer::csv_importer::CsvImporter;
use rustledger_importer::{
    ImportCode, ImportResult, ImportStatus, ImporterConfig, OfxImporter, RowCoverage, SourceRef,
};

// ============================================================================
// The invariant
// ============================================================================

/// Check that `result` accounts for every row in `rows` exactly once, and
/// that no directive or diagnostic names a row outside it. Returns, per
/// row, `Ok(directive index)` or `Err(code)`.
fn accounted(result: &ImportResult, rows: &[SourceRef]) -> Vec<Result<usize, ImportCode>> {
    assert_eq!(
        result.sources.len(),
        result.directives.len(),
        "sources must be parallel to directives"
    );
    assert_eq!(result.coverage, RowCoverage::Complete);
    let mut outcomes = Vec::new();
    for row in rows {
        let produced: Vec<usize> = result
            .sources
            .iter()
            .enumerate()
            .filter(|(_, s)| s.as_ref() == Some(row))
            .map(|(i, _)| i)
            .collect();
        let dropped: Vec<ImportCode> = result
            .diagnostics
            .iter()
            .filter(|d| d.status().is_row_dropped() && d.source.as_ref() == Some(row))
            .map(|d| d.code)
            .collect();
        assert_eq!(
            produced.len() + dropped.len(),
            1,
            "row {row:?} must produce one directive or have one skip/reject \
             diagnostic; directives {produced:?}, diagnostics {dropped:?}\n{result:#?}"
        );
        outcomes.push(produced.first().copied().ok_or_else(|| dropped[0]));
    }
    // Nothing names a row that is not a data row.
    for source in result.sources.iter().flatten() {
        assert!(rows.contains(source), "a directive names {source:?}");
    }
    for d in &result.diagnostics {
        if let Some(source) = &d.source {
            assert!(rows.contains(source), "{d:?} names a row that is not data");
        }
        // A warning about an imported row points at that row's directive.
        if d.status() == ImportStatus::Accepted {
            let index = d
                .directive
                .expect("an accepted-row warning names its directive");
            assert_eq!(result.sources[index], d.source, "{d:?}");
        } else {
            assert_eq!(d.directive, None, "{d:?}");
        }
    }
    outcomes
}

// ============================================================================
// CSV
// ============================================================================

/// What a generated CSV row is, and so what must become of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CsvRow {
    Valid,
    /// A narration in quotes spanning two physical lines (imported, its
    /// newline replaced by a space).
    Multiline,
    /// A narration with a control character, neutralized and imported.
    ControlText,
    BlankDate,
    ZeroAmount,
    BadDate,
    BadAmount,
    /// Too few cells.
    Ragged,
    BadCurrency,
    /// A blank currency cell: the configured currency when there is one,
    /// else nothing says what it is in.
    BlankCurrency,
}

fn csv_row() -> impl Strategy<Value = CsvRow> {
    prop_oneof![
        3 => Just(CsvRow::Valid),
        1 => Just(CsvRow::Multiline),
        1 => Just(CsvRow::ControlText),
        1 => Just(CsvRow::BlankDate),
        1 => Just(CsvRow::ZeroAmount),
        1 => Just(CsvRow::BadDate),
        1 => Just(CsvRow::BadAmount),
        1 => Just(CsvRow::Ragged),
        1 => Just(CsvRow::BadCurrency),
        1 => Just(CsvRow::BlankCurrency),
    ]
}

/// A generated CSV statement.
#[derive(Debug, Clone)]
struct CsvCase {
    skip_rows: usize,
    /// Each data row (after the skipped ones), whether a blank line comes
    /// before it, and whether its id repeats another row's.
    rows: Vec<(CsvRow, bool, bool)>,
    /// The importer's configured currency, if any.
    currency: bool,
}

fn csv_case() -> impl Strategy<Value = CsvCase> {
    (
        0usize..3,
        prop::collection::vec((csv_row(), any::<bool>(), prop::bool::weighted(0.2)), 0..25),
        any::<bool>(),
    )
        .prop_map(|(skip_rows, rows, currency)| CsvCase {
            skip_rows,
            rows,
            currency,
        })
}

/// The CSV text of `case`, and the locator of each data row (in order).
fn render_csv(case: &CsvCase) -> (String, Vec<SourceRef>) {
    let mut text = String::from("Date,Description,Amount,Currency,Id\n");
    let mut line = 2u32;
    // The skipped rows: well-formed or not, they are the user's to ignore.
    for i in 0..case.skip_rows {
        text.push_str(&format!("preamble {i},,,\n"));
        line += 1;
    }
    let mut sources = Vec::new();
    for (n, (kind, blank_before, repeat_id)) in case.rows.iter().enumerate() {
        if *blank_before {
            // An empty line is not a record: no row number, no outcome.
            text.push('\n');
            line += 1;
        }
        let row = u32::try_from(case.skip_rows + n + 1).unwrap();
        sources.push(SourceRef::row(row, Some(line)));
        let id = if *repeat_id {
            "dup".to_string()
        } else {
            format!("id{n}")
        };
        let (date, narration, amount, currency) = match kind {
            CsvRow::Valid => ("2024-01-15", "Coffee".to_string(), "-4.50", "USD"),
            CsvRow::Multiline => ("2024-01-16", "\"two\nlines\"".to_string(), "-1", "USD"),
            CsvRow::ControlText => ("2024-01-17", "bell\u{7}".to_string(), "-2", "EUR"),
            CsvRow::BlankDate => ("", "Total".to_string(), "-9", "USD"),
            CsvRow::ZeroAmount => ("2024-01-18", "Fee waived".to_string(), "0.00", "USD"),
            CsvRow::BadDate => ("15/01/2024", "Tea".to_string(), "-3", "USD"),
            CsvRow::BadAmount => ("2024-01-19", "Cake".to_string(), "n/a", "USD"),
            CsvRow::BadCurrency => ("2024-01-20", "Bus".to_string(), "-2", "US$"),
            CsvRow::BlankCurrency => ("2024-01-21", "Taxi".to_string(), "-7", ""),
            CsvRow::Ragged => {
                text.push_str("2024-01-22,Short\n");
                line += 1;
                continue;
            }
        };
        text.push_str(&format!("{date},{narration},{amount},{currency},{id}\n"));
        line += 1 + u32::try_from(narration.matches('\n').count()).unwrap();
    }
    (text, sources)
}

fn csv_config(case: &CsvCase) -> ImporterConfig {
    let mut builder = ImporterConfig::csv()
        .account("Assets:Bank")
        .date_column("Date")
        .narration_column("Description")
        .amount_column("Amount")
        .currency_column("Currency")
        .transaction_id_column("Id")
        .skip_rows(case.skip_rows);
    if case.currency {
        builder = builder.currency("USD");
    }
    builder.build().unwrap()
}

/// The code a CSV row of `kind` gets when it produces nothing, or `None`
/// when it produces a directive.
const fn expected_csv_drop(kind: CsvRow, currency: bool) -> Option<ImportCode> {
    match kind {
        CsvRow::Valid | CsvRow::Multiline | CsvRow::ControlText => None,
        CsvRow::BlankCurrency if currency => None,
        CsvRow::BlankCurrency => Some(ImportCode::NoCurrency),
        CsvRow::BlankDate => Some(ImportCode::BlankDate),
        CsvRow::ZeroAmount => Some(ImportCode::ZeroAmount),
        CsvRow::BadDate => Some(ImportCode::InvalidDate),
        CsvRow::BadAmount => Some(ImportCode::InvalidAmount),
        CsvRow::Ragged => Some(ImportCode::RowMalformed),
        CsvRow::BadCurrency => Some(ImportCode::InvalidCurrency),
    }
}

fn check_csv(case: &CsvCase) {
    let (text, rows) = render_csv(case);
    let result = CsvImporter
        .extract_string(&text, &csv_config(case))
        .expect("a well-configured import does not fail");
    let outcomes = accounted(&result, &rows);
    for ((kind, _, _), outcome) in case.rows.iter().zip(&outcomes) {
        match expected_csv_drop(*kind, case.currency) {
            Some(code) => assert_eq!(*outcome, Err(code), "{kind:?}\n{text}"),
            None => assert!(outcome.is_ok(), "{kind:?} -> {outcome:?}\n{text}"),
        }
    }
    // The control character's row was imported with exactly one warning.
    for ((kind, _, _), (row, outcome)) in case.rows.iter().zip(rows.iter().zip(&outcomes)) {
        let neutralized = result
            .diagnostics
            .iter()
            .filter(|d| d.code == ImportCode::TextNeutralized && d.source.as_ref() == Some(row))
            .count();
        // A newline inside a quoted cell is a control character too.
        let expected =
            usize::from(matches!(kind, CsvRow::ControlText | CsvRow::Multiline) && outcome.is_ok());
        assert_eq!(neutralized, expected, "{kind:?} at {row:?}");
    }
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(512))]

    /// Every CSV data row produced a directive or has exactly one skip or
    /// reject diagnostic, with the code its content calls for, at its data
    /// row and physical line.
    #[test]
    fn every_csv_row_is_accounted_for_once(case in csv_case()) {
        check_csv(&case);
    }
}

// ============================================================================
// OFX
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OfxTxn {
    Valid,
    BadDate,
    MissingDate,
    BadAmount,
    MissingAmount,
}

fn ofx_txn() -> impl Strategy<Value = OfxTxn> {
    prop_oneof![
        4 => Just(OfxTxn::Valid),
        1 => Just(OfxTxn::BadDate),
        1 => Just(OfxTxn::MissingDate),
        1 => Just(OfxTxn::BadAmount),
        1 => Just(OfxTxn::MissingAmount),
    ]
}

/// The statement's closing balance, if it states one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ledgerbal {
    None,
    Whole,
    /// No `BALAMT`.
    Partial,
    /// Two statements, each with one.
    Two,
}

fn ledgerbal() -> impl Strategy<Value = Ledgerbal> {
    prop_oneof![
        Just(Ledgerbal::None),
        Just(Ledgerbal::Whole),
        Just(Ledgerbal::Partial),
        Just(Ledgerbal::Two),
    ]
}

fn render_ofx(txns: &[(OfxTxn, bool)], balance: Ledgerbal) -> String {
    let mut body = String::new();
    for (n, (kind, fitid)) in txns.iter().enumerate() {
        body.push_str("<STMTTRN><TRNTYPE>DEBIT");
        match kind {
            OfxTxn::MissingDate => {}
            OfxTxn::BadDate => body.push_str("<DTPOSTED>2024-01"),
            _ => body.push_str("<DTPOSTED>20240115"),
        }
        match kind {
            OfxTxn::MissingAmount => {}
            OfxTxn::BadAmount => body.push_str("<TRNAMT>12,5x"),
            _ => body.push_str("<TRNAMT>-4.50"),
        }
        if *fitid {
            body.push_str(&format!("<FITID>F{n}"));
        }
        body.push_str("<NAME>SHOP</STMTTRN>\n");
    }
    let ledgerbal = |amount: bool| {
        let amount = if amount { "<BALAMT>100.00" } else { "" };
        format!("<LEDGERBAL>{amount}<DTASOF>20240131</LEDGERBAL>")
    };
    let statement = |txns: &str, bal: &str| {
        format!("<STMTRS><CURDEF>USD<BANKTRANLIST>\n{txns}</BANKTRANLIST>{bal}</STMTRS>\n")
    };
    let statements = match balance {
        Ledgerbal::None => statement(&body, ""),
        Ledgerbal::Whole => statement(&body, &ledgerbal(true)),
        Ledgerbal::Partial => statement(&body, &ledgerbal(false)),
        Ledgerbal::Two => statement(&body, &ledgerbal(true)) + &statement("", &ledgerbal(true)),
    };
    format!(
        "OFXHEADER:100\n<OFX><BANKMSGSRSV1><STMTTRNRS>\n{statements}</STMTTRNRS></BANKMSGSRSV1></OFX>\n"
    )
}

fn ofx_config() -> ImporterConfig {
    ImporterConfig::csv()
        .account("Assets:Bank")
        .currency("USD")
        .build()
        .unwrap()
}

fn check_ofx(txns: &[(OfxTxn, bool)], balance: Ledgerbal) {
    let text = render_ofx(txns, balance);
    let result = OfxImporter
        .extract_from_string(&text, &ofx_config())
        .expect("an OFX document imports");
    let rows: Vec<SourceRef> = txns
        .iter()
        .enumerate()
        .map(|(n, (_, fitid))| {
            SourceRef::transaction(
                u32::try_from(n + 1).unwrap(),
                fitid.then(|| format!("F{n}")),
            )
        })
        .collect();
    let outcomes = accounted(&result, &rows);
    for ((kind, _), outcome) in txns.iter().zip(&outcomes) {
        let expected = match kind {
            OfxTxn::Valid => None,
            OfxTxn::BadDate | OfxTxn::MissingDate => Some(ImportCode::InvalidDate),
            OfxTxn::BadAmount | OfxTxn::MissingAmount => Some(ImportCode::InvalidAmount),
        };
        match expected {
            Some(code) => assert_eq!(*outcome, Err(code), "{kind:?}\n{text}"),
            None => assert!(outcome.is_ok(), "{kind:?}\n{text}"),
        }
    }
    // The statement's balance: an assertion, or a statement-level
    // diagnostic saying why there is none.
    let imported = outcomes.iter().filter(|o| o.is_ok()).count();
    let statement: Vec<(ImportCode, Option<usize>)> = result
        .diagnostics
        .iter()
        .filter(|d| d.status() == ImportStatus::Statement)
        .map(|d| {
            assert_eq!(d.source, None, "{d:?}");
            (d.code, d.count)
        })
        .collect();
    let balances = result
        .directives
        .iter()
        .filter(|d| matches!(d, rustledger_core::Directive::Balance(_)))
        .count();
    let expected: (Vec<(ImportCode, Option<usize>)>, usize) = match balance {
        Ledgerbal::None => (vec![], 0),
        Ledgerbal::Two => (
            vec![(ImportCode::BalanceOmittedMultipleStatements, Some(2))],
            0,
        ),
        _ if imported == 0 => (vec![(ImportCode::BalanceOmittedNoTransactions, None)], 0),
        Ledgerbal::Whole => (vec![], 1),
        Ledgerbal::Partial => (vec![(ImportCode::BalanceOmittedPartial, None)], 0),
    };
    assert_eq!((statement, balances), expected, "{text}");
    // A balance assertion comes from no single row.
    for (directive, source) in result.directives.iter().zip(&result.sources) {
        if matches!(directive, rustledger_core::Directive::Balance(_)) {
            assert_eq!(*source, None);
        }
    }
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(512))]

    /// Every OFX `STMTTRN` produced a transaction or has exactly one reject
    /// diagnostic at its index and FITID, and the closing balance is an
    /// assertion or a statement-level diagnostic.
    #[test]
    fn every_ofx_transaction_is_accounted_for_once(
        txns in prop::collection::vec((ofx_txn(), any::<bool>()), 0..20),
        balance in ledgerbal(),
    ) {
        check_ofx(&txns, balance);
    }
}

// ============================================================================
// Fixtures: one example of every code the importers emit
// ============================================================================

fn codes(result: &ImportResult) -> Vec<(&'static str, Option<SourceRef>)> {
    result
        .diagnostics
        .iter()
        .map(|d| (d.code.code(), d.source.clone()))
        .collect()
}

/// Each CSV row outcome, from one statement: the codes, their rows and
/// physical lines, and the rows that produced directives.
#[test]
fn test_csv_row_outcomes_fixture() {
    let text = "\
Date,Description,Amount,Currency,Id
2024-01-15,Coffee,-4.50,USD,a
,Total,-9,USD,b
2024-01-16,Fee waived,0.00,USD,c
15/01/2024,Tea,-3,USD,d
2024-01-17,Cake,n/a,USD,e
2024-01-18,Short
2024-01-19,Bus,-2,US$,f
2024-01-20,Taxi,-7,,g
2024-01-21,\"two
lines\",-1,USD,h
2024-01-22,bell\u{7},-2,EUR,a
";
    let config = ImporterConfig::csv()
        .account("Assets:Bank")
        .date_column("Date")
        .narration_column("Description")
        .amount_column("Amount")
        .currency_column("Currency")
        .transaction_id_column("Id")
        .build()
        .unwrap();
    let result = CsvImporter.extract_string(text, &config).unwrap();
    let row = |row, line| Some(SourceRef::row(row, Some(line)));
    assert_eq!(
        codes(&result),
        [
            ("BLANK_DATE", row(2, 3)),
            ("ZERO_AMOUNT", row(3, 4)),
            ("INVALID_DATE", row(4, 5)),
            ("INVALID_AMOUNT", row(5, 6)),
            ("ROW_MALFORMED", row(6, 7)),
            ("INVALID_CURRENCY", row(7, 8)),
            ("NO_CURRENCY", row(8, 9)),
            ("TEXT_NEUTRALIZED", row(9, 10)),
            ("TEXT_NEUTRALIZED", row(10, 12)),
            ("REPEATED_TRANSACTION_ID", row(1, 2)),
            ("REPEATED_TRANSACTION_ID", row(10, 12)),
        ]
    );
    assert_eq!(result.sources, [row(1, 2), row(9, 10), row(10, 12)]);
    assert_eq!(result.dropped_rows().count(), 7);
    // The messages still name the row, as the warnings always have.
    assert!(
        result.diagnostics[2]
            .message
            .starts_with("Row 4: failed to parse date"),
        "{:?}",
        result.diagnostics[2]
    );
}

/// A malformed amount is a rejected row, never imported as another number
/// (#3459): each of these cells used to import silently (`"12,34"` as 1234,
/// `1x2` as 12, `(-3)` and `-3 CR` as 3, the last one rounded).
#[test]
fn test_csv_extract_malformed_amount_is_a_row_error() {
    let text = "\
Date,Description,Amount
2024-01-15,Good,\"1,234.56\"
2024-01-16,Decimal comma,\"12,34\"
2024-01-17,Letter,1x2
2024-01-18,Mixed separators,\"1.2,3\"
2024-01-19,Parens and minus,(-3)
2024-01-20,Minus and CR,-3 CR
2024-01-21,Too precise,1.00000000000000000000000000001
2024-01-22,Also good,(5.00)
";
    let config = ImporterConfig::csv()
        .account("Assets:Bank")
        .currency("USD")
        .date_column("Date")
        .narration_column("Description")
        .amount_column("Amount")
        .build()
        .unwrap();
    let result = CsvImporter.extract_string(text, &config).unwrap();
    let row = |row, line| Some(SourceRef::row(row, Some(line)));
    assert_eq!(
        codes(&result),
        (2..=7)
            .map(|r| ("INVALID_AMOUNT", row(r, r + 1)))
            .collect::<Vec<_>>()
    );
    assert!(
        result
            .diagnostics
            .iter()
            .all(|d| d.status() == ImportStatus::Rejected),
        "{:?}",
        result.diagnostics
    );
    assert_eq!(result.sources, [row(1, 2), row(8, 9)]);
    assert_eq!(result.dropped_rows().count(), 6);
}

/// A required column the config names that the file's header lacks fails the
/// file once, up front, like the other configuration checks: nothing in it
/// could import, so it is one error naming the setting, not one
/// `COLUMN_UNREADABLE` per row. (`COLUMN_UNREADABLE` stays for a headerless
/// file's index past a row's last cell.)
#[test]
fn test_csv_missing_required_column_is_a_config_error() {
    let config = ImporterConfig::csv()
        .account("Assets:Bank")
        .currency("USD")
        .date_column("Posted")
        .narration_column("Description")
        .amount_column("Amount")
        .build()
        .unwrap();
    let err = CsvImporter
        .extract_string(
            "Date,Description,Amount\n2024-01-15,Coffee,-4.50\n",
            &config,
        )
        .unwrap_err();
    assert_eq!(
        err.to_string(),
        r#"date_column "Posted" is not a column of this file (its columns: Date, Description, Amount)"#
    );
}

/// `skip_rows` rows are the user's own choice: no diagnostic, and numbered
/// so the first row after them is row `skip_rows + 1`, as `Row N:` always
/// counted.
#[test]
fn test_csv_skip_rows_are_not_reported() {
    let config = ImporterConfig::csv()
        .account("Assets:Bank")
        .currency("USD")
        .date_column("Date")
        .narration_column("Description")
        .amount_column("Amount")
        .skip_rows(2)
        .build()
        .unwrap();
    let text = "Date,Description,Amount\nnot,a,date\n0,0,0\n2024-01-15,Coffee,-4.50\n";
    let result = CsvImporter.extract_string(text, &config).unwrap();
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    assert_eq!(result.sources, [Some(SourceRef::row(3, Some(4)))]);
}

/// Each OFX outcome: a transaction that cannot be read says which one, by
/// index and FITID; text replaced; the account-kind mismatch.
#[test]
fn test_ofx_row_outcomes_fixture() {
    let text = "OFXHEADER:100\n<OFX><CREDITCARDMSGSRSV1><CCSTMTTRNRS><CCSTMTRS><CURDEF>USD\n\
        <BANKTRANLIST>\n\
        <STMTTRN><DTPOSTED>20240115<TRNAMT>-4.50<FITID>A1<NAME>SHOP</STMTTRN>\n\
        <STMTTRN><DTPOSTED>2024<TRNAMT>-1<FITID>B2<NAME>BAD DATE</STMTTRN>\n\
        <STMTTRN><DTPOSTED>20240116<TRNAMT>x<NAME>BAD AMOUNT</STMTTRN>\n\
        <STMTTRN><DTPOSTED>20240117<TRNAMT>-2<FITID>C3<NAME>BELL\u{7}</STMTTRN>\n\
        </BANKTRANLIST><LEDGERBAL><BALAMT>-100<DTASOF>20240131</LEDGERBAL>\n\
        </CCSTMTRS></CCSTMTTRNRS></CREDITCARDMSGSRSV1></OFX>\n";
    let result = OfxImporter
        .extract_from_string(text, &ofx_config())
        .unwrap();
    let txn =
        |index, fitid: Option<&str>| Some(SourceRef::transaction(index, fitid.map(str::to_string)));
    assert_eq!(
        codes(&result),
        [
            ("ACCOUNT_KIND_MISMATCH", None),
            ("INVALID_DATE", txn(2, Some("B2"))),
            ("INVALID_AMOUNT", txn(3, None)),
            ("TEXT_NEUTRALIZED", txn(4, Some("C3"))),
        ]
    );
    assert!(
        result.diagnostics[1]
            .message
            .starts_with("Skipped Transaction 2 (FITID B2): invalid OFX date"),
        "{:?}",
        result.diagnostics[1]
    );
    // Two transactions and the closing balance.
    assert_eq!(
        result.sources,
        [txn(1, Some("A1")), txn(4, Some("C3")), None]
    );
}

/// The three ways the closing balance is left out are each a coded,
/// statement-level diagnostic; the number of statements is a field.
#[test]
fn test_ofx_balance_omissions_fixture() {
    let one = [(OfxTxn::Valid, true)];
    for (balance, txns, code, count) in [
        (
            Ledgerbal::Two,
            &one[..],
            "BALANCE_OMITTED_MULTIPLE_STATEMENTS",
            Some(2),
        ),
        (
            Ledgerbal::Partial,
            &one[..],
            "BALANCE_OMITTED_PARTIAL",
            None,
        ),
        (
            Ledgerbal::Whole,
            &[][..],
            "BALANCE_OMITTED_NO_TRANSACTIONS",
            None,
        ),
    ] {
        let result = OfxImporter
            .extract_from_string(&render_ofx(txns, balance), &ofx_config())
            .unwrap();
        let found: Vec<(&str, Option<usize>, Option<SourceRef>)> = result
            .diagnostics
            .iter()
            .map(|d| (d.code.code(), d.count, d.source.clone()))
            .collect();
        assert_eq!(found, [(code, count, None)], "{balance:?}");
    }
}

/// yovanoc's example in #3398: swapping the reasons of two rows leaves
/// every count unchanged, and the per-row outcomes tell them apart.
#[test]
fn test_swapped_reasons_are_told_apart() {
    let config = ImporterConfig::csv()
        .account("Assets:Bank")
        .currency("USD")
        .date_column("Date")
        .narration_column("Description")
        .amount_column("Amount")
        .build()
        .unwrap();
    let before = "Date,Description,Amount\n2024-01-15,A,0\n2024-01-16,B,-1\nbad,C,-2\n";
    let after = "Date,Description,Amount\nbad,A,-1\n2024-01-16,B,-1\n2024-01-17,C,0\n";
    let outcome = |text| {
        let result = CsvImporter.extract_string(text, &config).unwrap();
        codes(&result)
            .into_iter()
            .map(|(code, source)| (code, source.map(|s| s.ordinal())))
            .collect::<Vec<_>>()
    };
    let (a, b) = (outcome(before), outcome(after));
    let mut counts_a: Vec<&str> = a.iter().map(|(c, _)| *c).collect();
    let mut counts_b: Vec<&str> = b.iter().map(|(c, _)| *c).collect();
    counts_a.sort_unstable();
    counts_b.sort_unstable();
    assert_eq!(counts_a, counts_b, "the counts by reason are the same");
    assert_ne!(a, b, "the rows' reasons are not");
}

/// A record after an empty line starts on the line after it. The csv
/// reader positions such a record at the empty line it passed over, which
/// the first version of the locator reported.
#[test]
fn test_csv_line_after_blank_lines() {
    let config = ImporterConfig::csv()
        .account("Assets:Bank")
        .currency("USD")
        .date_column("Date")
        .narration_column("Description")
        .amount_column("Amount")
        .build()
        .unwrap();
    let text = "Date,Description,Amount\r\n\r\n2024-01-15,A,-1\n\n\n2024-01-16,B,-1\n";
    let result = CsvImporter.extract_string(text, &config).unwrap();
    assert_eq!(
        result.sources,
        [
            Some(SourceRef::row(1, Some(3))),
            Some(SourceRef::row(2, Some(6))),
        ]
    );
}
