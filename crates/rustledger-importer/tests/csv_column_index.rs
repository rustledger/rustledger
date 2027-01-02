//! Every CSV column key of an `importers.toml` entry takes a 0-based index as
//! well as a header name (#3589): debit, credit, currency, transaction id and
//! secondary date included, not only date, amount, payee and narration.
//!
//! Each case is configured the way users do it, through an entry.

#![cfg(feature = "toml-config")]

use rustledger_core::{Directive, MetaValue, Transaction};
use rustledger_importer::config::{ColumnSpec, ImporterType};
use rustledger_importer::csv_importer::CsvImporter;
use rustledger_importer::toml_entry::{ImporterEntry, build_config_from_entry};
use rustledger_importer::{ImportCode, ImportResult, Importer, SourceRef};

fn config(entry: &str) -> rustledger_importer::ImporterConfig {
    let entry = ImporterEntry::from_toml_str(&format!(
        "name = \"t\"\naccount = \"Liabilities:Card\"\ncurrency = \"USD\"\n{entry}"
    ))
    .unwrap();
    build_config_from_entry(&entry).unwrap()
}

fn extract(entry: &str, csv: &str) -> ImportResult {
    CsvImporter.extract_string(csv, &config(entry)).unwrap()
}

fn txn(result: &ImportResult, index: usize) -> &Transaction {
    match &result.directives[index] {
        Directive::Transaction(t) => t,
        other => panic!("not a transaction: {other:?}"),
    }
}

/// The first posting's amount, as written.
fn amount(t: &Transaction) -> String {
    t.postings[0]
        .units
        .as_ref()
        .unwrap()
        .number()
        .unwrap()
        .to_string()
}

const DEBIT_CREDIT_BY_INDEX: &str = "date_column = 0\ndate_format = \"%m/%d/%Y\"\n\
                                     narration_column = 1\ndebit_column = 2\ncredit_column = 3\n";

#[test]
fn test_headerless_debit_credit_by_index() {
    let result = extract(
        &format!("skip_header = true\n{DEBIT_CREDIT_BY_INDEX}"),
        "01/15/2024,COFFEE SHOP,4.50,\n01/20/2024,PAYMENT THANK YOU,,250.00\n",
    );
    assert_eq!(result.diagnostics, []);
    assert_eq!(result.directives.len(), 2);
    let coffee = txn(&result, 0);
    assert_eq!(coffee.date.to_string(), "2024-01-15");
    assert_eq!(coffee.narration.as_str(), "COFFEE SHOP");
    assert_eq!(amount(coffee), "-4.50");
    let payment = txn(&result, 1);
    assert_eq!(payment.narration.as_str(), "PAYMENT THANK YOU");
    assert_eq!(amount(payment), "250.00");
}

#[test]
fn test_debit_credit_index_builds_index_specs() {
    let ImporterType::Csv(csv) = config(DEBIT_CREDIT_BY_INDEX).importer_type;
    assert!(matches!(csv.debit_column, Some(ColumnSpec::Index(2))));
    assert!(matches!(csv.credit_column, Some(ColumnSpec::Index(3))));
}

#[test]
fn test_header_with_leading_spaces_read_by_index() {
    // The header is still read as a header (no `skip_header`), so it is not
    // imported, and the indexes do not depend on how it is spelled.
    let result = extract(
        DEBIT_CREDIT_BY_INDEX,
        " Date, Description, Debit, Credit\n01/15/2024,COFFEE SHOP,4.50,\n\
         01/20/2024,PAYMENT THANK YOU,,250.00\n",
    );
    assert_eq!(result.diagnostics, []);
    assert_eq!(result.directives.len(), 2);
    assert_eq!(amount(txn(&result, 0)), "-4.50");
    assert_eq!(amount(txn(&result, 1)), "250.00");
}

#[test]
fn test_header_with_leading_spaces_by_name_is_refused_with_hint() {
    // Names match the header exactly, so the plain name is refused, and the
    // error says which header was meant.
    let entry = "date_column = \"Date\"\ndate_format = \"%m/%d/%Y\"\n\
                 narration_column = \" Description\"\ndebit_column = \" Debit\"\n\
                 credit_column = \" Credit\"\n";
    let err = CsvImporter
        .extract_string(
            " Date, Description, Debit, Credit\n01/15/2024,COFFEE SHOP,4.50,\n",
            &config(entry),
        )
        .unwrap_err();
    assert!(
        format!("{err:#}").contains("did you mean \" Date\"?"),
        "{err:#}"
    );
}

#[test]
fn test_mixed_names_and_indexes() {
    let entry = "date_column = \"Date\"\ndate_format = \"%Y-%m-%d\"\n\
                 narration_column = 1\ndebit_column = \"Out\"\ncredit_column = 3\n\
                 currency_column = 4\ntransaction_id_column = 5\n\
                 secondary_date_column = 6\n";
    let result = extract(
        entry,
        "Date,Text,Out,In,Ccy,Id,Settled\n\
         2024-01-15,Coffee,4.50,,EUR,a1,2024-01-17\n\
         2024-01-20,Refund,,10.00,,a2,\n",
    );
    assert_eq!(result.diagnostics, []);
    let coffee = txn(&result, 0);
    assert_eq!(coffee.narration.as_str(), "Coffee");
    assert_eq!(amount(coffee), "-4.50");
    assert_eq!(
        coffee.postings[0]
            .units
            .as_ref()
            .unwrap()
            .currency()
            .unwrap(),
        "EUR"
    );
    assert!(
        coffee.links().iter().any(|l| l.as_str() == "csv-a1"),
        "{:?}",
        coffee.links()
    );
    // A secondary date given by index has no column name to slug, so its
    // key defaults to `secondary_date`.
    assert!(
        matches!(coffee.meta.get("secondary_date"), Some(MetaValue::Date(d)) if d.to_string() == "2024-01-17"),
        "{:?}",
        coffee.meta
    );
    let refund = txn(&result, 1);
    assert_eq!(amount(refund), "10.00");
    assert_eq!(
        refund.postings[0]
            .units
            .as_ref()
            .unwrap()
            .currency()
            .unwrap(),
        "USD"
    );
}

#[test]
fn test_secondary_date_index_with_explicit_key() {
    let ImporterType::Csv(csv) =
        config("secondary_date_column = 2\nsecondary_date_key = \"value_date\"\n").importer_type;
    let sd = csv.secondary_date.unwrap();
    assert!(matches!(sd.column, ColumnSpec::Index(2)));
    assert_eq!(sd.meta_key, "value_date");
}

#[test]
fn test_named_columns_leaves_out_debit_credit_indexes() {
    // Entry selection by header (#2295) can only confirm names.
    let entry = ImporterEntry::from_toml_str(
        "name = \"t\"\ndate_column = \"Date\"\ndebit_column = 2\ncredit_column = \"In\"\n\
         secondary_date_column = 4\n",
    )
    .unwrap();
    assert_eq!(
        entry.named_columns().unwrap(),
        [
            ("date_column", "Date".to_string()),
            ("credit_column", "In".to_string())
        ]
    );
}

#[test]
fn test_debit_column_index_out_of_range_headerless_names_the_row() {
    let dir = tempfile::TempDir::new().unwrap();
    let path = dir.path().join("card.csv");
    std::fs::write(&path, "01/15/2024,COFFEE SHOP,4.50\n").unwrap();
    let entry = "skip_header = true\ndate_column = 0\ndate_format = \"%m/%d/%Y\"\n\
                 narration_column = 1\ndebit_column = 2\ncredit_column = 7\n";
    let result = CsvImporter.extract(&path, &config(entry)).unwrap();
    assert_eq!(result.directives, []);
    let [diag] = &result.diagnostics[..] else {
        panic!("{:?}", result.diagnostics);
    };
    assert_eq!(diag.code, ImportCode::ColumnUnreadable);
    assert!(
        matches!(
            diag.source,
            Some(SourceRef::Row {
                row: 1,
                line: Some(1)
            })
        ),
        "{diag:?}"
    );
    assert!(
        diag.message
            .contains("credit_column 7 is past the last cell of this row (it has 3 cells"),
        "{diag:?}"
    );
}

#[test]
fn test_credit_column_index_out_of_range_with_header_fails_the_file() {
    let entry = "date_column = 0\ndate_format = \"%m/%d/%Y\"\n\
                 narration_column = 1\ndebit_column = 2\ncredit_column = 7\n";
    let err = CsvImporter
        .extract_string(
            "Date,Text,Debit,Credit\n01/15/2024,COFFEE SHOP,4.50,\n",
            &config(entry),
        )
        .unwrap_err();
    assert!(
        format!("{err:#}")
            .contains("credit_column 7 is past the last column of this file (it has 4 columns"),
        "{err:#}"
    );
}

#[test]
fn test_wrong_toml_type_for_debit_column_is_an_error() {
    let entry = ImporterEntry::from_toml_str("name = \"t\"\ndebit_column = 2.0\n").unwrap();
    let err = build_config_from_entry(&entry).unwrap_err();
    assert!(
        err.to_string()
            .contains("`debit_column` must be a column name (string) or 0-based index"),
        "{err}"
    );
}

/// #3626: a non-ASCII `delimiter` in an entry is refused when the entry is
/// built, and a config built around the builder is refused by the importer
/// itself, before any row is read, instead of splitting on a truncated byte.
#[test]
fn test_non_ascii_delimiter_is_refused() {
    let entry = ImporterEntry::from_toml_str(
        "name = \"t\"\naccount = \"Assets:Bank\"\ncurrency = \"USD\"\n\
         delimiter = \"§\"\ndate_column = 0\nnarration_column = 1\namount_column = 2\n",
    )
    .unwrap();
    let err = build_config_from_entry(&entry).unwrap_err();
    assert!(
        format!("{err:#}").contains("invalid delimiter '§'"),
        "{err:#}"
    );

    let mut config = config("date_column = 0\nnarration_column = 1\namount_column = 2\n");
    let ImporterType::Csv(csv_config) = &mut config.importer_type;
    csv_config.delimiter = '€';
    let err = CsvImporter
        .extract_string("Date€Desc€Amount\n2024-01-15€Coffee€-5.00\n", &config)
        .unwrap_err();
    assert!(
        err.to_string().starts_with("invalid delimiter '€'"),
        "{err:#}"
    );
}

/// A `delimiter` that is not exactly one character is refused by name
/// instead of being cut to its first character (`";;"` split on `;`) or,
/// when empty, silently replaced by `,`.
#[test]
fn test_multi_character_or_empty_delimiter_is_refused() {
    for (setting, n) in [(";;", 2), ("", 0)] {
        let entry = ImporterEntry::from_toml_str(&format!(
            "name = \"t\"\naccount = \"Assets:Bank\"\ncurrency = \"USD\"\n\
             delimiter = {setting:?}\ndate_column = 0\nnarration_column = 1\namount_column = 2\n"
        ))
        .unwrap();
        let err = build_config_from_entry(&entry).unwrap_err();
        assert_eq!(
            format!("{err:#}"),
            format!(
                "invalid delimiter {setting:?}: the CSV reader splits on one ASCII character, \
                 and {setting:?} is {n} characters"
            )
        );
    }
}
