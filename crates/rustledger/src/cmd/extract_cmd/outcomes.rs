//! What the importer reported about its input rows, as `extract` shows it
//! (#3398).
//!
//! Every diagnostic carries its [`ImportCode`]. `ag-rledger` receives one
//! record per diagnostic, so per row: the code, the file and the physical
//! line when the row has one, and the message. `rledger` prints:
//!
//! - one `note:` line per reason for the rows it skipped (a zero amount, a
//!   blank date), with the first few row numbers, since a statement can skip
//!   many and each is a deliberate choice, not a problem;
//! - one `note:` line for the rows whose date-time kept only its date, since
//!   the row was imported and the choice (a `time_zone`, an offset) is the
//!   configuration's (#3472);
//! - one `warning:` line for all the rows whose transaction id repeats;
//! - every other diagnostic (a row it could not read, text it replaced, a
//!   balance assertion it left out) as its own `warning:` line, as before.

use crate::cmd::messages::Messages;
use crate::cmd::report_cmd::Diagnostic;
use rustledger_importer::{ImportCode, ImportDiagnostic, ImportStatus, SourceRef};
use std::path::Path;

/// How many row numbers a summary line lists before `…`.
const LISTED: usize = 5;

/// Report `diagnostics`, the importer's own, about rows of `file` (`None`
/// when the rows are of something else, such as a preprocessor's output).
pub(super) fn report(diagnostics: &[ImportDiagnostic], file: Option<&Path>, out: &mut Messages) {
    let mut summarized: Vec<ImportCode> = Vec::new();
    for diagnostic in diagnostics {
        let code = diagnostic.code;
        if !summarizes(code) {
            out.emit_as(
                record(diagnostic, file),
                format_args!("warning: {}", diagnostic.message),
            );
            continue;
        }
        if summarized.contains(&code) {
            continue;
        }
        summarized.push(code);
        let group: Vec<&ImportDiagnostic> = diagnostics.iter().filter(|d| d.code == code).collect();
        let line = summary(code, &group);
        out.emit_group(group.iter().map(|d| record(d, file)).collect(), line);
    }
}

/// Whether the terminal shows `code`'s diagnostics as one summary line:
/// the skips (each a deliberate choice, and possibly many), the rows
/// sharing an id and the rows whose time was left out (one problem with the
/// configuration, not one per row).
fn summarizes(code: ImportCode) -> bool {
    code.status() == ImportStatus::Skipped
        || matches!(
            code,
            ImportCode::RepeatedTransactionId | ImportCode::TimeOmitted
        )
}

/// The record `ag-rledger` receives for one diagnostic.
fn record(diagnostic: &ImportDiagnostic, file: Option<&Path>) -> Diagnostic {
    let line = file
        .and(diagnostic.source.as_ref())
        .and_then(SourceRef::line)
        .and_then(|l| usize::try_from(l).ok());
    Diagnostic {
        code: Some(diagnostic.code.code().to_string()),
        file: file.map(|f| f.display().to_string()),
        line,
        ..Diagnostic::message(diagnostic.message.clone())
    }
}

/// The one terminal line for a group of diagnostics with `code`:
/// `note: skipped 3 zero-amount rows (4, 9, 12); …`.
fn summary(code: ImportCode, group: &[&ImportDiagnostic]) -> String {
    let n = group.len();
    // Rows of a CSV, transactions of a statement.
    let transactions = matches!(
        group.first().and_then(|d| d.source.as_ref()),
        Some(SourceRef::Transaction { .. })
    );
    let noun = match (transactions, n) {
        (false, 1) => "row",
        (false, _) => "rows",
        (true, 1) => "transaction",
        (true, _) => "transactions",
    };
    let list = listed(group);
    match code {
        ImportCode::ZeroAmount => {
            format!("note: skipped {n} zero-amount {noun}{list}; --include-zero-amounts keeps them")
        }
        ImportCode::BlankDate => format!("note: skipped {n} {noun} with a blank date{list}"),
        ImportCode::Pending => format!("note: skipped {n} pending {noun}{list}"),
        ImportCode::InformationOnly => {
            format!("note: skipped {n} information-only {noun}{list}")
        }
        ImportCode::NoDate => format!("note: skipped {n} {noun} with no date{list}"),
        ImportCode::RepeatedTransactionId => format!(
            "warning: {n} {noun} share a transaction id with another row{list}; \
             `transaction_id_column` should name a column that is unique per transaction, \
             or `extract --existing` may match the wrong rows"
        ),
        ImportCode::TimeOmitted => format!(
            "note: kept only the date of {n} {noun}{list} whose time could not be written \
             (TIME_OMITTED); each diagnostic says why. Set `time_zone` on the importer \
             for a time with no offset, or read an offset (`%:z`, or `date_format = \"rfc3339\"`)"
        ),
        other => format!("note: skipped {n} {noun} ({}){list}", other.code()),
    }
}

/// ` (4, 9, 12)`: the row numbers (or transaction indices) of the group,
/// the first [`LISTED`] of them, or nothing when none has a source.
fn listed(group: &[&ImportDiagnostic]) -> String {
    let numbers: Vec<String> = group
        .iter()
        .filter_map(|d| d.source.as_ref().map(|s| s.ordinal().to_string()))
        .collect();
    if numbers.is_empty() {
        return String::new();
    }
    let more = if numbers.len() > LISTED { ", …" } else { "" };
    format!(
        " ({}{more})",
        numbers[..numbers.len().min(LISTED)].join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cmd::report_cmd::CollectedDiagnostics;

    fn skipped(code: ImportCode, row: u32) -> ImportDiagnostic {
        ImportDiagnostic::new(code, format!("Row {row}: skipped"))
            .at(SourceRef::row(row, Some(row + 1)))
    }

    fn terminal(diagnostics: &[ImportDiagnostic]) -> String {
        let mut err = Vec::new();
        report(
            diagnostics,
            Some(Path::new("bank.csv")),
            &mut Messages::new(&mut err, None),
        );
        String::from_utf8(err).unwrap()
    }

    /// One note per reason, listing the first rows; every other diagnostic
    /// is its own warning line, in the importer's order.
    #[test]
    fn test_report_summarizes_skips_per_reason() {
        let diagnostics = [
            skipped(ImportCode::ZeroAmount, 4),
            ImportDiagnostic::new(ImportCode::InvalidDate, "Row 5: failed to parse date")
                .at(SourceRef::row(5, Some(6))),
            skipped(ImportCode::ZeroAmount, 9),
            skipped(ImportCode::BlankDate, 10),
            skipped(ImportCode::ZeroAmount, 12),
        ];
        assert_eq!(
            terminal(&diagnostics),
            "note: skipped 3 zero-amount rows (4, 9, 12); --include-zero-amounts keeps them\n\
             warning: Row 5: failed to parse date\n\
             note: skipped 1 row with a blank date (10)\n"
        );
    }

    /// Rows whose time was left out are one note, not one warning each.
    #[test]
    fn test_report_summarizes_omitted_times() {
        let diagnostics = [
            skipped(ImportCode::TimeOmitted, 2),
            skipped(ImportCode::TimeOmitted, 3),
        ];
        assert_eq!(
            terminal(&diagnostics),
            "note: kept only the date of 2 rows (2, 3) whose time could not be written \
             (TIME_OMITTED); each diagnostic says why. Set `time_zone` on the importer \
             for a time with no offset, or read an offset (`%:z`, or `date_format = \"rfc3339\"`)\n"
        );
    }

    #[test]
    fn test_report_lists_the_first_few_rows() {
        let diagnostics: Vec<ImportDiagnostic> =
            (1..=7).map(|r| skipped(ImportCode::BlankDate, r)).collect();
        assert_eq!(
            terminal(&diagnostics),
            "note: skipped 7 rows with a blank date (1, 2, 3, 4, 5, …)\n"
        );
    }

    #[test]
    fn test_report_names_statement_transactions() {
        let diagnostics = [ImportDiagnostic::new(ImportCode::Pending, "pending")
            .at(SourceRef::transaction(2, Some("F".to_string())))];
        assert_eq!(
            terminal(&diagnostics),
            "note: skipped 1 pending transaction (2)\n"
        );
    }

    /// `ag-rledger` gets one record per diagnostic, with its code, the file
    /// and the row's physical line.
    #[test]
    fn test_report_records_each_row() {
        let diagnostics = [
            skipped(ImportCode::ZeroAmount, 4),
            skipped(ImportCode::ZeroAmount, 9),
            ImportDiagnostic::new(ImportCode::BalanceOmittedMultipleStatements, "two")
                .with_count(2),
        ];
        let mut err = Vec::new();
        let mut sink = CollectedDiagnostics::default();
        report(
            &diagnostics,
            Some(Path::new("bank.csv")),
            &mut Messages::new(&mut err, Some(&mut sink)),
        );
        assert!(err.is_empty());
        let got: Vec<(Option<&str>, Option<&str>, Option<usize>, &str)> = sink
            .0
            .iter()
            .map(|d| {
                (
                    d.code.as_deref(),
                    d.file.as_deref(),
                    d.line,
                    d.message.as_str(),
                )
            })
            .collect();
        assert_eq!(
            got,
            [
                (
                    Some("ZERO_AMOUNT"),
                    Some("bank.csv"),
                    Some(5),
                    "Row 4: skipped"
                ),
                (
                    Some("ZERO_AMOUNT"),
                    Some("bank.csv"),
                    Some(10),
                    "Row 9: skipped"
                ),
                (
                    Some("BALANCE_OMITTED_MULTIPLE_STATEMENTS"),
                    Some("bank.csv"),
                    None,
                    "two"
                ),
            ]
        );
    }

    /// Lines of something other than the user's file (a preprocessor's
    /// output) are not reported as lines of it.
    #[test]
    fn test_report_without_a_file_has_no_line() {
        let mut err = Vec::new();
        let mut sink = CollectedDiagnostics::default();
        report(
            &[skipped(ImportCode::ZeroAmount, 4)],
            None,
            &mut Messages::new(&mut err, Some(&mut sink)),
        );
        assert_eq!((sink.0[0].file.as_deref(), sink.0[0].line), (None, None));
    }
}
