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
//! - one `warning:` line for all the rows whose transaction id repeats;
//! - every other diagnostic (a row it could not read, text it replaced, a
//!   balance assertion it left out) as its own `warning:` line, as before.
//!
//! A bank feed's notes (`SimpleFIN`) go through the same path
//! ([`report_outcomes`]), with the account and date each concerns on its
//! record, so a feed's skipped transactions print as a CSV's skipped rows
//! do.

use crate::cmd::messages::Messages;
use crate::cmd::report_cmd::Diagnostic;
use rustledger_importer::{ImportCode, ImportDiagnostic, ImportStatus, SourceRef};
use std::path::Path;

/// How many row numbers a summary line lists before `…`.
const LISTED: usize = 5;

/// What the diagnostics are about, for the hints a summary line gives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Input {
    /// A statement file: CSV, OFX, or a WASM importer's.
    Statement,
    /// A bank feed's snapshot (`SimpleFIN`).
    Feed,
}

/// One diagnostic to report: the importer's, the record `ag-rledger`
/// receives for it, and whether the terminal shows it as a `warning:`
/// (else a `note:`) when it is not summarized.
pub(super) struct Outcome<'a> {
    /// The diagnostic.
    pub diagnostic: &'a ImportDiagnostic,
    /// Its record.
    pub record: Diagnostic,
    /// A warning, rather than information about what was done.
    pub warning: bool,
}

/// Report `diagnostics`, the importer's own, about rows of `file` (`None`
/// when the rows are of something else, such as a preprocessor's output).
pub(super) fn report(diagnostics: &[ImportDiagnostic], file: Option<&Path>, out: &mut Messages) {
    let outcomes: Vec<Outcome<'_>> = diagnostics
        .iter()
        .map(|diagnostic| Outcome {
            diagnostic,
            record: record(diagnostic, file),
            warning: true,
        })
        .collect();
    report_outcomes(outcomes, Input::Statement, out);
}

/// Report `outcomes`, in their order: each summarized reason as one line
/// where its first diagnostic is, every other diagnostic as its own line.
pub(super) fn report_outcomes(outcomes: Vec<Outcome<'_>>, input: Input, out: &mut Messages) {
    let mut slots: Vec<Option<Outcome<'_>>> = outcomes.into_iter().map(Some).collect();
    for i in 0..slots.len() {
        let Some(outcome) = slots[i].take() else {
            continue;
        };
        let code = outcome.diagnostic.code;
        if !summarizes(code) {
            let level = if outcome.warning { "warning" } else { "note" };
            out.emit_as(
                outcome.record,
                format_args!("{level}: {}", outcome.diagnostic.message),
            );
            continue;
        }
        let mut group = vec![outcome];
        for slot in &mut slots[i + 1..] {
            if slot.as_ref().is_some_and(|o| o.diagnostic.code == code) {
                group.extend(slot.take());
            }
        }
        let diagnostics: Vec<&ImportDiagnostic> = group.iter().map(|o| o.diagnostic).collect();
        let line = summary(code, &diagnostics, input);
        out.emit_group(group.into_iter().map(|o| o.record).collect(), line);
    }
}

/// Whether the terminal shows `code`'s diagnostics as one summary line:
/// the skips (each a deliberate choice, and possibly many), and the rows
/// sharing an id (one problem with the configuration, not one per row).
fn summarizes(code: ImportCode) -> bool {
    code.status() == ImportStatus::Skipped || code == ImportCode::RepeatedTransactionId
}

/// The record `ag-rledger` receives for one diagnostic.
pub(super) fn record(diagnostic: &ImportDiagnostic, file: Option<&Path>) -> Diagnostic {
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
fn summary(code: ImportCode, group: &[&ImportDiagnostic], input: Input) -> String {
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
    let list = listed(group, input);
    match code {
        // A feed's zero amounts move no money and are always skipped; the
        // flag is a statement importer's.
        ImportCode::ZeroAmount if input == Input::Feed => {
            format!("note: skipped {n} zero-amount {noun}{list}: they move no money")
        }
        ImportCode::ZeroAmount => {
            format!("note: skipped {n} zero-amount {noun}{list}; --include-zero-amounts keeps them")
        }
        ImportCode::BlankDate => format!("note: skipped {n} {noun} with a blank date{list}"),
        // `--include-pending` is the feed's.
        ImportCode::Pending if input == Input::Feed => format!(
            "note: skipped {n} pending {noun}{list}; --include-pending keeps them, flagged `!`"
        ),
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
        other => format!("note: skipped {n} {noun} ({}){list}", other.code()),
    }
}

/// ` (4, 9, 12)`: the row numbers (or transaction indices) of the group,
/// in ascending order, the first [`LISTED`] of them, or nothing when none
/// has a source. A feed's transactions are named by their ids instead
/// (` (TRN-101, TRN-102)`), which the user can find in the bank's data,
/// where a position in the snapshot is not; one with no id falls back to
/// its position. Both follow the input's order, not the order the
/// diagnostics came in (a feed's are by account, then id).
fn listed(group: &[&ImportDiagnostic], input: Input) -> String {
    let mut sources: Vec<&SourceRef> = group.iter().filter_map(|d| d.source.as_ref()).collect();
    sources.sort_by_key(|s| s.ordinal());
    let names: Vec<String> = sources
        .iter()
        .map(|s| match s {
            SourceRef::Transaction { id: Some(id), .. } if input == Input::Feed => id.clone(),
            other => other.ordinal().to_string(),
        })
        .collect();
    if names.is_empty() {
        return String::new();
    }
    let more = if names.len() > LISTED { ", …" } else { "" };
    format!(" ({}{more})", names[..names.len().min(LISTED)].join(", "))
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

    /// A feed transaction is listed by its id, in the input's order, the
    /// first few of them; one without an id by its position. A statement's
    /// transactions keep their indices.
    #[test]
    fn test_report_lists_feed_ids_or_positions() {
        let pending = |index: u32, id: Option<&str>| {
            ImportDiagnostic::new(ImportCode::Pending, "skipped pending")
                .at(SourceRef::transaction(index, id.map(str::to_string)))
        };
        let terminal_of = |diagnostics: &[ImportDiagnostic], input: Input| {
            let outcomes: Vec<Outcome<'_>> = diagnostics
                .iter()
                .map(|diagnostic| Outcome {
                    diagnostic,
                    record: Diagnostic::message(diagnostic.message.clone()),
                    warning: true,
                })
                .collect();
            let mut err = Vec::new();
            report_outcomes(outcomes, input, &mut Messages::new(&mut err, None));
            String::from_utf8(err).unwrap()
        };
        let diagnostics: Vec<ImportDiagnostic> = [
            (6, Some("TRN-106")),
            (2, Some("TRN-102")),
            (4, None),
            (1, Some("TRN-101")),
            (5, Some("TRN-105")),
            (3, Some("TRN-103")),
        ]
        .into_iter()
        .map(|(index, id)| pending(index, id))
        .collect();
        assert_eq!(
            terminal_of(&diagnostics, Input::Feed),
            "note: skipped 6 pending transactions (TRN-101, TRN-102, TRN-103, 4, TRN-105, …); \
             --include-pending keeps them, flagged `!`\n"
        );
        assert_eq!(
            terminal_of(&diagnostics, Input::Statement),
            "note: skipped 6 pending transactions (1, 2, 3, 4, 5, …)\n"
        );
    }

    /// A feed's notes: skips summarized with the feed's hints and their
    /// positions in ascending order, information as `note:`, the rest as
    /// `warning:`; each record keeps what the caller put on it.
    #[test]
    fn test_report_outcomes_of_a_feed() {
        fn outcomes(diagnostics: &[ImportDiagnostic]) -> Vec<Outcome<'_>> {
            diagnostics
                .iter()
                .map(|diagnostic| Outcome {
                    diagnostic,
                    record: Diagnostic {
                        code: Some(diagnostic.code.code().to_string()),
                        account: Some("Assets:Bank".to_string()),
                        ..Diagnostic::message(diagnostic.message.clone())
                    },
                    warning: diagnostic.code != ImportCode::BalanceOmittedStale,
                })
                .collect()
        }
        let pending = |index: u32, id: &str| {
            ImportDiagnostic::new(ImportCode::Pending, format!("skipped pending {id}"))
                .at(SourceRef::transaction(index, Some(id.to_string())))
        };
        let diagnostics = [
            pending(7, "B"),
            ImportDiagnostic::new(ImportCode::BalanceOmittedStale, "stale balance"),
            pending(3, "A"),
            ImportDiagnostic::new(ImportCode::ZeroAmount, "zero")
                .at(SourceRef::transaction(5, Some("Z".to_string()))),
            ImportDiagnostic::new(ImportCode::SourceError, "the bank said no"),
        ];
        let mut err = Vec::new();
        report_outcomes(
            outcomes(&diagnostics),
            Input::Feed,
            &mut Messages::new(&mut err, None),
        );
        assert_eq!(
            String::from_utf8(err).unwrap(),
            "note: skipped 2 pending transactions (A, B); --include-pending keeps them, \
             flagged `!`\n\
             note: stale balance\n\
             note: skipped 1 zero-amount transaction (Z): they move no money\n\
             warning: the bank said no\n"
        );

        let mut err = Vec::new();
        let mut sink = CollectedDiagnostics::default();
        report_outcomes(
            outcomes(&diagnostics),
            Input::Feed,
            &mut Messages::new(&mut err, Some(&mut sink)),
        );
        assert!(err.is_empty());
        let got: Vec<(Option<&str>, Option<&str>, &str)> = sink
            .0
            .iter()
            .map(|d| (d.code.as_deref(), d.account.as_deref(), d.message.as_str()))
            .collect();
        assert_eq!(
            got,
            [
                (Some("PENDING"), Some("Assets:Bank"), "skipped pending B"),
                (Some("PENDING"), Some("Assets:Bank"), "skipped pending A"),
                (
                    Some("BALANCE_OMITTED_STALE"),
                    Some("Assets:Bank"),
                    "stale balance"
                ),
                (Some("ZERO_AMOUNT"), Some("Assets:Bank"), "zero"),
                (
                    Some("SOURCE_ERROR"),
                    Some("Assets:Bank"),
                    "the bank said no"
                ),
            ]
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
