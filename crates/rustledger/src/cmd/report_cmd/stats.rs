//! Stats report - Show ledger statistics.

use super::OutputFormat;
use crate::cmd::ledger_stats::LedgerStats;
use anyhow::Result;
use rustledger_core::Directive;
use serde_json::Value;
use std::io::Write;
use std::path::PathBuf;

/// Generate ledger statistics.
pub(super) fn report_stats<W: Write>(
    directives: &[Directive],
    file_path: &PathBuf,
    format: &OutputFormat,
    writer: &mut W,
) -> Result<()> {
    // The one computation `doctor stats` shares (#3443).
    let stats = LedgerStats::compute(directives);

    // The one ordered key list JSON and CSV both render, so they cannot drift.
    // `serde_json::Map` would sort keys (no `preserve_order`), so JSON is joined by hand.
    let rows = stats.rows();

    match format {
        OutputFormat::Json => {
            let fields: Vec<String> = rows
                .iter()
                // The key goes through `Value` so it is JSON-escaped.
                .map(|(key, value)| format!("{}:{value}", Value::from(*key)))
                .collect();
            writeln!(writer, "{{{}}}", fields.join(","))?;
        }
        OutputFormat::Csv => {
            writeln!(writer, "key,value")?;
            for (key, value) in &rows {
                match value {
                    Value::Null => writeln!(writer, "{key},")?,
                    Value::String(text) => writeln!(writer, "{key},{text}")?,
                    other => writeln!(writer, "{key},{other}")?,
                }
            }
        }
        OutputFormat::Text => {
            writeln!(writer, "Ledger Statistics")?;
            writeln!(writer, "{}", "=".repeat(40))?;
            writeln!(writer)?;
            writeln!(writer, "File: {}", file_path.display())?;
            writeln!(writer)?;
            writeln!(writer, "Date Range:")?;
            if let (Some(first), Some(last)) = (stats.first_date, stats.last_date) {
                writeln!(writer, "  First: {first}")?;
                writeln!(writer, "  Last:  {last}")?;
            }
            writeln!(writer)?;
            writeln!(writer, "Directives:")?;
            let counts = [
                ("Transactions:", stats.transactions),
                ("Postings:", stats.postings),
                ("Accounts:", stats.accounts),
                ("Commodities declared:", stats.commodities_declared),
                ("Currencies used:", stats.currencies_used),
                ("Balance Assertions:", stats.balance_assertions),
                ("Prices:", stats.prices),
                ("Pads:", stats.pads),
                ("Events:", stats.events),
                ("Notes:", stats.notes),
                ("Documents:", stats.documents),
                ("Queries:", stats.queries),
                ("Custom:", stats.custom),
            ];
            for (label, count) in counts {
                writeln!(writer, "  {label:<21} {count:>6}")?;
            }
            writeln!(writer)?;
            writeln!(
                writer,
                "{:<24}{:>6}",
                "Total Directives:", stats.total_directives
            )?;
        }
    }

    Ok(())
}
