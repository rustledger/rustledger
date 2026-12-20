//! Stats report - Show ledger statistics.

use super::{LedgerStats, OutputFormat};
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
    let mut stats = LedgerStats::default();

    for directive in directives {
        match directive {
            Directive::Transaction(txn) => {
                stats.transactions += 1;
                stats.postings += txn.postings.len();
                if stats.first_date.is_none() || Some(txn.date) < stats.first_date {
                    stats.first_date = Some(txn.date);
                }
                if stats.last_date.is_none() || Some(txn.date) > stats.last_date {
                    stats.last_date = Some(txn.date);
                }
            }
            Directive::Open(_) => stats.accounts += 1,
            Directive::Balance(_) => stats.balance_assertions += 1,
            Directive::Commodity(_) => stats.commodities += 1,
            Directive::Price(_) => stats.prices += 1,
            Directive::Pad(_) => stats.pads += 1,
            Directive::Event(_) => stats.events += 1,
            Directive::Note(_) => stats.notes += 1,
            Directive::Document(_) => stats.documents += 1,
            Directive::Query(_) => stats.queries += 1,
            Directive::Custom(_) => stats.custom += 1,
            Directive::Close(_) => {}
        }
    }

    // The one ordered key list JSON and CSV both render, so they cannot drift.
    // `serde_json::Map` would sort keys (no `preserve_order`), so JSON is joined by hand.
    let rows: [(&str, Value); 15] = [
        ("transactions", stats.transactions.into()),
        ("postings", stats.postings.into()),
        ("accounts", stats.accounts.into()),
        ("commodities", stats.commodities.into()),
        ("balance_assertions", stats.balance_assertions.into()),
        ("prices", stats.prices.into()),
        ("pads", stats.pads.into()),
        ("events", stats.events.into()),
        ("notes", stats.notes.into()),
        ("documents", stats.documents.into()),
        ("queries", stats.queries.into()),
        ("custom", stats.custom.into()),
        ("total_directives", directives.len().into()),
        ("first_date", stats.first_date.map(|d| d.to_string()).into()),
        ("last_date", stats.last_date.map(|d| d.to_string()).into()),
    ];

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
            writeln!(writer, "  Transactions:       {:>6}", stats.transactions)?;
            writeln!(writer, "  Postings:           {:>6}", stats.postings)?;
            writeln!(writer, "  Accounts:           {:>6}", stats.accounts)?;
            writeln!(writer, "  Commodities:        {:>6}", stats.commodities)?;
            writeln!(
                writer,
                "  Balance Assertions: {:>6}",
                stats.balance_assertions
            )?;
            writeln!(writer, "  Prices:             {:>6}", stats.prices)?;
            writeln!(writer, "  Pads:               {:>6}", stats.pads)?;
            writeln!(writer, "  Events:             {:>6}", stats.events)?;
            writeln!(writer, "  Notes:              {:>6}", stats.notes)?;
            writeln!(writer, "  Documents:          {:>6}", stats.documents)?;
            writeln!(writer, "  Queries:            {:>6}", stats.queries)?;
            writeln!(writer, "  Custom:             {:>6}", stats.custom)?;
            writeln!(writer)?;
            writeln!(writer, "Total Directives:     {:>6}", directives.len())?;
        }
    }

    Ok(())
}
