//! Stats report - Show ledger statistics.

use super::{LedgerStats, OutputFormat};
use anyhow::Result;
use rustledger_core::Directive;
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

    match format {
        OutputFormat::Json => {
            let first_date = stats.first_date.map(|date| date.to_string());
            let last_date = stats.last_date.map(|date| date.to_string());
            let output = serde_json::json!({
                "transactions": stats.transactions,
                "postings": stats.postings,
                "accounts": stats.accounts,
                "commodities": stats.commodities,
                "balance_assertions": stats.balance_assertions,
                "prices": stats.prices,
                "pads": stats.pads,
                "events": stats.events,
                "notes": stats.notes,
                "documents": stats.documents,
                "queries": stats.queries,
                "custom": stats.custom,
                "total_directives": directives.len(),
                "first_date": first_date,
                "last_date": last_date,
            });
            writeln!(writer, "{output}")?;
        }
        OutputFormat::Csv => {
            writeln!(writer, "key,value")?;
            writeln!(writer, "transactions,{}", stats.transactions)?;
            writeln!(writer, "postings,{}", stats.postings)?;
            writeln!(writer, "accounts,{}", stats.accounts)?;
            writeln!(writer, "commodities,{}", stats.commodities)?;
            writeln!(writer, "balance_assertions,{}", stats.balance_assertions)?;
            writeln!(writer, "prices,{}", stats.prices)?;
            writeln!(writer, "pads,{}", stats.pads)?;
            writeln!(writer, "events,{}", stats.events)?;
            writeln!(writer, "notes,{}", stats.notes)?;
            writeln!(writer, "documents,{}", stats.documents)?;
            writeln!(writer, "queries,{}", stats.queries)?;
            writeln!(writer, "custom,{}", stats.custom)?;
            writeln!(writer, "total_directives,{}", directives.len())?;
            writeln!(
                writer,
                "first_date,{}",
                stats.first_date.map_or(String::new(), |d| d.to_string())
            )?;
            writeln!(
                writer,
                "last_date,{}",
                stats.last_date.map_or(String::new(), |d| d.to_string())
            )?;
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
