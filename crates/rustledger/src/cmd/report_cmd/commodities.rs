//! Commodities report - List all commodities/currencies.
//!
//! The list is every currency the ledger declares (`commodity` directives) or
//! uses anywhere `rustledger_core::visit_currencies` looks: account
//! constraints, posting units, costs and prices, balances, `price` directives,
//! and currency or amount metadata and `custom` values. It comes from
//! [`LedgerCurrencies`], the walk `report stats` counts with, so the list's
//! length is always `commodities_declared` and `currencies_used` combined
//! without double counting (#3547; this report used to walk units, balances
//! and prices on its own and missed the rest).

use super::OutputFormat;
use crate::cmd::ledger_stats::LedgerCurrencies;
use anyhow::Result;
use rustledger_core::Directive;
use std::io::Write;

/// Generate a commodities list.
pub(super) fn report_commodities<W: Write>(
    directives: &[Directive],
    format: &OutputFormat,
    writer: &mut W,
) -> Result<()> {
    let commodities: Vec<_> = LedgerCurrencies::collect(directives)
        .all()
        .into_iter()
        .collect();
    match format {
        OutputFormat::Csv => {
            writeln!(writer, "commodity")?;
            for commodity in &commodities {
                writeln!(writer, "{commodity}")?;
            }
        }
        OutputFormat::Json => {
            writeln!(writer, "[")?;
            for (i, commodity) in commodities.iter().enumerate() {
                let comma = if i < commodities.len() - 1 { "," } else { "" };
                writeln!(writer, r#"  "{commodity}"{comma}"#)?;
            }
            writeln!(writer, "]")?;
        }
        OutputFormat::Text => {
            writeln!(writer, "Commodities ({} total)", commodities.len())?;
            writeln!(writer, "{}", "=".repeat(40))?;
            writeln!(writer)?;
            for commodity in &commodities {
                writeln!(writer, "{commodity}")?;
            }
        }
    }

    Ok(())
}
