//! Holdings report - Investment holdings with cost basis.

use super::{NumberFormats, OutputFormat, csv_escape, json_escape, push_padded};
use anyhow::{Result, anyhow};
use rust_decimal::Decimal;
use rustledger_core::{AccountTypeKind, Currency, DisplayContext};
use std::collections::BTreeMap;
use std::io::Write;

/// Generate a holdings report with cost basis, from every account's balance
/// (`super::report_balances_of`, the inventories the other balance reports
/// read) rather than a re-summing of postings.
///
/// One row per account, units currency and cost currency, as bean-query's
/// `GROUP BY account, currency, cost_currency` gives: lots of one commodity
/// held at costs in different currencies are separate rows, never one sum of
/// numbers in different currencies (#3458). A position held without a cost
/// is its own row, its cost basis the units themselves.
///
/// Assets and Liabilities accounts are listed, as Fava's holdings report
/// lists them (`WHERE account_sortkey(account) ~ "^[01]"`): a position at
/// cost in Liabilities (a short option) is a row with its negative units and
/// cost basis (#3578). Rows are in Fava's `ORDER BY account_sortkey(account)`
/// order, every Assets account before every Liabilities account, whatever
/// the two roots are named.
///
/// # Errors
///
/// When a lot's `units × cost`, or a row's running total, leaves
/// `rust_decimal`'s range: there is no exact figure to show, and a clamped
/// one would be shown as exact.
pub(super) fn report_holdings<W: Write>(
    balances: &rustledger_booking::Balances,
    account_types: &rustledger_core::AccountTypes,
    account_filter: Option<&str>,
    ctx: &DisplayContext,
    format: &OutputFormat,
    writer: &mut W,
) -> Result<()> {
    let overflow = |currency: &str| {
        anyhow!("the holdings report's {currency} total is too large to represent")
    };
    // (account sort index, account) -> (units currency, cost currency) ->
    // units. `None` is a position held without a cost. The sort index puts
    // the Assets rows before the Liabilities rows under renamed roots too.
    let mut holdings: BTreeMap<(u8, &rustledger_core::Account), BTreeMap<_, Decimal>> =
        BTreeMap::new();
    // The cost basis of each costed row: (account, units currency) -> cost
    // currency -> total, from the canonical (checked) `Inventory::book_value`.
    let mut book_values = BTreeMap::new();
    for (account, inventory) in balances {
        if let Some(filter) = account_filter
            && !account.starts_with(filter)
        {
            continue;
        }
        // The configured Assets and Liabilities roots, not hardcoded
        // prefixes (L5): Fava's `account_sortkey(account) ~ "^[01]"`.
        if !matches!(
            account_types.kind(account),
            Some(AccountTypeKind::Assets | AccountTypeKind::Liabilities)
        ) {
            continue;
        }
        let rows = holdings
            .entry((account_types.sort_index(account), account))
            .or_default();
        for position in inventory.positions() {
            let units = &position.units;
            let cost_currency: Option<&Currency> = position.cost.as_ref().map(|c| &c.currency);
            if cost_currency.is_some() && !book_values.contains_key(&(account, &units.currency)) {
                let totals = inventory
                    .book_value(&units.currency)
                    .map_err(|e| overflow(&e.currency))?;
                book_values.insert((account, &units.currency), totals);
            }
            let held = rows.entry((&units.currency, cost_currency)).or_default();
            *held = held
                .checked_add(units.number)
                .ok_or_else(|| overflow(&units.currency))?;
        }
    }

    // Collect rows: (account, units, currency, cost basis, cost currency).
    // Units and cost basis render through the ledger's DisplayContext so
    // precision follows ledger convention, not booking-arithmetic scale (U4).
    // Units keep the places they have, up to the most the ledger wrote for
    // the commodity (`format_units_number`): 25.5 VTI in a ledger of whole
    // VTI is `25.5`, not `26` (#3359). The cost basis is money, at the
    // display precision.
    let mut formats = NumberFormats::new(ctx);
    let mut rows: Vec<(String, String, String, String, String)> = Vec::new();
    for (&(_, account), held) in &holdings {
        for (&(currency, cost_currency), units) in held {
            if units.is_zero() {
                continue;
            }
            // A costed row is worth its lots' book value in the cost
            // currency; an uncosted one is the units themselves.
            let (cost_basis, cost_currency) = match cost_currency {
                Some(cost_currency) => {
                    let total = book_values
                        .get(&(account, currency))
                        .and_then(|totals| totals.get(cost_currency))
                        .copied()
                        .ok_or_else(|| overflow(cost_currency))?;
                    (total, cost_currency)
                }
                None => (*units, currency),
            };
            let mut units_shown = String::new();
            formats.push_units(*units, currency, &mut units_shown);
            let mut cost_basis_shown = String::new();
            formats.push(cost_basis, cost_currency, &mut cost_basis_shown);
            rows.push((
                account.to_string(),
                units_shown,
                currency.to_string(),
                cost_basis_shown,
                cost_currency.to_string(),
            ));
        }
    }

    match format {
        OutputFormat::Csv => {
            writeln!(writer, "account,units,currency,cost_basis,cost_currency")?;
            for (account, units, currency, cost_basis, cost_currency) in &rows {
                // `csv_escape` on the numeric fields: with `render_commas`
                // they contain thousands separators (review catch).
                writeln!(
                    writer,
                    "{},{},{},{},{}",
                    csv_escape(account),
                    csv_escape(units),
                    currency,
                    csv_escape(cost_basis),
                    cost_currency
                )?;
            }
        }
        OutputFormat::Json => {
            writeln!(writer, "[")?;
            for (i, (account, units, currency, cost_basis, cost_currency)) in
                rows.iter().enumerate()
            {
                let comma = if i < rows.len() - 1 { "," } else { "" };
                writeln!(
                    writer,
                    r#"  {{"account": "{}", "units": "{}", "currency": "{}", "cost_basis": "{}", "cost_currency": "{}"}}{}"#,
                    json_escape(account),
                    units,
                    currency,
                    cost_basis,
                    cost_currency,
                    comma
                )?;
            }
            writeln!(writer, "]")?;
        }
        OutputFormat::Text => {
            writeln!(writer, "Holdings")?;
            writeln!(writer, "{}", "=".repeat(80))?;
            writeln!(writer)?;
            writeln!(
                writer,
                "{:50} {:>12} {:>6} {:>12} {:>6}",
                "Account", "Units", "Curr", "Cost Basis", "Curr"
            )?;
            writeln!(writer, "{}", "-".repeat(80))?;

            // `{account:50} {units:>12} {currency:>6} {cost_basis:>12}
            // {cost_currency:>6}`, laid out by hand into one reused line:
            // `fmt` pads one `char` at a time.
            let mut line = String::new();
            for (account, units, currency, cost_basis, cost_currency) in &rows {
                line.clear();
                push_padded(&mut line, account, 50, false);
                line.push(' ');
                push_padded(&mut line, units, 12, true);
                line.push(' ');
                push_padded(&mut line, currency, 6, true);
                line.push(' ');
                push_padded(&mut line, cost_basis, 12, true);
                line.push(' ');
                push_padded(&mut line, cost_currency, 6, true);
                line.push('\n');
                writer.write_all(line.as_bytes())?;
            }
        }
    }

    Ok(())
}
