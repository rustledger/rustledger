//! Balances report - Show account balances.

use super::{NumberFormats, OutputFormat, csv_escape, json_escape};
use anyhow::Result;
use rustledger_core::{DisplayContext, Position};
use std::io::Write;

/// Generate a balances report from every account's balance
/// (`super::report_balances_of`).
pub(super) fn report_balances<W: Write>(
    balances: &rustledger_booking::Balances,
    account_filter: Option<&str>,
    ctx: &DisplayContext,
    format: &OutputFormat,
    writer: &mut W,
) -> Result<()> {
    // Collect the rows to show. Numbers render through the ledger's
    // DisplayContext (per-currency inferred precision, `display_precision`
    // overrides, `render_commas`) — the same context BQL output uses — so
    // `100 USD` in a 2dp ledger prints as `100.00 USD` regardless of
    // booking-arithmetic scale (U4). A row's units keep the places they have,
    // up to the most the ledger wrote for the currency
    // (`format_units_number`): a 15.5-unit lot of a commodity otherwise
    // written in whole units is `15.5`, not `16` (#3359). Each row's number is written straight
    // into the line it is shown on, its currency's format resolved once
    // ([`NumberFormats`]).
    let mut rows: Vec<(&str, &Position)> = Vec::new();
    for (account, inventory) in balances {
        if let Some(filter) = account_filter
            && !account.starts_with(filter)
        {
            continue;
        }
        if inventory.is_empty() {
            continue;
        }
        for position in inventory.positions() {
            rows.push((account, position));
        }
    }
    let mut formats = NumberFormats::new(ctx);
    // `cost` is the beancount-style lot annotation (e.g. ` {150.00 USD}`)
    // for held commodities, empty for plain currency.
    let cost_of = |position: &Position| {
        position
            .cost
            .as_ref()
            .map(|c| format_cost(c, ctx))
            .unwrap_or_default()
    };
    // The number of the row being written, and the line it is written into.
    let mut amount = String::new();
    let mut line = String::new();

    match format {
        OutputFormat::Csv => {
            writeln!(writer, "account,amount,currency,cost")?;
            for (account, position) in &rows {
                let currency = position.units.currency.as_str();
                amount.clear();
                formats.push_units(position.units.number, currency, &mut amount);
                // `csv_escape(amount)`: with `render_commas` the formatted
                // number contains thousands separators (review catch).
                writeln!(
                    writer,
                    "{},{},{},{}",
                    csv_escape(account),
                    csv_escape(&amount),
                    currency,
                    csv_escape(&cost_of(position))
                )?;
            }
        }
        OutputFormat::Json => {
            writeln!(writer, "[")?;
            for (i, (account, position)) in rows.iter().enumerate() {
                let currency = position.units.currency.as_str();
                amount.clear();
                formats.push_units(position.units.number, currency, &mut amount);
                let comma = if i < rows.len() - 1 { "," } else { "" };
                writeln!(
                    writer,
                    r#"  {{"account": "{}", "amount": "{}", "currency": "{}", "cost": "{}"}}{}"#,
                    json_escape(account),
                    amount,
                    currency,
                    json_escape(&cost_of(position)),
                    comma
                )?;
            }
            writeln!(writer, "]")?;
        }
        OutputFormat::Text => {
            writeln!(writer, "Account Balances")?;
            writeln!(writer, "{}", "=".repeat(60))?;
            writeln!(writer)?;
            let mut current_account = "";
            for (account, position) in &rows {
                line.clear();
                if *account != current_account {
                    line.push_str(account);
                    line.push('\n');
                    current_account = account;
                }
                // `  {amount:>15} {currency}`, laid out by hand: `fmt` pads
                // one `char` at a time, and the number needs no `String` of
                // its own.
                let currency = position.units.currency.as_str();
                line.push_str("  ");
                formats.push_units_right(position.units.number, currency, 15, &mut line);
                line.push(' ');
                line.push_str(currency);
                if position.cost.is_some() {
                    // A lot's label is the ledger's text (#2538).
                    line.push(' ');
                    line.push_str(&super::sanitize_display(&cost_of(position)));
                }
                line.push('\n');
                writer.write_all(line.as_bytes())?;
            }
        }
    }

    Ok(())
}

/// A lot's cost annotation, `{ 166.67 USD, 2024-01-02, "label"}`, with the
/// per-unit cost rendered through the ledger's display context as every
/// other number in the report is.
///
/// `Cost`'s `Display` prints the number at full `Decimal` precision, so an
/// AVERAGE pool's per-unit cost, 500/3, came out as
/// `166.66666666666666666666666667 USD` where BQL renders the same pool as
/// `167 USD` (#2543). The pool keeps its exact total; only the display rounds.
fn format_cost(cost: &rustledger_core::Cost, ctx: &DisplayContext) -> String {
    let date = cost.date.map(|d| format!(", {d}")).unwrap_or_default();
    let label = cost
        .label
        .as_ref()
        .map(|l| format!(", \"{}\"", rustledger_core::format::escape_string(l)))
        .unwrap_or_default();
    format!(
        "{{ {} {}{date}{label}}}",
        ctx.format_amount_number(cost.number, &cost.currency),
        cost.currency
    )
}
