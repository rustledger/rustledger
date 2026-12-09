//! Income statement report - Income and Expenses.

use super::{NumberFormats, OutputFormat, csv_escape, currency_width, json_escape, push_padded};
use anyhow::Result;
use rust_decimal::Decimal;
use rustledger_core::{DisplayContext, Inventory};
use std::collections::BTreeMap;
use std::io::Write;

/// Generate an income statement report (Income and Expenses).
pub(super) fn report_income<W: Write>(
    balances: &rustledger_booking::Balances,
    account_types: &rustledger_core::AccountTypes,
    ctx: &DisplayContext,
    format: &OutputFormat,
    writer: &mut W,
) -> Result<()> {
    let mut income: BTreeMap<rustledger_core::Account, Inventory> = BTreeMap::new();
    let mut expenses: BTreeMap<rustledger_core::Account, Inventory> = BTreeMap::new();

    // Partition the single source-of-truth balances (see
    // `super::report_balances_of`) into income and expense sections by prefix.
    // No balance re-derivation here.
    // Route by CONFIGURED account type (honors `name_*` renames — L5: a
    // ledger with `option "name_income" "Revenue"` previously rendered an
    // EMPTY income statement here).
    use rustledger_core::AccountTypeKind as K;
    for (account, inv) in balances {
        let section = match account_types.kind(account) {
            Some(K::Income) => &mut income,
            Some(K::Expenses) => &mut expenses,
            _ => continue,
        };
        section.insert(account.clone(), inv.clone());
    }

    fn sum_by_currency(
        balances: &BTreeMap<rustledger_core::Account, Inventory>,
    ) -> BTreeMap<rustledger_core::Currency, Decimal> {
        let mut totals: BTreeMap<rustledger_core::Currency, Decimal> = BTreeMap::new();
        for inv in balances.values() {
            for pos in inv.positions() {
                *totals.entry(pos.units.currency.clone()).or_default() += pos.units.number;
            }
        }
        totals
    }

    fn collect_rows(
        section: &str,
        balances: &BTreeMap<rustledger_core::Account, Inventory>,
        ctx: &DisplayContext,
    ) -> Vec<(String, String, String, String)> {
        let mut rows = Vec::new();
        for (account, inventory) in balances {
            if inventory.is_empty() {
                continue;
            }
            for position in inventory.positions() {
                rows.push((
                    section.to_string(),
                    account.to_string(),
                    ctx.format_units_number(position.units.number, &position.units.currency),
                    position.units.currency.to_string(),
                ));
            }
        }
        rows
    }

    // The CSV and JSON rows, built only for those formats: text writes its
    // rows straight from the balances.
    let all_rows = || {
        let mut all_rows = collect_rows("Income", &income, ctx);
        all_rows.extend(collect_rows("Expenses", &expenses, ctx));
        all_rows
    };

    // Net income = -(Income) - Expenses (income is negative in double-entry)
    let income_totals = sum_by_currency(&income);
    let expense_totals = sum_by_currency(&expenses);
    let mut net_income: BTreeMap<rustledger_core::Currency, Decimal> = BTreeMap::new();
    for (currency, amount) in &income_totals {
        *net_income.entry(currency.clone()).or_default() -= amount;
    }
    for (currency, amount) in &expense_totals {
        *net_income.entry(currency.clone()).or_default() -= amount;
    }

    match format {
        OutputFormat::Csv => {
            writeln!(writer, "section,account,amount,currency")?;
            let all_rows = all_rows();
            for (section, account, amount, currency) in &all_rows {
                // `csv_escape(amount)`: with `render_commas` the formatted
                // number contains thousands separators (review catch).
                writeln!(
                    writer,
                    "{},{},{},{}",
                    section,
                    csv_escape(account),
                    csv_escape(amount),
                    currency
                )?;
            }
            for (currency, total) in &net_income {
                let total = csv_escape(&ctx.format_units_number(*total, currency));
                writeln!(writer, "Net Income,TOTAL,{total},{currency}")?;
            }
        }
        OutputFormat::Json => {
            writeln!(writer, "{{")?;
            writeln!(writer, r#"  "accounts": ["#)?;
            let all_rows = all_rows();
            for (i, (section, account, amount, currency)) in all_rows.iter().enumerate() {
                let comma = if i < all_rows.len() - 1 { "," } else { "" };
                writeln!(
                    writer,
                    r#"    {{"section": "{}", "account": "{}", "amount": "{}", "currency": "{}"}}{}"#,
                    section,
                    json_escape(account),
                    amount,
                    currency,
                    comma
                )?;
            }
            writeln!(writer, "  ],")?;
            writeln!(writer, r#"  "net_income": {{"#)?;
            let ni_vec: Vec<_> = net_income.iter().collect();
            for (i, (currency, total)) in ni_vec.iter().enumerate() {
                let comma = if i < ni_vec.len() - 1 { "," } else { "" };
                let total = ctx.format_units_number(**total, currency);
                writeln!(writer, r#"    "{currency}": "{total}"{comma}"#)?;
            }
            writeln!(writer, "  }}")?;
            writeln!(writer, "}}")?;
        }
        OutputFormat::Text => {
            fn write_section<W: Write>(
                writer: &mut W,
                title: &str,
                balances: &BTreeMap<rustledger_core::Account, Inventory>,
                ctx: &DisplayContext,
                currency_width: usize,
            ) -> Result<BTreeMap<rustledger_core::Currency, Decimal>> {
                writeln!(writer, "{title}")?;
                writeln!(writer, "{}", "-".repeat(60))?;
                // Each row laid out by hand into one reused line, its number
                // written in place ([`NumberFormats`]): `fmt` pads one `char`
                // at a time. The currency is left-aligned to the report's widest
                // (`currency_width`, one width for every section), so the
                // account column lines up on every row.
                let mut formats = NumberFormats::new(ctx);
                let mut line = String::new();
                for (account, inventory) in balances {
                    if inventory.is_empty() {
                        continue;
                    }
                    for position in inventory.positions() {
                        let currency = position.units.currency.as_str();
                        line.clear();
                        line.push_str("  ");
                        formats.push_units_right(position.units.number, currency, 12, &mut line);
                        line.push(' ');
                        push_padded(&mut line, currency, currency_width, false);
                        line.push_str("  ");
                        line.push_str(account.as_str());
                        line.push('\n');
                        writer.write_all(line.as_bytes())?;
                    }
                }
                let mut totals: BTreeMap<rustledger_core::Currency, Decimal> = BTreeMap::new();
                for inv in balances.values() {
                    for pos in inv.positions() {
                        *totals.entry(pos.units.currency.clone()).or_default() += pos.units.number;
                    }
                }
                writeln!(writer)?;
                for (currency, total) in &totals {
                    let total = ctx.format_units_number(*total, currency);
                    let currency = currency.as_str();
                    writeln!(
                        writer,
                        "  {total:>12} {currency:<currency_width$}  Total {title}"
                    )?;
                }
                writeln!(writer)?;
                Ok(totals)
            }

            let currency_width = currency_width([&income, &expenses]);
            writeln!(writer, "Income Statement")?;
            writeln!(writer, "{}", "=".repeat(60))?;
            writeln!(writer)?;

            write_section(writer, "Income", &income, ctx, currency_width)?;
            write_section(writer, "Expenses", &expenses, ctx, currency_width)?;

            writeln!(writer, "Net Income")?;
            writeln!(writer, "{}", "-".repeat(60))?;
            for (currency, total) in &net_income {
                let total = ctx.format_units_number(*total, currency);
                // Nothing follows the currency here, so it is not padded:
                // that would only leave trailing blanks.
                writeln!(writer, "  {total:>12} {currency}")?;
            }
        }
    }

    Ok(())
}
