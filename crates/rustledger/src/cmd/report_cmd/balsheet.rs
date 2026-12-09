//! Balance sheet report - Assets, Liabilities, and Equity.

use super::{NumberFormats, OutputFormat, csv_escape, currency_width, json_escape, push_padded};
use anyhow::Result;
use rust_decimal::Decimal;
use rustledger_core::{DisplayContext, Inventory};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::Write;

/// Where the balance sheet books what makes it balance: the ledger's
/// `account_current_earnings` and `account_current_conversions`, resolved
/// under the equity root.
pub(super) struct CapAccounts<'a> {
    pub current_earnings: &'a str,
    pub current_conversions: &'a str,
}

/// Generate a balance sheet report (Assets, Liabilities, Equity).
///
/// The sheet BALANCES: at cost, assets + liabilities + equity is zero. As
/// Fava's balance sheet does (`Tree.cap`), the equity section carries two
/// lines the ledger's own accounts lack: the net income of the period
/// (income and expenses, booked to `account_current_earnings`) and the
/// conversion residual that `@` price conversions leave between currencies
/// (booked to `account_current_conversions`). Each is shown only when it is
/// not zero. Over a date window the period is the window, the income
/// before it is already in `account_previous_earnings`, and the window's
/// conversion residual is already in `account_current_conversions` (the
/// clamp put both there, as beancount's `clamp_opt` does), so the line
/// computed here is zero and the account shows as the clamp booked it.
pub(super) fn report_balsheet<W: Write>(
    balances: &rustledger_booking::Balances,
    account_types: &rustledger_core::AccountTypes,
    cap: &CapAccounts<'_>,
    ctx: &DisplayContext,
    format: &OutputFormat,
    writer: &mut W,
) -> Result<()> {
    let mut assets: BTreeMap<rustledger_core::Account, Inventory> = BTreeMap::new();
    let mut liabilities: BTreeMap<rustledger_core::Account, Inventory> = BTreeMap::new();
    let mut equity: BTreeMap<rustledger_core::Account, Inventory> = BTreeMap::new();

    // Partition the single source-of-truth balances (see
    // `super::report_balances_of`) into the three balance-sheet sections by
    // account prefix. No balance re-derivation here.
    // Route by CONFIGURED account type (honors `name_*` renames — L5: a
    // ledger with `option "name_assets" "Activa"` must still fill the
    // balance sheet), never by hardcoded root prefixes.
    use rustledger_core::AccountTypeKind as K;
    let overflow = |e: rustledger_core::OverflowError| {
        anyhow::anyhow!(
            "the balance sheet's {} total is too large to represent",
            e.currency
        )
    };
    // The period's net income (Fava inserts the Income and the Expenses
    // subtrees into `account_current_earnings`), and every account's balance
    // at cost, whose residual is the conversions line.
    let mut earnings = Inventory::new();
    let mut at_cost = Inventory::new();
    for (account, inv) in balances {
        at_cost
            .merge(&inv.at_cost().map_err(overflow)?)
            .map_err(overflow)?;
        let section = match account_types.kind(account) {
            Some(K::Assets) => &mut assets,
            Some(K::Liabilities) => &mut liabilities,
            Some(K::Equity) => &mut equity,
            Some(K::Income | K::Expenses) => {
                earnings.merge(inv).map_err(overflow)?;
                continue;
            }
            None => continue,
        };
        section.insert(account.clone(), inv.clone());
    }
    let mut conversions = Inventory::new();
    for pos in at_cost.positions() {
        conversions.add(pos.neg()).map_err(overflow)?;
    }
    // Into the configured accounts, adding to whatever the ledger itself
    // booked there (as Fava's `Tree.insert` does).
    for (name, inv) in [
        (cap.current_earnings, earnings),
        (cap.current_conversions, conversions),
    ] {
        if inv.is_empty() {
            continue;
        }
        equity
            .entry(name.into())
            .or_default()
            .merge(&inv)
            .map_err(overflow)?;
    }

    // Helper to sum inventory by currency, keyed by the Currency newtype
    // so the BTreeMap insert path doesn't allocate.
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

    // Collect rows: (section, account, formatted amount, currency)
    fn collect_rows(
        section: &str,
        balances: &BTreeMap<rustledger_core::Account, Inventory>,
        ctx: &DisplayContext,
    ) -> Vec<(String, String, String, String, String)> {
        let mut rows = Vec::new();
        for (account, inventory) in balances {
            if inventory.is_empty() {
                continue;
            }
            for position in inventory.positions() {
                let cost = position
                    .cost
                    .as_ref()
                    .map(|c| format!("{c}"))
                    .unwrap_or_default();
                rows.push((
                    section.to_string(),
                    account.to_string(),
                    ctx.format_units_number(position.units.number, &position.units.currency),
                    position.units.currency.to_string(),
                    cost,
                ));
            }
        }
        rows
    }

    // The CSV and JSON rows, built only for those formats: text writes its
    // rows straight from the balances.
    let all_rows = || {
        let mut all_rows = collect_rows("Assets", &assets, ctx);
        all_rows.extend(collect_rows("Liabilities", &liabilities, ctx));
        all_rows.extend(collect_rows("Equity", &equity, ctx));
        all_rows
    };

    // Net worth = Assets - Liabilities
    let asset_totals = sum_by_currency(&assets);
    let liability_totals = sum_by_currency(&liabilities);
    let mut net_worth: BTreeMap<rustledger_core::Currency, Decimal> = asset_totals;
    for (currency, amount) in &liability_totals {
        *net_worth.entry(currency.clone()).or_default() += amount;
    }

    match format {
        OutputFormat::Csv => {
            writeln!(writer, "section,account,amount,currency,cost")?;
            let all_rows = all_rows();
            for (section, account, amount, currency, cost) in &all_rows {
                // `csv_escape(amount)`: with `render_commas` the formatted
                // number contains thousands separators (review catch).
                writeln!(
                    writer,
                    "{},{},{},{},{}",
                    section,
                    csv_escape(account),
                    csv_escape(amount),
                    currency,
                    csv_escape(cost)
                )?;
            }
            // Add net worth rows
            for (currency, total) in &net_worth {
                let total = csv_escape(&ctx.format_units_number(*total, currency));
                // Trailing comma: empty `cost` field keeps the row at the
                // header's five columns (review catch — was four wide).
                writeln!(writer, "Net Worth,TOTAL,{total},{currency},")?;
            }
        }
        OutputFormat::Json => {
            writeln!(writer, "{{")?;
            writeln!(writer, r#"  "accounts": ["#)?;
            let all_rows = all_rows();
            for (i, (section, account, amount, currency, cost)) in all_rows.iter().enumerate() {
                let comma = if i < all_rows.len() - 1 { "," } else { "" };
                writeln!(
                    writer,
                    r#"    {{"section": "{}", "account": "{}", "amount": "{}", "currency": "{}", "cost": "{}"}}{}"#,
                    section,
                    json_escape(account),
                    amount,
                    currency,
                    json_escape(cost),
                    comma
                )?;
            }
            writeln!(writer, "  ],")?;
            writeln!(writer, r#"  "net_worth": {{"#)?;
            let nw_vec: Vec<_> = net_worth.iter().collect();
            for (i, (currency, total)) in nw_vec.iter().enumerate() {
                let comma = if i < nw_vec.len() - 1 { "," } else { "" };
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
                // account column lines up on every row without a cost (and
                // the cost on every row with one; the account after a cost
                // stays ragged).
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
                        if let Some(cost) = &position.cost {
                            line.push(' ');
                            // Writing to a `String` cannot fail.
                            let _ = write!(line, "{cost}");
                        }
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

            let currency_width = currency_width([&assets, &liabilities, &equity]);
            writeln!(writer, "Balance Sheet")?;
            writeln!(writer, "{}", "=".repeat(60))?;
            writeln!(writer)?;

            write_section(writer, "Assets", &assets, ctx, currency_width)?;
            write_section(writer, "Liabilities", &liabilities, ctx, currency_width)?;
            write_section(writer, "Equity", &equity, ctx, currency_width)?;

            writeln!(writer, "Net Worth")?;
            writeln!(writer, "{}", "-".repeat(60))?;
            for (currency, total) in &net_worth {
                let total = ctx.format_units_number(*total, currency);
                // Nothing follows the currency here, so it is not padded:
                // that would only leave trailing blanks.
                writeln!(writer, "  {total:>12} {currency}")?;
            }
        }
    }

    Ok(())
}
