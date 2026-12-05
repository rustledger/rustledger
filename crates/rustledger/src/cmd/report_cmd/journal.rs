//! Journal report - Transaction journal/register.

use super::{OutputFormat, csv_escape, json_escape, push_padded};
use anyhow::Result;
use bigdecimal::BigDecimal;
use rust_decimal::Decimal;
use rustledger_core::{
    AmountNumberFormat, Directive, DisplayContext, OverflowError, Posting, checked_add_exact,
    decimal_from_big_exact, decimal_from_big_python_scale, push_decimal, to_bigdecimal,
};
use rustledger_ops::clamp::is_opening_summary;
use std::io::Write;

/// One currency of a [`RunningTotal`]: its number, its rendering
/// (`{number} {currency}`, the number at the ledger's display precision), and
/// where that rendering sits in the total shown.
struct Balance<'a> {
    currency: &'a str,
    /// How `currency`'s numbers are shown, resolved once from the report's
    /// [`DisplayContext`] when the currency first appears.
    format: AmountNumberFormat,
    number: Decimal,
    /// The exact total, while it needs more digits than a `Decimal` holds
    /// (`number` is then unused). See [`RunningTotal::step`].
    exact: Option<BigDecimal>,
    rendered: String,
    /// The number moved since `rendered` was made.
    stale: bool,
    /// `rendered`'s byte range in [`RunningTotal::shown`].
    start: usize,
    end: usize,
}

/// The running total (#2741): the mixed inventory of the postings the account
/// filter matched, shown as `200.00 EUR, -220.00 USD` — every currency seen,
/// sorted, zero balances dropped (hledger's mixed amount).
///
/// Each number is summed exactly and SHOWN at the ledger's display precision
/// for its currency (`DisplayContext::format_amount_number`, the path the
/// balance reports render through), as bean-query's running `balance` column
/// and Fava's journal show it: `5.33 USD` in a 2-place ledger, not
/// `5.3333333333333333333333333334 USD`, and a residue of `-1E-28` as
/// `-0.00 USD`. Only a total that is exactly zero is dropped.
///
/// The total shown is kept between rows and patched: a posting re-renders
/// the one currency it moved and splices it in place. Rendering every
/// currency on every row was two thirds of a register over hledger's
/// benchmark journal, where a row moves one currency and shows up to 26. Only
/// a currency appearing or dropping to zero rebuilds the line, from each
/// currency's kept rendering.
struct RunningTotal<'a> {
    /// How each currency's number is shown: the report surface's
    /// [`DisplayContext`].
    ctx: &'a DisplayContext,
    /// Sorted by currency, as shown.
    balances: Vec<Balance<'a>>,
    /// The total as last rendered.
    shown: String,
    /// A posting moved the total since `shown` was rendered.
    moved: bool,
    /// A currency was added or removed since: `shown` is rebuilt, not patched.
    rebuild: bool,
    /// Whether a moved currency is spliced in (`FastPath::RegisterSplice`);
    /// off, every currency is rendered again on every row.
    splice: bool,
    /// Verify mode: every spliced total is compared with a full render.
    verify: bool,
}

impl<'a> RunningTotal<'a> {
    /// An empty total, shown through `ctx`.
    fn new(ctx: &'a DisplayContext) -> Self {
        use rustledger_core::fast_paths::{self, FastPath};
        Self {
            ctx,
            balances: Vec::new(),
            shown: String::new(),
            moved: false,
            rebuild: false,
            splice: fast_paths::on(FastPath::RegisterSplice),
            verify: fast_paths::verifying(),
        }
    }

    /// Move the total by `posting` if `account_filter` matched it (every
    /// posting when there is no filter).
    fn step(
        &mut self,
        posting: &'a Posting,
        account_filter: Option<&str>,
    ) -> Result<(), OverflowError> {
        let Some(amount) = posting.amount() else {
            return Ok(());
        };
        if account_filter.is_some_and(|f| !posting.account.starts_with(f)) {
            return Ok(());
        }
        self.moved = true;
        let currency = amount.currency.as_str();
        // By address first: a loaded ledger holds each distinct currency in
        // one allocation (the cache restores one string per text, a parse
        // re-interns across files), so the currency is found by comparing
        // pointers, not text. The binary search, whose every step compared
        // two strings' bytes, was a tenth of a register over a 27-currency
        // journal. A currency not found by address (another allocation of
        // the same text, or a new one) falls through to the search, so the
        // position is the search's either way.
        let by_address = self
            .balances
            .iter()
            .position(|b| std::ptr::eq(b.currency, currency));
        let found = match by_address {
            Some(i) => Ok(i),
            None => self.balances.binary_search_by(|b| b.currency.cmp(currency)),
        };
        let i = match found {
            Ok(i) => i,
            Err(i) => {
                self.balances.insert(
                    i,
                    Balance {
                        currency,
                        format: self.ctx.amount_number_format(currency),
                        number: Decimal::ZERO,
                        exact: None,
                        rendered: String::new(),
                        stale: true,
                        start: 0,
                        end: 0,
                    },
                );
                self.rebuild = true;
                i
            }
        };
        let balance = &mut self.balances[i];
        // `Decimal`'s `+` PANICS past ±7.9e28 and ROUNDS silently near the
        // digit ceiling, so a sum it cannot hold exactly is taken over by an
        // exact `BigDecimal`: the #1240 two-tier pattern. A total that only
        // needs more digits (three-way `split_expenses` shares make
        // `-900.310000000000000000000000001`, 30 of them) is no overflow and
        // is shown (#3237). One whose MAGNITUDE no `Decimal` can hold is
        // refused, like every other balance path (see
        // `decimal_overflow_test`). The exact tier costs nothing until a sum
        // needs it, and is left as soon as the total fits a `Decimal` again,
        // so how a total is shown depends only on its value.
        let exact = match balance.exact.take() {
            None => match checked_add_exact(balance.number, amount.number) {
                Some(sum) => {
                    balance.number = sum;
                    None
                }
                None => Some(to_bigdecimal(balance.number) + to_bigdecimal(amount.number)),
            },
            Some(exact) => Some(exact + to_bigdecimal(amount.number)),
        };
        if let Some(exact) = exact {
            if let Some(number) = decimal_from_big_exact(&exact) {
                balance.number = number;
            } else if decimal_from_big_python_scale(&exact, 0).is_none() {
                return Err(OverflowError {
                    currency: amount.currency.clone(),
                });
            } else {
                balance.exact = Some(exact);
            }
        }
        if balance.exact.is_none() && balance.number.is_zero() {
            self.balances.remove(i);
            self.rebuild = true;
        } else {
            balance.stale = true;
        }
        Ok(())
    }

    /// [`step`](Self::step), then the total as shown after it.
    fn after(
        &mut self,
        posting: &'a Posting,
        account_filter: Option<&str>,
    ) -> Result<&str, OverflowError> {
        self.step(posting, account_filter)?;
        Ok(self.render())
    }

    /// The total as shown after the last [`step`](Self::step).
    fn render(&mut self) -> &str {
        if !self.moved {
            return &self.shown;
        }
        self.moved = false;
        if self.rebuild || !self.splice {
            self.rebuild = false;
            if !self.splice {
                // The splice switched off: every currency rendered again.
                for balance in &mut self.balances {
                    balance.stale = true;
                }
            }
            self.shown.clear();
            for (i, balance) in self.balances.iter_mut().enumerate() {
                if balance.stale {
                    balance.rerender();
                }
                if i > 0 {
                    self.shown.push_str(", ");
                }
                balance.start = self.shown.len();
                self.shown.push_str(&balance.rendered);
                balance.end = self.shown.len();
            }
            return &self.shown;
        }
        // Splice each re-rendered currency over its old rendering, and move
        // the ones after it by the change in length.
        // The bytes the splices so far added and removed: every later
        // rendering moved by `grown - shrunk`, which never takes a position
        // below zero, since what was removed lay before it.
        let (mut grown, mut shrunk) = (0, 0);
        for balance in &mut self.balances {
            balance.start = balance.start + grown - shrunk;
            balance.end = balance.end + grown - shrunk;
            if balance.stale {
                balance.rerender();
                self.shown
                    .replace_range(balance.start..balance.end, &balance.rendered);
                let old_len = balance.end - balance.start;
                let new_len = balance.rendered.len();
                grown += new_len.saturating_sub(old_len);
                shrunk += old_len.saturating_sub(new_len);
                balance.end = balance.start + new_len;
            }
        }
        if self.verify {
            self.verify_splice();
        }
        &self.shown
    }

    /// Verify mode: the spliced total is the one every currency rendered
    /// afresh and joined gives.
    #[cold]
    #[inline(never)]
    fn verify_splice(&self) {
        let full = self
            .balances
            .iter()
            .map(Balance::fresh)
            .collect::<Vec<_>>()
            .join(", ");
        rustledger_core::verify_assert_eq!(
            rustledger_core::fast_paths::FastPath::RegisterSplice,
            self.shown,
            full,
            "the register's spliced running total differs from a full render"
        );
    }
}

impl Balance<'_> {
    /// Render the moved number at the display precision for its currency.
    ///
    /// A total a `Decimal` holds is shown as
    /// [`DisplayContext::format_amount_number`] shows it, as every balance
    /// report's numbers are (#1750), through the currency's resolved
    /// [`AmountNumberFormat`] (one lookup per currency, not per row): rounded half-even (Python's default context, which
    /// bean-query quantizes in), padded to the precision, the sign kept on a
    /// rounded-away negative (`-0.00`), thousands separators where the
    /// surface takes them.
    ///
    /// A total kept exact (#3237) is rounded ONCE, from its exact value, to
    /// the same precision, then shown the same way. Stricter than Python,
    /// deliberately (the #1240 exact-residual tier): bean-query sums in its
    /// 28-digit context and quantizes that, rounding twice; the two differ
    /// only when the 28-digit sum lands on a half at the display precision.
    fn rerender(&mut self) {
        let mut rendered = std::mem::take(&mut self.rendered);
        rendered.clear();
        self.render_into(&mut rendered);
        self.rendered = rendered;
        self.stale = false;
    }

    /// [`Self::rerender`]'s rendering, appended to `out`.
    fn render_into(&self, out: &mut String) {
        match &self.exact {
            None => self.format.push_to(self.number, out),
            Some(exact) => push_exact(exact, self.format, out),
        }
        out.push(' ');
        out.push_str(self.currency);
    }

    /// The rendering made afresh, for verify mode's comparison.
    fn fresh(&self) -> String {
        let mut out = String::new();
        self.render_into(&mut out);
        out
    }
}

/// Append an exact total (one a `Decimal` cannot hold) at `format`'s
/// precision, as [`AmountNumberFormat::push_to`] shows a `Decimal`.
///
/// Rounded half-even in `BigDecimal`, then handed to `push_to` as the
/// `Decimal` it now fits in, so the formatting is the canonical one. What
/// still does not fit one (a total near `Decimal`'s range shown at many
/// places), or a currency with no precision, is shown as the plain digits.
fn push_exact(exact: &BigDecimal, format: AmountNumberFormat, out: &mut String) {
    let Some(dp) = format.precision() else {
        out.push_str(&exact.to_plain_string());
        return;
    };
    let rounded = exact.with_scale_round(i64::from(dp), bigdecimal::RoundingMode::HalfEven);
    match decimal_from_big_exact(&rounded) {
        // Never a zero: a total kept exact needs more than 28 digits, so it
        // is at least 1 (its fraction holds at most 28), and no sign is lost
        // to the rounding.
        Some(number) => format.push_to(number, out),
        None => out.push_str(&rounded.to_plain_string()),
    }
}

/// Generate a journal/register report.
///
/// `running` adds the running-balance column (#2741): the mixed inventory of
/// the postings `--account` matched (every posting when there is no filter),
/// shown after each posting. The totals walk the whole report before
/// `--limit` drops rows from the top, so a limited report still shows the
/// total as of each row.
///
/// Each total is summed exactly and shown at the ledger's display precision
/// (`ctx`, the surface's [`DisplayContext`]), as bean-query and Fava show the
/// running balance; see [`RunningTotal`]. A total that needs more digits than
/// a `Decimal` holds is summed exactly too (#3237).
///
/// # Errors
///
/// A running total whose magnitude is past `Decimal`'s range
/// ([`OverflowError`]), reported before anything is written, and any write
/// error.
pub(super) fn report_journal<W: Write>(
    directives: &[Directive],
    account_filter: Option<&str>,
    ctx: &DisplayContext,
    limit: Option<usize>,
    format: &OutputFormat,
    running: bool,
    title: &str,
    writer: &mut W,
) -> Result<()> {
    let mut entries: Vec<_> = directives
        .iter()
        .filter_map(|d| {
            if let Directive::Transaction(txn) = d {
                if let Some(filter) = account_filter
                    && !txn.postings.iter().any(|p| p.account.starts_with(filter))
                {
                    return None;
                }
                Some(txn)
            } else {
                None
            }
        })
        .collect();

    // Opening-balance summaries sort first among same-date rows (see
    // [`is_opening_summary`]); otherwise `sort_by_key` is stable and the
    // same-date order stays the order booking itself uses (#2093).
    entries.sort_by_key(|t| (t.date, !is_opening_summary(t)));

    // The running balances (#2741) are over the WHOLE report rather than the
    // rows `--limit` keeps: the column is the total as of each row, so a
    // limited register still shows real balances, not a subtotal of its own
    // tail. Only the postings the account filter matched move the total —
    // without a filter that is every posting.
    //
    // Each row's total is rendered as the walk reaches it and written at
    // once, so nothing per row is kept. A total past the range must still
    // refuse the report before its first byte, so a first walk only sums.
    if running {
        let mut probe = RunningTotal::new(ctx);
        for posting in entries.iter().flat_map(|t| t.postings.iter()) {
            probe.step(posting, account_filter)?;
        }
    }

    // Take the last N without reversing them. `--limit` means "the most
    // recent N", but reaching them with `.rev().take(n)` left the ROWS
    // reversed too, so adding a limit silently flipped the report from
    // oldest-first to newest-first (#2122). `sort_by_key` is stable, so the
    // same reversal also undid the file order of same-date transactions —
    // the order booking itself uses (#2093), which makes it more than
    // cosmetic. `tail` does not print its lines backwards either.
    let skip = match limit {
        Some(n) => entries.len().saturating_sub(n),
        None => 0,
    };
    let (hidden, entries_to_show) = entries.split_at(skip);

    // The rows `--limit` dropped still move the total.
    let mut totals = RunningTotal::new(ctx);
    if running {
        for posting in hidden.iter().flat_map(|t| t.postings.iter()) {
            totals.step(posting, account_filter)?;
        }
    }

    // A register is one line per posting, each written as it is reached:
    // `run` buffers stdout for every report (`REPORT_BUFFER`), so they are
    // not one `write` syscall each.

    match format {
        OutputFormat::Csv => {
            if running {
                writeln!(
                    writer,
                    "date,flag,payee,narration,account,amount,currency,running_total"
                )?;
            } else {
                writeln!(writer, "date,flag,payee,narration,account,amount,currency")?;
            }
            for txn in entries_to_show {
                let payee = txn.payee.as_deref().unwrap_or("");
                for posting in &txn.postings {
                    let col = if running {
                        totals.after(posting, account_filter)?
                    } else {
                        ""
                    };
                    let (amount, currency) = if let Some(amt) = posting.amount() {
                        (amt.number.to_string(), amt.currency.to_string())
                    } else {
                        (String::new(), String::new())
                    };
                    // The running total is a mixed amount (`200.00 EUR,
                    // -220.00 USD`), so it carries a comma and is escaped.
                    let running_col = if running {
                        format!(",{}", csv_escape(col))
                    } else {
                        String::new()
                    };
                    writeln!(
                        writer,
                        "{},{},{},{},{},{},{}{}",
                        txn.date,
                        txn.flag,
                        csv_escape(payee),
                        csv_escape(&txn.narration),
                        csv_escape(&posting.account),
                        amount,
                        currency,
                        running_col
                    )?;
                }
            }
        }
        OutputFormat::Json => {
            writeln!(writer, "[")?;
            for (i, txn) in entries_to_show.iter().enumerate() {
                let payee = txn.payee.as_deref().unwrap_or("");
                let comma = if i < entries_to_show.len() - 1 {
                    ","
                } else {
                    ""
                };
                writeln!(writer, "  {{")?;
                writeln!(writer, r#"    "date": "{}","#, txn.date)?;
                writeln!(writer, r#"    "flag": "{}","#, txn.flag)?;
                writeln!(writer, r#"    "payee": "{}","#, json_escape(payee))?;
                writeln!(
                    writer,
                    r#"    "narration": "{}","#,
                    json_escape(&txn.narration)
                )?;
                writeln!(writer, r#"    "postings": ["#)?;
                for (j, posting) in txn.postings.iter().enumerate() {
                    let col = if running {
                        totals.after(posting, account_filter)?
                    } else {
                        ""
                    };
                    let pcomma = if j < txn.postings.len() - 1 { "," } else { "" };
                    let (amount, currency) = if let Some(amt) = posting.amount() {
                        (amt.number.to_string(), amt.currency.to_string())
                    } else {
                        (String::new(), String::new())
                    };
                    let running_col = if running {
                        format!(r#", "running_total": "{}""#, json_escape(col))
                    } else {
                        String::new()
                    };
                    writeln!(
                        writer,
                        r#"      {{"account": "{}", "amount": "{}", "currency": "{}"{running_col}}}{}"#,
                        json_escape(&posting.account),
                        amount,
                        currency,
                        pcomma
                    )?;
                }
                writeln!(writer, "    ]")?;
                writeln!(writer, "  }}{comma}")?;
            }
            writeln!(writer, "]")?;
        }
        OutputFormat::Text => {
            writeln!(writer, "{title}")?;
            writeln!(writer, "{}", "=".repeat(80))?;
            writeln!(writer)?;

            // The currency column widens to the longest one shown, so the
            // running total's `|` lines up down the register.
            let currency_width = entries_to_show
                .iter()
                .flat_map(|t| t.postings.iter())
                .filter_map(|p| p.amount())
                .map(|a| a.currency.as_str().chars().count())
                .max()
                .unwrap_or(3);

            // Reused for every posting line.
            let mut number = String::new();
            let mut line = String::new();
            for txn in entries_to_show {
                let payee = txn.payee.as_ref().map_or("", |p| p.as_str());
                let narration = txn.narration.as_str();
                let desc = if payee.is_empty() {
                    narration.to_string()
                } else {
                    format!("{payee} | {narration}")
                };
                // The ledger's text, shown on a terminal (#2538).
                let desc = super::sanitize_display(&desc);
                writeln!(writer, "{} {} {}", txn.date, txn.flag, desc)?;

                for posting in &txn.postings {
                    if running {
                        let col = totals.after(posting, account_filter)?;
                        number.clear();
                        let currency = match posting.amount() {
                            Some(amount) => {
                                push_decimal(amount.number, &mut number);
                                amount.currency.as_str()
                            }
                            None => "",
                        };
                        // `  {:50} {:>12} {:<width$} | `, padded by hand:
                        // `fmt` writes padding one `char` at a time.
                        line.clear();
                        line.push_str("  ");
                        push_padded(&mut line, posting.account.as_str(), 50, false);
                        line.push(' ');
                        push_padded(&mut line, &number, 12, true);
                        line.push(' ');
                        push_padded(&mut line, currency, currency_width, false);
                        line.push_str(" | ");
                        // `trim_end` of the whole line: an empty total would
                        // otherwise leave the separator's trailing space on
                        // it. Trimming the line's two parts is the same thing
                        // without copying the total into it.
                        let total = col.trim_end();
                        if total.is_empty() {
                            writer.write_all(line.trim_end().as_bytes())?;
                        } else {
                            writer.write_all(line.as_bytes())?;
                            writer.write_all(total.as_bytes())?;
                        }
                        writer.write_all(b"\n")?;
                    } else {
                        // `  {:50} {:>12} {}` (`  {:50}` with no amount), padded
                        // by hand like the running register's lines.
                        line.clear();
                        line.push_str("  ");
                        push_padded(&mut line, posting.account.as_str(), 50, false);
                        if let Some(amount) = posting.amount() {
                            number.clear();
                            push_decimal(amount.number, &mut number);
                            line.push(' ');
                            push_padded(&mut line, &number, 12, true);
                            line.push(' ');
                            line.push_str(amount.currency.as_str());
                        }
                        line.push('\n');
                        writer.write_all(line.as_bytes())?;
                    }
                }
                writeln!(writer)?;
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustledger_core::Amount;
    use std::collections::BTreeMap;

    /// The running column as it was rendered before it was patched in place:
    /// every non-zero currency, sorted, `{number} {currency}` with the number
    /// at `ctx`'s precision, joined.
    fn naive(totals: &BTreeMap<String, Decimal>, ctx: &DisplayContext) -> String {
        totals
            .iter()
            .map(|(currency, number)| {
                format!("{} {currency}", ctx.format_amount_number(*number, currency))
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// Drift guard for the spliced column: after every posting of a sequence
    /// that grows and shrinks renderings, adds currencies before, between and
    /// after the others, and drops them to zero (and brings them back), the
    /// patched total is exactly the one rendered from scratch.
    #[test]
    fn test_running_total_render_matches_a_full_render_after_every_posting() {
        let currencies = ["USD", "AA", "ZZZZ", "EUR", "B", "CHF"];
        let numbers = [
            "1",
            "-1",
            "123.45",
            "-0.05",
            "99999.999",
            "-123.45",
            "0.5",
            "-99999.999",
            "7",
        ];
        let mut postings = Vec::new();
        // A deterministic walk that revisits each currency with different
        // magnitudes, so the same total crosses zero and changes length.
        for step in 0..400usize {
            let currency = currencies[(step * 7 + step / 5) % currencies.len()];
            let number: Decimal = numbers[(step * 3 + step / 7) % numbers.len()]
                .parse()
                .unwrap();
            postings.push(Posting::new("Assets:X", Amount::new(number, currency)));
        }
        // Bring every currency back to zero at the end, one at a time.
        let mut expected: BTreeMap<String, Decimal> = BTreeMap::new();
        for p in &postings {
            let a = p.amount().unwrap();
            *expected.entry(a.currency.to_string()).or_default() += a.number;
        }
        for (currency, number) in &expected {
            postings.push(Posting::new(
                "Assets:X",
                Amount::new(-number, currency.as_str()),
            ));
        }

        // Each currency shown at the precision its numbers make it, as a
        // loaded ledger's context would: renderings change length as totals
        // move, and some round.
        let mut ctx = DisplayContext::new();
        for p in &postings {
            let a = p.amount().unwrap();
            ctx.update(a.number, &a.currency);
        }
        let mut totals = RunningTotal::new(&ctx);
        let mut model: BTreeMap<String, Decimal> = BTreeMap::new();
        let mut saw_zero_crossing = false;
        for p in &postings {
            let a = p.amount().unwrap();
            let total = model.entry(a.currency.to_string()).or_default();
            *total += a.number;
            if total.is_zero() {
                model.remove(a.currency.as_str());
                saw_zero_crossing = true;
            }
            assert_eq!(totals.after(p, None).unwrap(), naive(&model, &ctx));
        }
        assert!(saw_zero_crossing);
        assert_eq!(totals.render(), "");
    }

    /// A posting the account filter skips leaves the column as it was, and
    /// so does a posting without an amount.
    #[test]
    fn test_running_total_after_skipped_posting_is_unchanged() {
        let bank = Posting::new("Assets:Bank", Amount::new(Decimal::from(5), "USD"));
        let food = Posting::new("Expenses:Food", Amount::new(Decimal::from(-5), "USD"));
        let elided = Posting::auto("Assets:Bank");
        let ctx = DisplayContext::new();
        let mut totals = RunningTotal::new(&ctx);
        assert_eq!(totals.after(&bank, Some("Assets")).unwrap(), "5 USD");
        assert_eq!(totals.after(&food, Some("Assets")).unwrap(), "5 USD");
        assert_eq!(totals.after(&elided, Some("Assets")).unwrap(), "5 USD");
        assert_eq!(totals.after(&food, None).unwrap(), "");
    }

    #[test]
    fn test_push_padded_matches_fmt_padding() {
        for s in [
            "",
            "USD",
            "Assets:Bank",
            "élan",
            "exactly-twelve",
            "-1234567.89",
        ] {
            for width in [0, 3, 12, 50, 64, 65, 150] {
                let mut left = String::new();
                push_padded(&mut left, s, width, false);
                assert_eq!(left, format!("{s:width$}"));
                let mut right = String::new();
                push_padded(&mut right, s, width, true);
                assert_eq!(right, format!("{s:>width$}"));
            }
        }
    }

    fn posting(account: &str, number: &str, currency: &str) -> Posting {
        Posting::new(account, Amount::new(number.parse().unwrap(), currency))
    }

    /// A context showing each currency at a fixed number of places, as
    /// `option "display_precision"` sets it.
    fn fixed(precisions: &[(&str, u32)]) -> DisplayContext {
        let mut ctx = DisplayContext::new();
        for (currency, dp) in precisions {
            ctx.set_fixed_precision(currency, *dp);
        }
        ctx
    }

    /// The running total is shown at the display precision, rounded
    /// half-even as Python's default context rounds (bean-query 0.2.0 shows
    /// a `0.125 USD` balance as `0.12 USD` and `-0.115 USD` as `-0.12 USD`),
    /// padded, and a negative that rounds away keeps its sign.
    #[test]
    fn test_running_total_is_shown_at_the_display_precision_half_even() {
        let postings = [
            posting("A", "0.125", "USD"),
            posting("A", "0.01", "USD"),
            posting("A", "-0.25", "USD"),
            posting("A", "1", "USD"),
            posting("A", "-0.8849", "USD"),
            posting("A", "-0.0000000000000000000000000001", "USD"),
        ];
        let expected = [
            "0.12 USD",  // 0.125: half to even
            "0.14 USD",  // 0.135: half to even
            "-0.12 USD", // -0.115: half to even
            "0.88 USD",  // 0.885
            "0.00 USD",  // 0.0001
            "0.00 USD",  // 0.0000999...9
        ];
        let ctx = fixed(&[("USD", 2)]);
        let mut totals = RunningTotal::new(&ctx);
        for (p, want) in postings.iter().zip(expected) {
            assert_eq!(totals.after(p, None).unwrap(), want);
        }
        // A residue below the precision: `-0.00`, as bean-query shows it.
        let mut totals = RunningTotal::new(&ctx);
        assert_eq!(
            totals
                .after(
                    &posting("A", "-0.0000000000000000000000000001", "USD"),
                    None
                )
                .unwrap(),
            "-0.00 USD"
        );
    }

    /// #3237: a total that needs more digits than a `Decimal` holds is summed
    /// exactly, spliced among the other currencies like any other rendering,
    /// and goes back to a `Decimal` once it fits one. Shown at 27 places it
    /// is every digit of the exact sum; at 2 it is rounded ONCE from that
    /// sum, like any other total.
    #[test]
    fn test_running_total_needing_more_digits_is_summed_exactly() {
        let third = "300.10333333333333333333333333";
        let postings = [
            posting("Assets:Cash", "1.5", "EUR"),
            posting("Income:Pay", "-38.59", "USD"),
            posting("Expenses:A", "12.863333333333333333333333333", "USD"),
            posting("Expenses:B", "12.863333333333333333333333333", "USD"),
            posting("Expenses:C", "12.863333333333333333333333333", "USD"),
            posting("Income:Pay", "-900.31", "USD"),
            posting("Expenses:A", third, "USD"),
            posting("Expenses:B", third, "USD"),
            posting("Expenses:C", third, "USD"),
            posting("Assets:Cash", "2", "ZAR"),
        ];
        let every_digit = [
            "1.5 EUR",
            "1.5 EUR, -38.590000000000000000000000000 USD",
            "1.5 EUR, -25.726666666666666666666666667 USD",
            "1.5 EUR, -12.863333333333333333333333334 USD",
            "1.5 EUR, -0.000000000000000000000000001 USD",
            // 30 significant digits from here: kept exact, every digit shown
            // (bean-query rounds at 28: `-900.310000000000000000000000000`).
            "1.5 EUR, -900.310000000000000000000000001 USD",
            "1.5 EUR, -600.206666666666666666666666671 USD",
            "1.5 EUR, -300.103333333333333333333333341 USD",
            // A `Decimal` again.
            "1.5 EUR, -0.000000000000000000000000011 USD",
            "1.5 EUR, -0.000000000000000000000000011 USD, 2 ZAR",
        ];
        let ctx = fixed(&[("EUR", 1), ("USD", 27), ("ZAR", 0)]);
        let mut totals = RunningTotal::new(&ctx);
        for (p, want) in postings.iter().zip(every_digit) {
            assert_eq!(totals.after(p, None).unwrap(), want);
        }

        let two_places = [
            "1.5 EUR",
            "1.5 EUR, -38.59 USD",
            "1.5 EUR, -25.73 USD",
            "1.5 EUR, -12.86 USD",
            "1.5 EUR, -0.00 USD",
            // Exact from here.
            "1.5 EUR, -900.31 USD",
            "1.5 EUR, -600.21 USD",
            "1.5 EUR, -300.10 USD",
            "1.5 EUR, -0.00 USD",
            "1.5 EUR, -0.00 USD, 2 ZAR",
        ];
        let ctx = fixed(&[("EUR", 1), ("USD", 2), ("ZAR", 0)]);
        let mut totals = RunningTotal::new(&ctx);
        for (p, want) in postings.iter().zip(two_places) {
            assert_eq!(totals.after(p, None).unwrap(), want);
        }
    }

    /// An exact total rounds half-even from its exact value.
    #[test]
    fn test_running_total_exact_tier_rounds_half_even_once() {
        let ctx = fixed(&[("USD", 2)]);
        let base = "123456789012345678901234567";
        // Each sum needs 30 significant digits, so is kept exact.
        for (cents, want) in [
            ("0.875", "123456789012345678901234567.88 USD"),
            ("0.885", "123456789012345678901234567.88 USD"),
            ("0.88500000001", "123456789012345678901234567.89 USD"),
            ("-0.115", "123456789012345678901234566.88 USD"),
        ] {
            let postings = [posting("A", base, "USD"), posting("A", cents, "USD")];
            let mut totals = RunningTotal::new(&ctx);
            totals.after(&postings[0], None).unwrap();
            assert_eq!(totals.after(&postings[1], None).unwrap(), want, "{cents}");
            assert!(totals.balances[0].exact.is_some(), "{cents}: kept exact");
        }
    }

    /// An exact total that comes back to zero is dropped, like a `Decimal`
    /// one.
    #[test]
    fn test_running_total_exact_total_back_to_zero_is_dropped() {
        let big = "123456789012345678.0123456789";
        let postings = [
            posting("A", big, "USD"),
            posting("A", "0.000000000001", "USD"),
            posting("A", &format!("-{big}"), "USD"),
            posting("A", "-0.000000000001", "USD"),
        ];
        let expected = [
            format!("{big} USD"),
            // 30 digits: kept exact.
            "123456789012345678.012345678901 USD".to_string(),
            "0.000000000001 USD".to_string(),
            String::new(),
        ];
        let ctx = DisplayContext::new();
        let mut totals = RunningTotal::new(&ctx);
        for (p, want) in postings.iter().zip(expected) {
            assert_eq!(totals.after(p, None).unwrap(), want);
        }
        assert!(totals.balances.is_empty());
    }

    /// A total whose magnitude is past `Decimal`'s range is refused, not
    /// kept exact.
    #[test]
    fn test_running_total_past_the_range_is_an_overflow() {
        let ctx = DisplayContext::new();
        let mut totals = RunningTotal::new(&ctx);
        let big = posting("A", "40000000000000000000000000000", "USD");
        totals.after(&big, None).unwrap();
        assert!(totals.after(&big, None).is_err());
    }
}
