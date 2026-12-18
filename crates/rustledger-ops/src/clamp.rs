//! Clamp directives to a date range, summarizing pre-range balances.
//!
//! Typed port of the JSON-based `clamp_entries` (`rustledger-ffi-wasi`). Operates
//! on booked core [`Directive`]s instead of `serde_json::Value`, which removes
//! the posting/cost JSON parsing the old version had to do. See
//! rustledger/rustledger#1401.

use std::collections::{BTreeMap, HashMap};

use rustledger_booking::{BookingEngine, BookingError};
use rustledger_core::{
    AccountTypes, Amount, BookingMethod, CostSpec, Decimal, Directive, IncompleteAmount, NaiveDate,
    OrderedBalance, OverflowError, Position, Posting, Span, Spanned, Transaction,
};

/// Ledger configuration for clamp's synthesized summaries (#1806).
///
/// Two things clamp used to hardcode, both broken on a ledger that renames
/// its roots or sets `account_previous_*`, and the booking method the
/// opening balances are realized with:
///
/// - **Classification** — which accounts are balance-sheet (carried forward
///   as opening balances) vs income-statement (rolled into earnings). Uses
///   the canonical [`AccountTypes`] rather than matching root strings, so a
///   `option "name_assets" "Activa"` ledger classifies its accounts instead
///   of silently summarizing nothing.
/// - **Summary account names** — the contra leg of the opening-balance
///   transaction (`account_previous_balances`), the earnings rollup
///   target (`account_previous_earnings`), and the account and currency of
///   the conversions entry booked at the window's end
///   (`account_current_conversions`, `conversion_currency`).
/// - **Booking method** — the ledger's effective `booking_method`
///   (`Ledger::booking_method`), for accounts whose `open` declares none.
///
/// [`Default`] reproduces beancount's defaults (and rledger's prior
/// hardcoded behavior), so a caller with no ledger options in hand — e.g.
/// the builder free `clamp` over a bare directive list — gets exactly what
/// it got before this config existed.
#[derive(Debug, Clone)]
pub struct ClampAccounts {
    /// Root-name classifier (config-aware; never matches root strings).
    pub types: AccountTypes,
    /// Contra account for synthesized opening balances
    /// (`account_previous_balances`).
    pub previous_balances: String,
    /// Rollup target for pre-window Income/Expenses P&L
    /// (`account_previous_earnings`).
    pub previous_earnings: String,
    /// The ledger's effective booking method, which the history before the
    /// window is realized with (see [`BookingEngine::for_ledger`]).
    pub booking_method: BookingMethod,
    /// Where the window's conversion residual is booked at its end
    /// (`account_current_conversions`), as beancount's `clamp_opt` books it.
    pub current_conversions: String,
    /// The currency the conversions entry prices its postings in
    /// (`conversion_currency`, `NOTHING` unless the ledger sets it).
    pub conversion_currency: String,
}

impl Default for ClampAccounts {
    fn default() -> Self {
        Self {
            types: AccountTypes::default(),
            previous_balances: "Equity:Opening-Balances".to_string(),
            previous_earnings: "Equity:Earnings:Previous".to_string(),
            booking_method: BookingMethod::default(),
            current_conversions: "Equity:Conversions:Current".to_string(),
            conversion_currency: "NOTHING".to_string(),
        }
    }
}

/// Why the history before the window cannot be summarized.
#[derive(Debug, Clone)]
pub enum ClampError {
    /// A balance, its cost, or the earnings roll-up cannot be held in a
    /// `Decimal` (#1863).
    Overflow(OverflowError),
    /// A transaction before the window cannot be realized: the ledger does
    /// not book.
    Booking(BookingError),
}

impl std::fmt::Display for ClampError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Overflow(e) => e.fmt(f),
            Self::Booking(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for ClampError {}

impl From<OverflowError> for ClampError {
    fn from(e: OverflowError) -> Self {
        Self::Overflow(e)
    }
}

impl From<BookingError> for ClampError {
    fn from(e: BookingError) -> Self {
        Self::Booking(e)
    }
}

/// Build a [`Position`] from a booked posting's units + optional cost spec.
///
/// Delegates to the canonical [`Position::from_posting`] (→
/// `CostSpec::resolve`), which handles every `CostNumber` variant. The
/// previous hand-rolled per-unit ladder here had no `Compound` arm and
/// silently summarized compound-cost lots as cost-less, destroying their
/// basis in the clamped opening balance (L2). `date` is the posting's
/// transaction date — `resolve` uses it to fill lot dates the spec omits,
/// matching how the booking engine, query engine, and reports build lots.
fn posting_position(units: &Amount, cost: Option<&CostSpec>, date: NaiveDate) -> Position {
    Position::from_posting(units, cost, date)
}

/// A synthesized posting (used for summary/earnings transactions).
fn synthetic_posting(
    account: &str,
    number: Decimal,
    currency: &rustledger_core::Currency,
    cost: Option<CostSpec>,
) -> Spanned<Posting> {
    Spanned::new(
        Posting {
            account: account.into(),
            units: Some(IncompleteAmount::from(Amount {
                number,
                currency: currency.clone(),
            })),
            cost: cost.map(Box::new),
            price: None,
            flag: None,
            meta: Default::default(),
            comments: rustledger_core::PostingComments::new(),
            booking: Default::default(),
            solved: rustledger_core::SolvedNumbers::NONE,
        },
        Span::ZERO,
    )
}

fn synthetic_transaction(date: NaiveDate, postings: Vec<Spanned<Posting>>) -> Directive {
    Directive::Transaction(Transaction {
        date,
        flag: 'S',
        payee: None,
        narration: "Opening balance".into(),
        extras: rustledger_core::TransactionExtras::new(),
        meta: Default::default(),
        postings,
    })
}

/// Whether a transaction is a clamp-synthesized opening-balance summary.
///
/// The shape `synthetic_transaction` writes: what a windowed report shows
/// for the history before the window. Recognized by the flag and narration
/// — the only durable shape a later stage sees, since `clamp_indexed`'s
/// provenance (`None` for synthesized) is dropped when the directives are
/// flattened. A user-authored row of exactly that shape is answered `true`
/// too, which costs it nothing but its position.
#[must_use]
pub fn is_opening_summary(txn: &Transaction) -> bool {
    txn.flag == 'S' && txn.narration.as_str() == "Opening balance"
}

/// One opening-balance transaction for an account's balance, `positions` in
/// beancount's inventory order. `contra` is the balancing account
/// (`ClampAccounts::previous_balances`).
///
/// The postings are the canonical summary's
/// ([`rustledger_core::summary::opening_summary_postings`], shared with BQL's
/// `OPEN ON`): per position, the position naming its lot, then its cost
/// amount negated on `contra`, as beancount's `clamp_opt` writes them. A held
/// lot's contra leg is its weight in the cost currency, so the transaction
/// balances by weight (#1656) without booking a lot on `contra`, which failed
/// once `contra` held the commodity without a cost (#3236).
///
/// # Errors
///
/// [`OverflowError`] when a lot's cost amount leaves the `Decimal` range.
fn summary_transaction(
    account: &str,
    positions: &[Position],
    date: NaiveDate,
    contra: &str,
) -> Result<Directive, OverflowError> {
    let postings = rustledger_core::summary::opening_summary_postings(account, positions, contra)?
        .into_iter()
        .map(|posting| Spanned::new(posting, Span::ZERO))
        .collect();
    Ok(synthetic_transaction(date, postings))
}

/// Close Income/Expenses P&L totals to the earnings account, balanced
/// against the opening-balances contra. `earnings` is
/// `ClampAccounts::previous_earnings`; `contra` is
/// `ClampAccounts::previous_balances` (the same account the opening-balance
/// summaries balance against, so the two summary transactions net to zero
/// on that account). `pnl` is in beancount's order (see [`pnl_totals`]).
fn earnings_transaction(
    pnl: &[Position],
    date: NaiveDate,
    earnings: &str,
    contra: &str,
) -> Option<Directive> {
    let mut postings = Vec::new();
    for position in pnl {
        let units = &position.units;
        postings.push(synthetic_posting(
            earnings,
            units.number,
            &units.currency,
            None,
        ));
        postings.push(synthetic_posting(
            contra,
            -units.number,
            &units.currency,
            None,
        ));
    }
    if postings.is_empty() {
        return None;
    }
    Some(synthetic_transaction(date, postings))
}

/// The pre-`begin` Income/Expenses P&L: what [`earnings_transaction`] rolls
/// into `account_previous_earnings`.
///
/// beancount's `transfer_balances`, in exact arithmetic: each
/// income-statement account's balance (`balances`, by account name), in
/// account order, moved at cost into one [`OrderedBalance`], so the totals
/// keep beancount's scale and order. A currency whose balance returns to
/// zero is dropped and comes back with the scale of the postings after it:
/// `2.500 USD` earned and refunded, then `-3 USD` earned, rolls up `-3`,
/// where a sum padded to the widest scale seen gave `-3.000`.
///
/// The sum is EXACT and rounded once, so it cannot depend on the order the
/// terms are visited. It used to fold each account's running balance out of
/// a std `HashMap`: `rust_decimal` rounds a sum that needs more digits than
/// its mantissa holds, so with per-account balances like `312.9666…667`
/// (three-way `split_expenses` shares) the rounding depended on the map's
/// per-process random order, and a windowed report printed a different
/// ~1e-25 earnings residue on every run (#3216).
///
/// Stricter than Python, deliberately. beancount's `transfer_balances`
/// rounds each account's balance in its 28-digit context before moving it,
/// so a rounding remainder can stay behind on the income/expense account:
/// `duxbury2015.beancount` clamped by beancount 3.2.3 keeps `-3E-28 USD` on
/// three expense accounts and moves exactly zero to earnings. Here the
/// exact total moves to earnings (`-9E-28 USD` on that ledger, the same
/// grand total), and no income or expense account opens the window.
///
/// # Errors
///
/// [`OverflowError`] when a currency's exact total cannot be held in a
/// `Decimal`.
fn pnl_totals<'a>(
    balances: impl IntoIterator<Item = (&'a String, &'a OrderedBalance)>,
    types: &AccountTypes,
) -> Result<Vec<Position>, OverflowError> {
    let mut earnings = OrderedBalance::new();
    for (_, balance) in balances
        .into_iter()
        .filter(|(account, _)| types.is_income_statement(account))
    {
        earnings.add_at_cost(balance);
    }
    earnings.positions()
}

/// Clamp `directives` to `[begin, end)`, as beancount's `summarize.clamp_opt`.
///
/// Synthesizes opening balances from pre-`begin` activity, carries forward
/// the latest prices, and books the window's conversion residual at its end.
///
/// `accounts` supplies the classification and synthesized-summary account
/// names (#1806); pass [`ClampAccounts::default`] for beancount defaults.
///
/// # Errors
///
/// [`ClampError::Overflow`] when a pre-`begin` balance, a held lot's cost, or
/// the earnings roll-up or the window's conversion residual cannot be held
/// in a `Decimal`, so the summary cannot be computed (#1863). The earnings are summed exactly, so a
/// total that leaves `rust_decimal`'s range part-way and comes back is not an
/// error. Reported rather than clamped: the summary is emitted as a
/// synthetic transaction that downstream consumers treat as real ledger data.
///
/// [`ClampError::Booking`] when a transaction before `begin` cannot be
/// realized by the booking engine.
pub fn clamp(
    directives: &[Directive],
    begin: NaiveDate,
    end: NaiveDate,
    accounts: &ClampAccounts,
) -> Result<Vec<Directive>, ClampError> {
    Ok(clamp_indexed(directives, begin, end, accounts)?
        .into_iter()
        .map(|(d, _)| d)
        .collect())
}

/// Like [`clamp`], but tags each output with its source-input index.
///
/// Each output directive is paired with the index of the input directive it was
/// passed through from (`Some(i)`), or `None` when synthesized (an
/// opening-balance / earnings summary, or the conversions entry). This lets callers restore the original
/// source provenance (filename/lineno) on pass-through entries — an in-window
/// transaction or a carried-forward price keeps its real location, rather than
/// every output being attributed to a synthetic `<clamped>` source (the loss
/// that forced the JSON-path workaround in rustledger/rustledger#1425).
///
/// # Errors
///
/// As [`clamp`].
pub fn clamp_indexed(
    directives: &[Directive],
    begin: NaiveDate,
    end: NaiveDate,
    accounts: &ClampAccounts,
) -> Result<Vec<(Directive, Option<usize>)>, ClampError> {
    // Each account's pre-`begin` balance, as beancount's `Inventory` sums it
    // (see `OrderedBalance`), in account order.
    let mut balances: BTreeMap<String, OrderedBalance> = BTreeMap::new();
    let mut latest_prices: HashMap<(String, String), (NaiveDate, Directive, usize)> =
        HashMap::new();
    let mut filtered: Vec<(Directive, usize)> = Vec::new();

    for (i, d) in directives.iter().enumerate() {
        let date = d.date();
        if date < begin {
            match d {
                Directive::Transaction(t) => {
                    for sp in &t.postings {
                        let p = &sp.value;
                        if let Some(units) = p.units.as_ref().and_then(IncompleteAmount::as_amount)
                        {
                            let pos = posting_position(units, p.cost.as_deref(), t.date);
                            balances.entry(p.account.to_string()).or_default().add(&pos);
                        }
                    }
                }
                Directive::Price(pr) => {
                    let key = (pr.currency.to_string(), pr.amount.currency.to_string());
                    let keep = latest_prices.get(&key).is_none_or(|(d0, _, _)| date >= *d0);
                    if keep {
                        latest_prices.insert(key, (date, d.clone(), i));
                    }
                }
                Directive::Open(_) => filtered.push((d.clone(), i)),
                _ => {}
            }
        } else if date < end && !matches!(d, Directive::Commodity(_)) {
            filtered.push((d.clone(), i));
        }
    }

    // The summaries are dated the day before `begin`, as beancount's
    // `clamp_opt` and BQL's `OPEN ON` date them, so they sort before every
    // entry of `begin` itself. Dated on `begin`, they sorted after that day's
    // transactions (by the Display tiebreak the final sort then had, `*`
    // before `S`), and a
    // sale on the window's first day was booked before the lot it sells
    // (#3236). Only `NaiveDate::MIN` has no day before, and nothing precedes
    // it, so no summary is built then.
    let summary_date = rustledger_core::summary::summary_date(begin).unwrap_or(begin);

    // The accounts that book AVERAGE open with the holding the booking
    // engine realizes (`BookingEngine::replay_transactions_before`), as BQL's
    // `OPEN ON` opens them (`open_summaries` in `rustledger-query`'s
    // `summarize`, which realizes every account that way): beancount has no
    // AVERAGE, and the plain sum below leaves each reduction booked at the
    // pooled cost as a lot of its own beside the lots it reduced (#1985), so
    // the summary would open the window with lots the account never held.
    // Every other account opens with beancount's plain sum, which keeps its
    // scale and order (#3222); for the methods beancount has, the two hold
    // the same positions. The engine replays only when an AVERAGE account
    // needs it.
    let methods = BookingEngine::for_ledger(accounts.booking_method, directives);
    let is_average =
        |account: &str| methods.account_method(&account.into()) == BookingMethod::Average;
    let realized = if balances
        .keys()
        .any(|account| accounts.types.is_balance_sheet(account) && is_average(account))
    {
        let mut engine = BookingEngine::for_ledger(accounts.booking_method, directives);
        engine.replay_transactions_before(directives, begin)?;
        Some(engine)
    } else {
        None
    };

    // Opening-balance summaries for balance-sheet accounts (sorted by name).
    // Synthesized summaries carry no source directive (`None`).
    let mut summaries: Vec<(Directive, Option<usize>)> = Vec::new();
    for (account, balance) in &balances {
        if !accounts.types.is_balance_sheet(account) || balance.is_empty() {
            continue;
        }
        let positions = match &realized {
            Some(engine) if is_average(account) => engine
                .inventory(&account.as_str().into())
                .map(|inventory| inventory.positions().cloned().collect())
                .unwrap_or_default(),
            _ => balance.positions()?,
        };
        if positions.iter().all(|p| p.units.number.is_zero()) {
            continue;
        }
        summaries.push((
            summary_transaction(
                account,
                &positions,
                summary_date,
                &accounts.previous_balances,
            )?,
            None,
        ));
    }

    // Earnings: roll up Income/Expenses P&L.
    let pnl = pnl_totals(&balances, &accounts.types)?;
    if let Some(earnings) = earnings_transaction(
        &pnl,
        summary_date,
        &accounts.previous_earnings,
        &accounts.previous_balances,
    ) {
        summaries.push((earnings, None));
    }

    let mut all: Vec<(Directive, Option<usize>)> = Vec::new();
    // Carried-forward prices: pass-through from their pre-`begin` source.
    all.extend(latest_prices.into_values().map(|(_, d, i)| (d, Some(i))));
    // Synthesized summaries: no source directive.
    all.append(&mut summaries);
    // In-range entries and pre-`begin` Opens: pass-through.
    all.extend(filtered.into_iter().map(|(d, i)| (d, Some(i))));
    // The pipeline's own order: the canonical booking key, then the input
    // position, which is exactly the stable sort `sort_directives` performs.
    // The input is the loaded (booked) stream, already in that order, so
    // every pass-through keeps its place among its day's entries and the
    // window is replayed in the order `check` booked it. Synthesized entries
    // (`None`) precede pass-throughs with the same key by `Option` ordering,
    // as beancount's `summarize` puts its summaries ahead of the entries it
    // keeps; dated the day before `begin`, they can share their key only
    // with that day's carried-forward prices.
    //
    // The tie used to be broken by each entry's Display string, which
    // ordered a day's transactions by flag and then narration: a sale
    // flagged `!`, or narrated "Apple sell", sorted ahead of the `*` "Zebra
    // buy" of the lot it sells, and the windowed report refused, or
    // panicked on, a ledger `check` accepts (#3260).
    all.sort_by(|a, b| {
        rustledger_core::booking_sort_key(&a.0)
            .cmp(&rustledger_core::booking_sort_key(&b.0))
            .then_with(|| a.1.cmp(&b.1))
    });

    // The conversions entry at the window's end, as `clamp_opt` books it
    // (beancount's `summarize.conversions(entries, account_current_conversions,
    // conversion_currency, end)`): when the window's price conversions leave
    // its balance at cost off zero, one `C` transaction books the residual,
    // so a windowed trial balance sums to zero. The balance is every posting
    // the clamped stream holds, the summaries included (they balance at cost
    // by construction, so only the window's own conversions remain). Dated
    // the day before `end` and placed after everything, where beancount
    // inserts it: ahead of the first entry dated `end`, and the truncation
    // kept none. `report balsheet` still caps the residual of the balances
    // it is given (Fava's `Tree.cap`), which over a clamped window is now
    // zero.
    if let Ok(date) = rustledger_core::summary::summary_date(end) {
        let balance =
            rustledger_core::summary::postings_balance(all.iter().filter_map(|(d, _)| match d {
                Directive::Transaction(t) => Some(t),
                _ => None,
            }));
        if let Some(txn) = rustledger_core::summary::conversions_transaction(
            &balance,
            date,
            &accounts.current_conversions,
            &accounts.conversion_currency,
        )? {
            all.push((Directive::Transaction(txn), None));
        }
    }
    Ok(all)
}

#[cfg(test)]
mod tests {
    // Comparing interned strings to literals via `to_string()` is fine in tests.
    #![allow(clippy::cmp_owned)]

    use super::*;
    use rustledger_core::naive_date;
    use rustledger_parser::parse;

    fn dirs(src: &str) -> Vec<Directive> {
        parse(src).directives.into_iter().map(|s| s.value).collect()
    }
    fn d(y: i32, m: u32, day: u32) -> NaiveDate {
        naive_date(y, m, day).unwrap()
    }
    fn is_summary(dir: &Directive) -> bool {
        matches!(dir, Directive::Transaction(t) if is_opening_summary(t))
    }
    fn mentions(dir: &Directive, account: &str) -> bool {
        matches!(dir, Directive::Transaction(t)
            if t.postings.iter().any(|p| p.value.account.to_string() == account))
    }

    /// #1806: on a ledger that renames its roots and its summary accounts,
    /// clamp must classify AND synthesize against the configured names, not
    /// the hardcoded `Assets`/`Equity:Opening-Balances` strings. This pins
    /// both hardcodings at once — the classifier (a renamed asset root must
    /// still be carried forward, which a string-match would silently drop,
    /// producing NO summary) and the contra/earnings account names.
    #[test]
    fn clamp_honors_renamed_roots_and_summary_accounts() {
        // Renamed roots: Activa (assets), Vermogen (equity), Inkomsten
        // (income). Pre-window activity: an asset buy funded by income.
        let src = "2023-01-01 open Activa:Bank\n\
                   2023-01-01 open Inkomsten:Loon\n\n\
                   2023-06-01 * \"pre-window pay\"\n  \
                   Activa:Bank  100.00 EUR\n  \
                   Inkomsten:Loon  -100.00 EUR\n";
        let directives = dirs(src);
        let accounts = ClampAccounts {
            types: AccountTypes {
                assets: "Activa".to_string(),
                liabilities: "Passiva".to_string(),
                equity: "Vermogen".to_string(),
                income: "Inkomsten".to_string(),
                expenses: "Uitgaven".to_string(),
            },
            previous_balances: "Vermogen:Beginsaldi".to_string(),
            previous_earnings: "Vermogen:Winst:Vorig".to_string(),
            booking_method: BookingMethod::default(),
            ..ClampAccounts::default()
        };
        let clamped = clamp(&directives, d(2024, 1, 1), d(2024, 12, 31), &accounts)
            .expect("fixture fits in Decimal");

        // The renamed asset account IS carried forward (string-match on
        // "Assets" would have classified it as non-balance-sheet and
        // synthesized nothing — the silent-empty failure).
        let opening = clamped
            .iter()
            .find(|dd| is_summary(dd) && mentions(dd, "Activa:Bank"))
            .expect("renamed asset root must produce an opening balance");
        // ...balanced against the configured contra, NOT Equity:Opening-Balances.
        assert!(
            mentions(opening, "Vermogen:Beginsaldi"),
            "opening balance must use the configured contra account"
        );
        assert!(
            !clamped
                .iter()
                .any(|dd| mentions(dd, "Equity:Opening-Balances")),
            "the hardcoded default contra must not appear on a renamed ledger"
        );

        // Pre-window income rolls up to the configured earnings account.
        let earnings = clamped
            .iter()
            .find(|dd| is_summary(dd) && mentions(dd, "Vermogen:Winst:Vorig"))
            .expect("renamed income root must roll into the configured earnings account");
        assert!(
            mentions(earnings, "Vermogen:Beginsaldi"),
            "earnings rollup must balance against the configured contra"
        );
    }

    /// The `Default` config reproduces the pre-#1806 hardcoded behavior
    /// exactly, so existing callers (and the builder free `clamp`) are
    /// unaffected.
    #[test]
    fn clamp_accounts_default_matches_legacy_hardcoding() {
        let accounts = ClampAccounts::default();
        assert_eq!(accounts.previous_balances, "Equity:Opening-Balances");
        assert_eq!(accounts.previous_earnings, "Equity:Earnings:Previous");
        let src = "2023-01-01 open Assets:Bank\n\
                   2023-01-01 open Income:Salary\n\n\
                   2023-06-01 * \"pay\"\n  \
                   Assets:Bank  100.00 USD\n  \
                   Income:Salary  -100.00 USD\n";
        let clamped = clamp(&dirs(src), d(2024, 1, 1), d(2024, 12, 31), &accounts)
            .expect("fixture fits in Decimal");
        assert!(
            clamped
                .iter()
                .any(|dd| is_summary(dd) && mentions(dd, "Equity:Opening-Balances")),
            "default contra is Equity:Opening-Balances"
        );
        assert!(
            clamped
                .iter()
                .any(|dd| is_summary(dd) && mentions(dd, "Equity:Earnings:Previous")),
            "default earnings is Equity:Earnings:Previous"
        );
    }

    /// L2 regression: a pre-window lot bought at COMPOUND cost
    /// (`{a # b}`) must keep its cost basis in the clamped opening
    /// balance. The old hand-rolled per-unit ladder had no `Compound`
    /// arm and summarized the lot cost-less, destroying the basis.
    #[test]
    fn clamp_preserves_compound_cost_basis() {
        let src = "2024-01-01 open Assets:Broker\n\
                   2024-01-01 open Assets:Cash\n\n\
                   2024-01-05 * \"buy\"\n  \
                   Assets:Broker  10 WIDGET {5.00 # 10.00 USD}\n  \
                   Assets:Cash  -60.00 USD\n";
        let directives = dirs(src);
        let clamped = clamp(
            &directives,
            d(2024, 6, 1),
            d(2024, 12, 31),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");
        let summary = clamped
            .iter()
            .find(|dd| is_summary(dd) && mentions(dd, "Assets:Broker"))
            .expect("summary transaction for the pre-window lot");
        let Directive::Transaction(t) = summary else {
            unreachable!()
        };
        let broker = t
            .postings
            .iter()
            .find(|p| p.value.account.to_string() == "Assets:Broker")
            .expect("broker posting");
        let cost = broker
            .value
            .cost
            .as_ref()
            .and_then(|c| c.number)
            .expect("compound cost basis must survive clamping (was None pre-fix)");
        // resolve(): (10*5.00 + 10.00) / 10 = 6.00 per unit.
        assert_eq!(
            cost.per_unit(),
            Some(rust_decimal::Decimal::new(600, 2)),
            "summarized per-unit must be 6.00, got {cost:?}",
        );
    }

    #[test]
    fn clamp_indexed_tracks_source_provenance() {
        let input = dirs(
            "2023-06-01 * \"old\"\n  Assets:Cash  100 USD\n  Equity:Opening-Balances  -100 USD\n\
             2024-02-01 * \"in range\"\n  Assets:Cash  -5 USD\n  Expenses:Food  5 USD\n",
        );
        let out = clamp_indexed(
            &input,
            d(2024, 1, 1),
            d(2024, 12, 31),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");

        // The in-range transaction is a pass-through pointing back at its input
        // (index 1), so a caller can restore its real filename/lineno.
        let in_range = out
            .iter()
            .find(|(dir, _)| {
                matches!(dir, Directive::Transaction(t)
                if t.narration.to_string() == "in range")
            })
            .expect("in-range txn present");
        assert_eq!(in_range.1, Some(1), "in-range entry maps back to input[1]");
        assert!(matches!(&input[1], Directive::Transaction(t)
            if t.narration.to_string() == "in range"));

        // The synthesized opening-balance summary has no source directive.
        let summary = out
            .iter()
            .find(|(dir, _)| is_summary(dir))
            .expect("summary present");
        assert_eq!(summary.1, None, "synthesized summary has no source index");

        // `clamp` is exactly `clamp_indexed` with the indices dropped.
        let plain = clamp(
            &input,
            d(2024, 1, 1),
            d(2024, 12, 31),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");
        let indexed: Vec<_> = out.into_iter().map(|(dir, _)| dir).collect();
        assert_eq!(
            plain, indexed,
            "clamp must equal clamp_indexed sans indices"
        );
    }

    #[test]
    fn summarizes_pre_begin_balance_into_opening() {
        let input = dirs(
            "2023-06-01 * \"old\"\n  Assets:Cash  100 USD\n  Equity:Opening-Balances  -100 USD\n\
             2024-02-01 * \"in range\"\n  Assets:Cash  -5 USD\n  Expenses:Food  5 USD\n",
        );
        let out = clamp(
            &input,
            d(2024, 1, 1),
            d(2024, 12, 31),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");

        // No pre-begin entries survive: only the summaries, dated the day
        // before `begin`, precede it.
        assert!(
            out.iter()
                .all(|dir| dir.date() >= d(2024, 1, 1) || is_summary(dir))
        );
        // An opening-balance summary for Assets:Cash the day before `begin`.
        assert!(
            out.iter().any(|dir| is_summary(dir)
                && dir.date() == d(2023, 12, 31)
                && mentions(dir, "Assets:Cash")),
            "expected an opening-balance summary mentioning Assets:Cash",
        );
        // The in-range transaction is kept.
        assert!(out.iter().any(|dir| matches!(dir, Directive::Transaction(t)
            if t.narration.to_string() == "in range")));
    }

    #[test]
    fn drops_entries_after_end() {
        let input = dirs("2025-01-01 * \"future\"\n  Assets:Cash 1 USD\n  Expenses:X -1 USD\n");
        let out = clamp(
            &input,
            d(2024, 1, 1),
            d(2024, 12, 31),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");
        assert!(
            out.iter()
                .all(|dir| !matches!(dir, Directive::Transaction(t)
            if t.narration.to_string() == "future"))
        );
    }

    #[test]
    fn excludes_commodity_in_range() {
        let input = dirs("2024-03-01 commodity USD\n");
        let out = clamp(
            &input,
            d(2024, 1, 1),
            d(2024, 12, 31),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");
        assert!(
            out.iter()
                .all(|dir| !matches!(dir, Directive::Commodity(_)))
        );
    }

    #[test]
    fn keeps_pre_begin_open() {
        let input = dirs("2020-01-01 open Assets:Cash USD\n");
        let out = clamp(
            &input,
            d(2024, 1, 1),
            d(2024, 12, 31),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");
        assert!(out.iter().any(|dir| matches!(dir, Directive::Open(_))));
    }

    #[test]
    fn earnings_rolled_up_from_income() {
        // Pre-begin income produces an Equity:Earnings:Previous summary.
        let input =
            dirs("2023-05-01 * \"salary\"\n  Assets:Cash  1000 USD\n  Income:Salary  -1000 USD\n");
        let out = clamp(
            &input,
            d(2024, 1, 1),
            d(2024, 12, 31),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");
        assert!(
            out.iter()
                .any(|dir| mentions(dir, "Equity:Earnings:Previous")),
            "expected an earnings roll-up posting",
        );
    }

    #[test]
    fn test_clamp_held_lot_contra_is_its_weight_in_the_cost_currency() {
        // #1656: the opening transaction of a held-at-cost lot must balance by
        // weight — the asset leg's weight is `N * cost` in the cost currency,
        // so a bare-units contra (`-1 XYZ`) leaves it unoffset and any at-cost
        // view of the clamped ledger stops summing to 0. #3236: the contra is
        // that weight (`-50 USD`), as beancount's `clamp_opt` writes it, not
        // the lot negated (`-1 XYZ {50 USD}`), which booked a lot on the
        // contra account and failed once it held XYZ without a cost.
        let input = dirs(
            "2000-01-01 open Assets:MC\n\
             2000-01-01 open Equity:Open\n\
             2000-01-02 * \"seed\"\n  Assets:MC   100 USD\n  Equity:Open  -100 USD\n\
             2000-01-03 * \"buy\"\n  Assets:MC    1 XYZ {50 USD}\n  Assets:MC  -50 USD\n",
        );
        // Clamp to a window AFTER all entries: everything becomes opening balance.
        let out = clamp(
            &input,
            d(2014, 1, 1),
            d(2015, 1, 1),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");

        let opening = out
            .iter()
            .find_map(|dir| match dir {
                Directive::Transaction(t)
                    if t.flag == 'S' && t.narration.to_string() == "Opening balance" =>
                {
                    Some(t)
                }
                _ => None,
            })
            .expect("an Opening balance summary is synthesized");

        let legs: Vec<(String, String, bool)> = opening
            .postings
            .iter()
            .map(|p| {
                let units = p.value.units.as_ref().and_then(IncompleteAmount::as_amount);
                (
                    p.value.account.to_string(),
                    units.expect("synthesized legs carry units").to_string(),
                    p.value.cost.is_some(),
                )
            })
            .collect();
        let want = [
            ("Assets:MC", "50 USD", false),
            ("Equity:Opening-Balances", "-50 USD", false),
            ("Assets:MC", "1 XYZ", true),
            ("Equity:Opening-Balances", "-50 USD", false),
        ];
        let want: Vec<(String, String, bool)> = want
            .iter()
            .map(|(account, units, cost)| ((*account).to_string(), (*units).to_string(), *cost))
            .collect();
        assert_eq!(legs, want);
    }

    /// #3236: the summaries are dated the day before `begin`, as beancount's
    /// `clamp_opt` dates them, so they sort before a sale on `begin` itself.
    /// Dated on `begin`, the sale (`*`) sorted before the summary (`S`) and
    /// was booked before the lot it sells existed.
    #[test]
    fn test_clamp_summary_precedes_a_sale_on_the_first_day() {
        let input = dirs(
            "2020-01-01 open Assets:Broker\n\
             2020-01-01 open Assets:Cash USD\n\
             2020-01-01 open Income:Gains USD\n\
             2020-01-02 * \"Buy\"\n  Assets:Broker  10 X {10 USD}\n  Assets:Cash  -100 USD\n\
             2020-01-03 * \"Sell\"\n  Assets:Broker  -5 X {10 USD} @ 12 USD\n  \
             Assets:Cash  60 USD\n  Income:Gains  -10 USD\n",
        );
        let out = clamp(
            &input,
            d(2020, 1, 3),
            d(2021, 1, 1),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");
        let txns: Vec<(NaiveDate, String)> = out
            .iter()
            .filter_map(|dir| match dir {
                Directive::Transaction(t) => Some((t.date, t.narration.to_string())),
                _ => None,
            })
            .collect();
        assert_eq!(
            txns,
            vec![
                (d(2020, 1, 2), "Opening balance".to_string()),
                (d(2020, 1, 2), "Opening balance".to_string()),
                (d(2020, 1, 3), "Sell".to_string()),
            ],
        );
    }

    /// #3260: a day's entries keep the order they come in, the canonical
    /// booking order `check` books them in, whatever their flags and
    /// narrations. The tie used to be broken by Display, which put a `!`
    /// sale, or one narrated "Apple", ahead of the `*` "Zebra" buy of its
    /// lot. Entries of different types still sort by the canonical priority
    /// (the `balance` ahead of the transactions, the `close` after them).
    #[test]
    fn test_clamp_keeps_a_days_order() {
        let input = dirs(
            "2020-01-01 open Assets:Broker\n\
             2020-01-01 open Assets:Cash USD\n\
             2020-01-01 open Income:Gains USD\n\
             2020-01-01 * \"Seed\"\n  Assets:Cash  100 USD\n  Income:Gains  -100 USD\n\
             2020-09-12 * \"Zebra buy\"\n  Assets:Broker  6 X {250 USD}\n  Assets:Cash  -1500 USD\n\
             2020-09-12 ! \"Apple sell\"\n  Assets:Broker  -2 X {250 USD} @ 260 USD\n  \
             Assets:Cash  520 USD\n  Income:Gains  -20 USD\n\
             2020-09-12 * \"Middle\"\n  Assets:Cash  1 USD\n  Income:Gains  -1 USD\n\
             2020-09-12 close Income:Gains\n\
             2020-09-12 balance Assets:Cash  -1400 USD\n",
        );
        let out = clamp(
            &input,
            d(2020, 9, 1),
            d(2021, 1, 1),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal");
        let day: Vec<String> = out
            .iter()
            .filter(|dir| dir.date() == d(2020, 9, 12))
            .map(|dir| match dir {
                Directive::Transaction(t) => t.narration.to_string(),
                Directive::Balance(_) => "balance".to_string(),
                Directive::Close(_) => "close".to_string(),
                other => panic!("unexpected {other:?}"),
            })
            .collect();
        assert_eq!(
            day,
            ["balance", "Zebra buy", "Apple sell", "Middle", "close"]
        );
        // The summaries, dated the day before the window, come right after
        // the opens.
        let first: Vec<bool> = out
            .iter()
            .filter(|dir| !matches!(dir, Directive::Open(_)))
            .take(3)
            .map(is_summary)
            .collect();
        assert_eq!(first, [true, true, false]);
    }

    /// #3236: a contra account that already holds the commodity without a
    /// cost (here from `Assets:A`'s summary, earlier in account order) takes
    /// the lot's weight in its cost currency, so no posting on it names a
    /// lot. beancount 3.2.3's `clamp_opt` gives these legs.
    #[test]
    fn test_clamp_contra_never_books_a_lot() {
        let input = dirs(
            "2020-01-02 * \"Spend 1 EUR\"\n  Assets:A  -1 EUR\n  Expenses:Fees  1 EUR\n\
             2020-01-02 * \"Buy EUR at cost\"\n  Assets:B  10 EUR {1.10 USD}\n  \
             Assets:Cash  -11.00 USD\n",
        );
        let legs: Vec<(String, String)> = clamp(
            &input,
            d(2020, 1, 10),
            d(2021, 1, 1),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal")
        .iter()
        .filter_map(|dir| match dir {
            Directive::Transaction(t) if is_opening_summary(t) => Some(t),
            _ => None,
        })
        .flat_map(|t| &t.postings)
        .filter(|p| p.value.account.to_string() == "Equity:Opening-Balances")
        .map(|p| {
            assert!(p.value.cost.is_none(), "the contra books no lot: {p:?}");
            let units = p.value.units.as_ref().and_then(IncompleteAmount::as_amount);
            (
                p.value.account.to_string(),
                units.expect("synthesized legs carry units").to_string(),
            )
        })
        .collect();
        let want = [
            ("Equity:Opening-Balances", "1 EUR"),
            ("Equity:Opening-Balances", "-11.00 USD"),
            ("Equity:Opening-Balances", "11.00 USD"),
            ("Equity:Opening-Balances", "-1 EUR"),
        ];
        let want: Vec<(String, String)> = want
            .iter()
            .map(|(account, units)| ((*account).to_string(), (*units).to_string()))
            .collect();
        assert_eq!(legs, want);
    }

    /// Two three-way splits whose per-account totals need more digits than
    /// a `Decimal` holds (`Expenses:A` totals `312.966…663`, 30 digits).
    /// The exact P&L is `-1.1E-26 USD`: each split leaves `-1E-27` and
    /// `-1E-26` unallocated.
    const SPLIT_LEDGER: &str = "2015-01-01 open Income:Pay\n\
        2015-01-01 open Expenses:A\n\
        2015-01-01 open Expenses:B\n\
        2015-01-01 open Expenses:C\n\
        \n\
        2015-01-02 * \"Split three ways\"\n  \
          Income:Pay  -38.59 USD\n  \
          Expenses:A  12.863333333333333333333333333 USD\n  \
          Expenses:B  12.863333333333333333333333333 USD\n  \
          Expenses:C  12.863333333333333333333333333 USD\n\
        \n\
        2015-01-03 * \"Split three ways\"\n  \
          Income:Pay  -900.31 USD\n  \
          Expenses:A  300.10333333333333333333333333 USD\n  \
          Expenses:B  300.10333333333333333333333333 USD\n  \
          Expenses:C  300.10333333333333333333333333 USD\n";

    /// The `(account, number)` legs of the clamped earnings roll-up.
    fn earnings_legs(input: &[Directive]) -> Vec<(String, Decimal)> {
        clamp(
            input,
            d(2016, 1, 1),
            d(2017, 1, 1),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal")
        .iter()
        .filter_map(|dir| match dir {
            Directive::Transaction(t) if is_opening_summary(t) => Some(t),
            _ => None,
        })
        .flat_map(|t| &t.postings)
        .map(|p| {
            let units = p.value.units.as_ref().and_then(IncompleteAmount::as_amount);
            (
                p.value.account.to_string(),
                units.expect("synthesized legs carry units").number,
            )
        })
        .collect()
    }

    /// The earnings roll-up is the EXACT sum of the pre-window P&L: here
    /// `-1.1E-26 USD`, where a `Decimal` fold over the per-account balances
    /// gave `-2E-26` or `0` depending on the order it met the accounts.
    /// (beancount 3.2.3 moves `1E-25`: it rounds each account's balance in
    /// its 28-digit context before transferring it.)
    #[test]
    fn test_clamp_earnings_is_the_exact_pnl() {
        let exact: Decimal = "-0.000000000000000000000000011".parse().unwrap();
        assert_eq!(
            earnings_legs(&dirs(SPLIT_LEDGER)),
            vec![
                ("Equity:Earnings:Previous".to_string(), exact),
                ("Equity:Opening-Balances".to_string(), -exact),
            ],
        );
    }

    /// The roll-up must not depend on the order anything is visited in.
    ///
    /// It used to fold per-account balances out of a std `HashMap`, whose
    /// iteration order is seeded afresh for every map, so repeated calls in
    /// one process (and every run of `rledger report … --from`) disagreed.
    /// Repeat the call many times, and also feed every ordering of the
    /// postings within each transaction and of the transactions themselves.
    #[test]
    fn test_clamp_earnings_is_order_independent() {
        let input = dirs(SPLIT_LEDGER);
        let expected = earnings_legs(&input);
        for _ in 0..64 {
            assert_eq!(earnings_legs(&input), expected);
        }

        let (opens, txns): (Vec<Directive>, Vec<Directive>) = input
            .into_iter()
            .partition(|dir| matches!(dir, Directive::Open(_)));
        // Every rotation of each transaction's postings, both transaction
        // orders.
        for rotation in 0..4 {
            for reverse in [false, true] {
                let mut shuffled: Vec<Directive> = txns
                    .iter()
                    .map(|dir| {
                        let Directive::Transaction(t) = dir else {
                            unreachable!("partitioned")
                        };
                        let mut t = t.clone();
                        t.postings.rotate_left(rotation);
                        Directive::Transaction(t)
                    })
                    .collect();
                if reverse {
                    shuffled.reverse();
                }
                let permuted: Vec<Directive> = opens.iter().cloned().chain(shuffled).collect();
                assert_eq!(
                    earnings_legs(&permuted),
                    expected,
                    "rotation {rotation}, reversed {reverse}",
                );
            }
        }
    }

    /// A P&L whose left fold overflows part-way still yields its exact
    /// total, and one whose exact total cannot be held is refused rather
    /// than rounded (#1863).
    #[test]
    fn test_clamp_earnings_escalates_past_overflow_and_refuses_it() {
        // `Decimal::MAX` is 79228162514264337593543950335.
        let max = "79228162514264337593543950335";
        // The fold leaves the range at its second term (`-MAX - 1`); the
        // exact total is `-1`.
        let back = format!(
            "2015-01-01 * \"big\"\n  Income:A  -{max} USD\n  Assets:X  {max} USD\n\
             2015-01-02 * \"one\"\n  Income:B  -1 USD\n  Assets:Y  1 USD\n\
             2015-01-03 * \"back\"\n  Expenses:C  {max} USD\n  Assets:Z  -{max} USD\n"
        );
        let earnings: Vec<(String, Decimal)> = earnings_legs(&dirs(&back))
            .into_iter()
            .filter(|(account, _)| account == "Equity:Earnings:Previous")
            .collect();
        assert_eq!(
            earnings,
            vec![("Equity:Earnings:Previous".to_string(), Decimal::from(-1))],
        );

        let huge = format!(
            "2015-01-01 * \"big\"\n  Income:A  -{max} USD\n  Assets:X  {max} USD\n\
             2015-01-02 * \"big\"\n  Income:B  -{max} USD\n  Assets:Y  {max} USD\n"
        );
        assert!(
            clamp(
                &dirs(&huge),
                d(2016, 1, 1),
                d(2017, 1, 1),
                &ClampAccounts::default()
            )
            .is_err(),
            "a P&L of -2 * Decimal::MAX cannot be summarized",
        );
    }

    /// Balances that return to zero, then move again: `1.005 USD` in and
    /// out, `2.500 USD` earned and refunded, then a conversion and
    /// ordinary-precision activity.
    const ZERO_CROSSING: &str = "2024-01-01 open Assets:A\n\
        2024-01-01 open Assets:B\n\
        2024-01-01 open Income:X\n\
        2024-01-01 open Expenses:Y\n\
        \n\
        2024-01-02 * \"in and out\"\n  \
          Assets:A  1.005 USD\n  \
          Assets:B  -1.005 USD\n\
        \n\
        2024-01-02 * \"back\"\n  \
          Assets:A  -1.005 USD\n  \
          Assets:B  1.005 USD\n\
        \n\
        2024-01-02 * \"earned\"\n  \
          Income:X  -2.500 USD\n  \
          Assets:A  2.500 USD\n\
        \n\
        2024-01-02 * \"refunded\"\n  \
          Income:X  2.500 USD\n  \
          Assets:A  -2.500 USD\n\
        \n\
        2024-01-03 * \"conversion\"\n  \
          Assets:A  10 EUR @ 1.1 USD\n  \
          Assets:B  -11 USD\n\
        \n\
        2024-01-04 * \"earned again\"\n  \
          Income:X  -3 USD\n  \
          Assets:A  3 USD\n\
        \n\
        2024-01-05 * \"spent\"\n  \
          Expenses:Y  1.50 USD\n  \
          Assets:A  -1.50 USD\n";

    /// The opening balances and the earnings carry the values, scales and
    /// order of beancount's inventories: `summarize.clamp_opt` (beancount
    /// 3.2.3) gives exactly these legs, each position followed by its contra. A currency whose balance returned to
    /// zero is dropped, so it comes back with the scale of the postings
    /// after it (`-11`, not `-11.000`; earnings `-1.50`, not `-1.500`), and
    /// after the `EUR` that arrived while it was gone.
    #[test]
    fn test_clamp_keeps_the_scale_and_order_of_beancounts_inventory() {
        let legs: Vec<(String, String)> = clamp(
            &dirs(ZERO_CROSSING),
            d(2025, 1, 1),
            d(2026, 1, 1),
            &ClampAccounts::default(),
        )
        .expect("fixture fits in Decimal")
        .iter()
        .filter_map(|dir| match dir {
            Directive::Transaction(t) if is_opening_summary(t) => Some(t),
            _ => None,
        })
        .flat_map(|t| &t.postings)
        .map(|p| {
            let units = p.value.units.as_ref().and_then(IncompleteAmount::as_amount);
            (
                p.value.account.to_string(),
                units.expect("synthesized legs carry units").to_string(),
            )
        })
        .collect();
        let want = [
            ("Assets:A", "10 EUR"),
            ("Equity:Opening-Balances", "-10 EUR"),
            ("Assets:A", "1.50 USD"),
            ("Equity:Opening-Balances", "-1.50 USD"),
            ("Assets:B", "-11 USD"),
            ("Equity:Opening-Balances", "11 USD"),
            ("Equity:Earnings:Previous", "-1.50 USD"),
            ("Equity:Opening-Balances", "1.50 USD"),
        ];
        let want: Vec<(String, String)> = want
            .iter()
            .map(|(account, units)| ((*account).to_string(), (*units).to_string()))
            .collect();
        assert_eq!(legs, want);
    }

    /// Income-statement balances move to earnings at cost, as beancount's
    /// `transfer_balances` moves them (`convert.get_cost`): a lot held on an
    /// income account rolls up its cost, not its units.
    #[test]
    fn test_clamp_earnings_moves_at_cost() {
        let input = dirs(
            "2015-01-02 * \"paid in kind\"\n  \
               Assets:Broker  2 XYZ {5.25 USD}\n  \
               Income:Kind  -2 XYZ {5.25 USD}\n",
        );
        let earnings: Vec<(String, Decimal)> = earnings_legs(&input)
            .into_iter()
            .filter(|(account, _)| account == "Equity:Earnings:Previous")
            .collect();
        assert_eq!(
            earnings,
            vec![(
                "Equity:Earnings:Previous".to_string(),
                "-10.50".parse().unwrap()
            )],
        );
    }

    /// beancount's `clamp_opt` ends with `conversions(…, end)`: the window's
    /// price-conversion residual, booked negated to
    /// `account_current_conversions` at zero `conversion_currency`, flagged
    /// `C`, dated the day before `end`, after every kept entry. The
    /// differential's reproducer; beancount 3.2.3 books
    /// `Equity:Conversions:Current -9.00 EUR / 9.90 USD` on it.
    #[test]
    fn test_clamp_indexed_books_the_conversions_entry_at_the_end() {
        let input = dirs(
            "2020-01-01 open Assets:USD\n\
             2020-01-01 open Assets:EUR\n\
             2020-01-01 open Equity:Opening-Balances\n\
             2020-01-02 * \"fund\"\n  Assets:USD  100.00 USD\n  Equity:Opening-Balances  -100.00 USD\n\
             2020-03-01 * \"fx\"\n  Assets:EUR   9.00 EUR @ 1.10 USD\n  Assets:USD  -9.90 USD\n",
        );
        let accounts = ClampAccounts {
            current_conversions: "Equity:Omrekening".to_string(),
            conversion_currency: "XCV".to_string(),
            ..ClampAccounts::default()
        };
        let out = clamp_indexed(&input, d(2020, 2, 1), d(2020, 4, 1), &accounts)
            .expect("fixture fits in Decimal");
        let (last, source) = out.last().expect("a clamped stream");
        assert_eq!(*source, None, "the conversions entry is synthesized");
        let Directive::Transaction(t) = last else {
            panic!("the conversions entry is last: {last:?}")
        };
        assert_eq!(t.flag, 'C');
        assert_eq!(t.date, d(2020, 3, 31));
        assert_eq!(t.narration.as_str(), "Conversion for (-9.90 USD, 9.00 EUR)");
        let legs: Vec<String> = t
            .postings
            .iter()
            .map(|p| {
                format!(
                    "{} {} {}",
                    p.value.account,
                    p.value.amount().unwrap(),
                    p.value.price.as_ref().unwrap()
                )
            })
            .collect();
        assert_eq!(
            legs,
            [
                "Equity:Omrekening -9.00 EUR @ 0 XCV",
                "Equity:Omrekening 9.90 USD @ 0 XCV"
            ]
        );

        // A window without a conversion books none.
        let out = clamp_indexed(&input, d(2020, 1, 1), d(2020, 2, 1), &accounts)
            .expect("fixture fits in Decimal");
        assert!(
            !out.iter()
                .any(|(dir, _)| matches!(dir, Directive::Transaction(t) if t.flag == 'C')),
            "{out:?}"
        );
    }
}
