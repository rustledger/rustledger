//! Price database for currency conversions.
//!
//! This module provides a price database that stores historical prices
//! and allows looking up prices for currency conversions.
//!
//! # Which price a conversion uses (#3453)
//!
//! Wherever bean-query answers, rledger gives bean-query's answer, digit for
//! digit. Only where it does not is a rustledger extension used:
//!
//! 1. **The pair itself**, either direction (beancount's price map holds
//!    both). `getprice`, `convert` of an amount, and the returns engine's
//!    conversions start here, as beanquery's `get_price` / `convert_amount`
//!    do.
//! 2. **Through the value currency**, for a position: its cost currency (a
//!    posting's price currency where it has no cost), exactly as beancount's
//!    `convert_position` hops through it: `number × rate1 × rate2`, both
//!    rates read for the same date. See [`PriceDatabase::convert_via`].
//! 3. **Only then, a chained lookup** through any other currency (the
//!    rustledger extension, ranked by `PriceDatabase::best_chain`). This is
//!    the one step bean-query does not take: where it is reached, bean-query
//!    returns NULL from `getprice` and leaves `convert`'s amount unconverted.
//!    It is `Q-25` in `docs/reference/compatibility.md`.

use rust_decimal::Decimal;
use rustc_hash::FxHashMap as HashMap;
use rustledger_core::{Amount, Directive, NaiveDate, Price as PriceDirective, py_div, py_mul};

/// A price entry.
///
/// Marked `#[non_exhaustive]` so future provenance/metadata fields can
/// be added without breaking downstream struct-literal construction.
/// Internal construction in this module isn't restricted.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub struct PriceEntry {
    /// Date of the price.
    pub date: NaiveDate,
    /// Price amount.
    pub price: Decimal,
    /// Quote currency.
    pub currency: rustledger_core::Currency,
}

/// Database of currency prices.
///
/// Two structures with distinct jobs, mirroring Python beancount's
/// split between Price *directives* and the *price map* built from
/// them:
///
/// - `prices` — the raw store: every `Price` directive as declared
///   (user-written or plugin-inserted). Feeds `len()` and
///   `iter_entries()`; the `#prices` BQL table reads the directives
///   themselves (#3493). Never mirrored or deduplicated.
/// - `lookup` — the conversion index every price lookup reads, built
///   from the raw entries by a faithful port of beancount's
///   `build_price_map` merge (see `rebuild_lookup`). Both
///   directions of every pair are materialized, so lookups pick the
///   most recent rate *regardless of which direction it was written
///   in* (issue #1759 — an older direct rate must not shadow a newer
///   inverse one).
///
/// Which lookups a conversion tries, in which order, is described in the
/// module documentation.
#[derive(Debug, Default)]
pub struct PriceDatabase {
    /// Prices indexed by base currency.
    /// Each base currency maps to a list of price entries sorted by date.
    prices: HashMap<rustledger_core::Currency, Vec<PriceEntry>>,
    /// Every raw entry in insertion (ledger) order. The lookup-index
    /// build consumes this instead of `prices`: beancount's merge
    /// tie-breaks depend on Python dict insertion order, which a hash
    /// map cannot preserve.
    raw_seq: Vec<RawPrice>,
    /// The conversion index: base → quote → date-sorted rates, one
    /// rate per date, both directions of every pair present. Rebuilt
    /// by [`Self::sort_prices`].
    lookup: HashMap<rustledger_core::Currency, HashMap<rustledger_core::Currency, Vec<DatedRate>>>,
}

/// One raw price observation in ledger order — input to the
/// conversion-index build.
#[derive(Debug, Clone)]
struct RawPrice {
    base: rustledger_core::Currency,
    quote: rustledger_core::Currency,
    date: NaiveDate,
    rate: Decimal,
}

/// A rate of the conversion index and the date it was quoted on.
type DatedRate = (NaiveDate, Rate);

/// One rate of the conversion index, for the pair whose list holds it.
///
/// It carries the rate twice, because the two kinds of lookup need it in
/// different forms:
///
/// - `value` is the number beancount's price map holds: the written rate, or
///   for one declared the other way round, `ONE / rate` in Python's 28-digit
///   context ([`py_div`], what `build_price_map` computes). The lookups
///   bean-query also makes (the pair itself, the cost-currency hop) answer
///   with it, so they give bean-query's digits.
/// - `written` and `inverted` are the price as the ledger declared it. The
///   chained lookup, which bean-query does not make, divides by `written`
///   for an inverted leg instead of multiplying by the 28-digit reciprocal,
///   so a chain like `4.80 SAR per GBP` over `3.75 SAR per USD` gives
///   `1.28`, not `1.2800000000000000000000000002` (#3453).
#[derive(Debug, Clone, Copy)]
struct Rate {
    value: Decimal,
    written: Decimal,
    inverted: bool,
}

impl Rate {
    /// A rate as declared.
    const fn declared(rate: Decimal) -> Self {
        Self {
            value: rate,
            written: rate,
            inverted: false,
        }
    }

    /// The reciprocal, as `build_price_map` computes it (`ONE / rate`).
    ///
    /// `None` for a zero rate, which beancount never inverts (zero-cost
    /// postings, e.g. gifted options), and for a reciprocal too small for a
    /// `Decimal` (`py_div` refuses to round it to zero).
    fn reciprocal(self) -> Option<Self> {
        if self.value.is_zero() {
            return None;
        }
        Some(Self {
            value: py_div(Decimal::ONE, self.value)?,
            written: self.written,
            inverted: !self.inverted,
        })
    }

    /// `number` carried across this rate as one leg of a chain: times the
    /// written rate, or divided by it where the price was declared the other
    /// way round (see the type's documentation).
    fn chain_leg(self, number: Decimal) -> Option<Decimal> {
        if self.inverted {
            py_div(number, self.written)
        } else {
            py_mul(number, self.written)
        }
    }
}

/// Which rate of a pair a lookup reads.
#[derive(Debug, Clone, Copy)]
enum When {
    /// The most recent rate on or before the date.
    On(NaiveDate),
    /// The most recent rate of all (beancount's `date=None`, which may be
    /// later than today).
    Latest,
}

impl From<Option<NaiveDate>> for When {
    fn from(date: Option<NaiveDate>) -> Self {
        date.map_or(Self::Latest, Self::On)
    }
}

/// The [`PriceDatabase`] → [`PriceOracle`](rustledger_returns::PriceOracle)
/// adapter returned by [`PriceDatabase::as_oracle`].
///
/// A pure pass-through to [`PriceDatabase::convert`] and
/// [`PriceDatabase::convert_via`] — the codebase's single such adapter (the
/// CLI's `report returns`, the component's `session.returns`, and the shared
/// `crate::returns` helpers all reach the returns engine through it), so the
/// returns engine reads prices by the same rule as BQL's `convert`.
pub struct PriceDbOracle<'a>(&'a PriceDatabase);

impl rustledger_returns::PriceOracle for PriceDbOracle<'_> {
    fn convert(&self, amount: &Amount, to_currency: &str, date: NaiveDate) -> Option<Amount> {
        self.0.convert(amount, to_currency, date)
    }

    fn convert_via(
        &self,
        amount: &Amount,
        value_currency: Option<&str>,
        to_currency: &str,
        date: NaiveDate,
    ) -> Option<Amount> {
        self.0
            .convert_via(amount, value_currency, to_currency, Some(date))
    }
}

impl PriceDatabase {
    /// Create a new empty price database.
    pub fn new() -> Self {
        Self {
            prices: HashMap::default(),
            raw_seq: Vec::new(),
            lookup: HashMap::default(),
        }
    }

    /// Build a price database from directives.
    ///
    /// Reads `Price` directives only — the user-written ones and any a
    /// plugin inserted (the `implicit_prices` plugin turns each priced
    /// posting into a `Price` directive). Like beancount's
    /// `build_price_map`, transaction postings are never read: a
    /// posting's `@` / `@@` price or cost feeds `convert()` / `value()`
    /// only when the ledger declares
    /// `plugin "beancount.plugins.implicit_prices"` (issue #3393, which
    /// removed the transaction-derived fallback added for #567 / #593).
    pub fn from_directives(directives: &[Directive]) -> Self {
        Self::from_prices(directives.iter())
    }

    /// Build a price database from the `Price` directives among
    /// `directives`, ignoring every other kind (see
    /// [`Self::from_directives`]).
    pub fn from_prices<'a>(directives: impl IntoIterator<Item = &'a Directive>) -> Self {
        let mut db = Self::new();
        for directive in directives {
            if let Directive::Price(price) = directive {
                db.add_price(price);
            }
        }
        db.sort_prices();
        db
    }

    /// Sort all price entries by date and rebuild the conversion
    /// index.
    ///
    /// Call this after adding prices to ensure lookups work correctly.
    pub fn sort_prices(&mut self) {
        for entries in self.prices.values_mut() {
            entries.sort_by_key(|e| e.date);
        }
        self.rebuild_lookup();
    }

    /// Rebuild the conversion index from the raw entries.
    ///
    /// A faithful port of Python beancount's `build_price_map` merge
    /// (`beancount/core/prices.py`), whose observable semantics are
    /// emergent from the build order and cannot be reproduced by
    /// per-lookup rules (issue #1759):
    ///
    /// 1. Group raw entries per `(base, quote)` pair, preserving
    ///    first-seen pair order and per-pair entry order (Python
    ///    dicts are insertion-ordered; the tie-breaks below depend
    ///    on it).
    /// 2. When both directions of a pair exist, invert the one with
    ///    fewer rates and merge it into the other ("swallow"). Zero
    ///    rates are dropped on inversion (zero-cost postings, e.g.
    ///    gifted options). On equal counts Python removes
    ///    `(quote, base)`, keeping whichever direction is reached
    ///    first in insertion order.
    /// 3. Sort each pair's list by date (stable, so same-date order
    ///    stays originals-then-inverted) and collapse to one rate per
    ///    date keeping the LAST — Python's
    ///    `sorted_uniquify(..., last=True)`.
    /// 4. Materialize the inverse of every surviving pair, so the
    ///    index is direction-blind at lookup time.
    ///
    /// Every inversion is Python's `ONE / rate` ([`py_div`]), so a reciprocal
    /// holds beancount's 28 significant digits (`1 / 0.9` is
    /// `1.111111111111111111111111111`, where `rust_decimal`'s own division
    /// gives 29), and a rate inverted twice (swallowed in step 2, inverted back
    /// in step 4) carries the same last-digit artifact as beancount's.
    fn rebuild_lookup(&mut self) {
        type Pair = (rustledger_core::Currency, rustledger_core::Currency);

        // Step 1: group per pair in insertion order.
        let mut order: Vec<Pair> = Vec::new();
        let mut index: HashMap<Pair, usize> = HashMap::default();
        let mut lists: Vec<Option<Vec<DatedRate>>> = Vec::new();
        for raw in &self.raw_seq {
            let key = (raw.base.clone(), raw.quote.clone());
            let i = *index.entry(key.clone()).or_insert_with(|| {
                order.push(key);
                lists.push(Some(Vec::new()));
                lists.len() - 1
            });
            if let Some(list) = &mut lists[i] {
                list.push((raw.date, Rate::declared(raw.rate)));
            }
        }

        // Step 2: swallow the direction with fewer rates.
        for i in 0..order.len() {
            let inv_key = (order[i].1.clone(), order[i].0.clone());
            let Some(&j) = index.get(&inv_key) else {
                continue;
            };
            if lists[i].is_none() || lists[j].is_none() {
                // Already swallowed when its inverse was visited —
                // matches Python's second visit being a no-op.
                continue;
            }
            let len_i = lists[i].as_ref().map_or(0, Vec::len);
            let len_j = lists[j].as_ref().map_or(0, Vec::len);
            let (keep, remove) = if len_i < len_j { (j, i) } else { (i, j) };
            let removed = lists[remove].take().unwrap_or_default();
            if let Some(target) = lists[keep].as_mut() {
                target.extend(
                    removed
                        .iter()
                        .filter_map(|&(d, rate)| Some((d, rate.reciprocal()?))),
                );
            }
        }

        // Step 3: stable date sort + one rate per date (last wins).
        let mut merged: Vec<(Pair, Vec<DatedRate>)> = Vec::new();
        for (i, key) in order.into_iter().enumerate() {
            let Some(mut list) = lists[i].take() else {
                continue;
            };
            list.sort_by_key(|entry| entry.0);
            let mut deduped: Vec<DatedRate> = Vec::with_capacity(list.len());
            for (d, rate) in list {
                match deduped.last_mut() {
                    Some(last) if last.0 == d => last.1 = rate,
                    _ => deduped.push((d, rate)),
                }
            }
            merged.push((key, deduped));
        }

        // Step 4: materialize all inverses. After step 2 at most one
        // direction per pair survives, so these inserts cannot
        // collide with a surviving forward list.
        self.lookup = HashMap::default();
        for ((base, quote), list) in merged {
            let inverted: Vec<DatedRate> = list
                .iter()
                .filter_map(|&(d, rate)| Some((d, rate.reciprocal()?)))
                .collect();
            self.lookup
                .entry(quote.clone())
                .or_default()
                .insert(base.clone(), inverted);
            self.lookup.entry(base).or_default().insert(quote, list);
        }
    }

    /// Add a price directive to the database.
    pub fn add_price(&mut self, price: &PriceDirective) {
        let entry = PriceEntry {
            date: price.date,
            price: price.amount.number,
            currency: price.amount.currency.clone(),
        };

        self.raw_seq.push(RawPrice {
            base: price.currency.clone(),
            quote: price.amount.currency.clone(),
            date: price.date,
            rate: price.amount.number,
        });
        self.prices
            .entry(price.currency.clone())
            .or_default()
            .push(entry);
    }

    /// Get the price of a currency on or before a given date.
    ///
    /// Returns the most recent rate for the pair from the conversion
    /// index — which holds both directions of every pair, so a rate
    /// declared as `quote → base` is found (inverted, as beancount
    /// inverts it) exactly like a direct one, with date recency deciding
    /// between them (#1759). This is bean-query's `getprice`.
    ///
    /// Only when the pair has no rate on or before `date` does it fall back
    /// to a chained lookup (A→B→C, see `best_chain`): a rustledger
    /// extension, reached only where bean-query's `getprice` is NULL.
    pub fn get_price(&self, base: &str, quote: &str, date: NaiveDate) -> Option<Decimal> {
        self.price(base, quote, When::On(date))
    }

    /// Get the latest price of a currency (most recent date).
    ///
    /// Same semantics as [`Self::get_price`], using each pair's most recent
    /// rate: bean-query's `getprice` without a date.
    pub fn get_latest_price(&self, base: &str, quote: &str) -> Option<Decimal> {
        self.price(base, quote, When::Latest)
    }

    /// Shared body of [`Self::get_price`] and [`Self::get_latest_price`].
    fn price(&self, base: &str, quote: &str, when: When) -> Option<Decimal> {
        // Same currency = price of 1
        if base == quote {
            return Some(Decimal::ONE);
        }
        if let Some((_, rate)) = self.rate(base, quote, when) {
            return Some(rate.value);
        }
        let (leg1, leg2) = self.best_chain(base, quote, when)?;
        leg2.chain_leg(leg1.chain_leg(Decimal::ONE)?)
    }

    /// The pair's rate for `when`, from the conversion index, with its date.
    fn rate(&self, base: &str, quote: &str, when: When) -> Option<DatedRate> {
        let list = self.lookup.get(base)?.get(quote)?;
        match when {
            When::On(date) => {
                let idx = list.partition_point(|entry| entry.0 <= date);
                (idx > 0).then(|| list[idx - 1])
            }
            When::Latest => list.last().copied(),
        }
    }

    /// The best one-hop chain from `base` to `quote`, as its two legs.
    ///
    /// This is a rustledger extension — beancount's price map has no
    /// transitive lookups, and answers an unreachable pair by leaving the
    /// amount unconverted (`convert`) or with NULL (`getprice`). So it is the
    /// LAST resort: every caller tries the pair itself first, and a position's
    /// conversion its cost currency next ([`Self::convert_via`]), both exactly
    /// as bean-query does, and reaches a chain only where those find nothing
    /// (#3453; `Q-25` in `docs/reference/compatibility.md`). One hop only; both
    /// legs read the bidirectional index, so no per-leg inverse handling is
    /// needed. The legs are applied by [`Rate::chain_leg`], from the rates as
    /// written.
    ///
    /// Both legs are dated the same way the caller asks for, so a leg that is
    /// merely NEWER than the other is fine: valuing a 07-10 stock close with
    /// an 07-11 exchange rate is ordinary, and refusing it would be stricter
    /// than any comparable tool.
    ///
    /// Paths are ranked by the evidence behind them rather than by spelling.
    /// A chain is only as current as its OLDEST leg -- multiplying a 2010
    /// `A -> B` by a 2024 `B -> C` yields a figure that looks 2024-dated but
    /// rests on 2010 data -- so the path whose oldest leg is most recent wins,
    /// then the one whose legs sit closest together, then the currency name so
    /// the order stays total and stable.
    ///
    /// This replaced a purely alphabetical tie-break. That rule reached only
    /// two pairs in the whole corpus, but it reached them for no reason: the
    /// real case is BTC to CNY routed via USD or USDT, where the answers
    /// differ by 68% purely because one route's quotes stop 16 months
    /// earlier, and `USD` happened to sort ahead of `USDT`.
    ///
    /// This does not make a stale chain unavailable, and deliberately so: a
    /// stale DIRECT price is returned without complaint too, so refusing only
    /// the chained case would be an inconsistent rule rather than a stricter
    /// one. Staleness as such is #2152.
    fn best_chain(&self, base: &str, quote: &str, when: When) -> Option<(Rate, Rate)> {
        type Ranked<'a> = (std::cmp::Reverse<NaiveDate>, i64, &'a str, Rate, Rate);
        let inner = self.lookup.get(base)?;
        let mut intermediates: Vec<&rustledger_core::Currency> = inner.keys().collect();
        intermediates.sort_unstable_by_key(|c| c.as_str());

        let mut best: Option<Ranked<'_>> = None;
        for intermediate in intermediates {
            if intermediate.as_str() == quote {
                continue; // Already tried direct
            }
            let Some((leg1_date, rate1)) = self.rate(base, intermediate.as_str(), when) else {
                continue;
            };
            let Some((leg2_date, rate2)) = self.rate(intermediate.as_str(), quote, when) else {
                continue;
            };
            // The chain is only as current as its oldest leg.
            let effective = leg1_date.min(leg2_date);
            let gap = i64::from((leg1_date - leg2_date).get_days().abs());
            let candidate = (
                std::cmp::Reverse(effective),
                gap,
                intermediate.as_str(),
                rate1,
                rate2,
            );
            let better = best.as_ref().is_none_or(|current| {
                (candidate.0, candidate.1, candidate.2) < (current.0, current.1, current.2)
            });
            if better {
                best = Some(candidate);
            }
        }
        best.map(|(_, _, _, rate1, rate2)| (rate1, rate2))
    }

    /// Convert an amount to a target currency.
    ///
    /// bean-query's `convert` of an amount: the pair's own rate on or before
    /// `date`, `number × rate` in Python's 28-digit context ([`py_mul`]).
    /// Where the pair has no rate, the chained lookup (`best_chain`)
    /// is a rustledger extension; bean-query leaves the amount unconverted
    /// there.
    ///
    /// Returns the converted amount, or `None` if no price is available — or
    /// if the converted value would leave `rust_decimal`'s range (#1863).
    /// Both callers already keep the raw units when this returns `None`, which
    /// is the right answer for an unrepresentable conversion too: showing the
    /// original amount is honest, showing a clamped one is not.
    pub fn convert(&self, amount: &Amount, to_currency: &str, date: NaiveDate) -> Option<Amount> {
        self.convert_via(amount, None, to_currency, Some(date))
    }

    /// Convert an amount using the latest available price.
    ///
    /// [`Self::convert`] with bean-query's `date=None`. `None` on no price OR
    /// on an unrepresentable product — see [`Self::convert`] for why those
    /// share a return value.
    pub fn convert_latest(&self, amount: &Amount, to_currency: &str) -> Option<Amount> {
        self.convert_via(amount, None, to_currency, None)
    }

    /// Convert a position's units to a target currency, through its value
    /// currency where the pair itself has no price.
    ///
    /// bean-query's `convert` of a position (beancount's
    /// `convert.convert_position`, `core/convert.py`): `value_currency` is
    /// the position's cost currency, or for a posting with no cost its price
    /// currency. In order:
    ///
    /// 1. the pair `units → to_currency` itself: `number × rate`;
    /// 2. else, when `value_currency` is not `to_currency`, one hop through
    ///    it: `number × rate1 × rate2`, both rates read for the same date
    ///    (`None` = the latest of each), each product in Python's 28-digit
    ///    context, as beancount multiplies;
    /// 3. else the chained lookup through any currency (`best_chain`),
    ///    the rustledger extension. bean-query leaves the units unconverted
    ///    here, so this step never changes an answer bean-query gives.
    ///
    /// `None` when no step finds a price, or when the converted value would
    /// leave `rust_decimal`'s range (see [`Self::convert`]).
    pub fn convert_via(
        &self,
        amount: &Amount,
        value_currency: Option<&str>,
        to_currency: &str,
        date: Option<NaiveDate>,
    ) -> Option<Amount> {
        if amount.currency == to_currency {
            return Some(amount.clone());
        }
        let when = When::from(date);
        let base = amount.currency.as_str();
        let number = if let Some((_, rate)) = self.rate(base, to_currency, when) {
            py_mul(amount.number, rate.value)?
        } else if let Some((rate1, rate2)) = value_currency
            .filter(|via| *via != to_currency)
            .and_then(|via| {
                let (_, rate1) = self.rate(base, via, when)?;
                let (_, rate2) = self.rate(via, to_currency, when)?;
                Some((rate1, rate2))
            })
        {
            py_mul(py_mul(amount.number, rate1.value)?, rate2.value)?
        } else {
            let (leg1, leg2) = self.best_chain(base, to_currency, when)?;
            leg2.chain_leg(leg1.chain_leg(amount.number)?)?
        };
        Some(Amount::new(number, to_currency))
    }

    /// Adapt this price index to the returns engine's
    /// [`PriceOracle`](rustledger_returns::PriceOracle) trait.
    ///
    /// The single `PriceDatabase` → `PriceOracle` bridge in the codebase, so
    /// `rustledger-returns` stays a leaf (it reaches prices only through the
    /// trait) and no consumer re-derives the adapter. Used by
    /// [`crate::returns::scope_returns`] / [`crate::returns::scopes_returns`] and
    /// the CLI/component returns paths.
    #[must_use]
    pub const fn as_oracle(&self) -> PriceDbOracle<'_> {
        PriceDbOracle(self)
    }

    /// Get all currencies that have prices defined.
    pub fn currencies(&self) -> impl Iterator<Item = &str> {
        self.prices.keys().map(rustledger_core::Currency::as_str)
    }

    /// Check if a currency has any prices defined.
    pub fn has_prices(&self, currency: &str) -> bool {
        self.prices.contains_key(currency)
    }

    /// Get the number of price entries.
    pub fn len(&self) -> usize {
        self.prices.values().map(Vec::len).sum()
    }

    /// Check if the database is empty.
    pub fn is_empty(&self) -> bool {
        self.prices.is_empty()
    }

    /// Iterate over every price entry as `(base, date, price, quote)`,
    /// grouped by base currency in no particular order. Each entry is
    /// one `Price` directive (user-written or plugin-inserted). The
    /// `#prices` BQL table is built from the directives instead, which keep
    /// their source order and metadata (#3493).
    pub fn iter_entries(&self) -> impl Iterator<Item = (&str, NaiveDate, Decimal, &str)> {
        self.prices.iter().flat_map(|(base, entries)| {
            entries
                .iter()
                .map(move |e| (base.as_str(), e.date, e.price, e.currency.as_str()))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;

    fn date(y: i32, m: u32, d: u32) -> NaiveDate {
        rustledger_core::naive_date(y, m, d).unwrap()
    }

    #[test]
    fn test_price_lookup() {
        let mut db = PriceDatabase::new();

        // Add some prices
        db.add_price(&PriceDirective {
            date: date(2024, 1, 1),
            currency: "AAPL".into(),
            amount: Amount::new(dec!(150.00), "USD"),
            meta: Default::default(),
        });

        db.add_price(&PriceDirective {
            date: date(2024, 6, 1),
            currency: "AAPL".into(),
            amount: Amount::new(dec!(180.00), "USD"),
            meta: Default::default(),
        });

        // Sort after adding
        db.sort_prices();

        // Lookup on exact date
        assert_eq!(
            db.get_price("AAPL", "USD", date(2024, 1, 1)),
            Some(dec!(150.00))
        );

        // Lookup on later date gets most recent
        assert_eq!(
            db.get_price("AAPL", "USD", date(2024, 6, 15)),
            Some(dec!(180.00))
        );

        // Lookup between dates gets earlier price
        assert_eq!(
            db.get_price("AAPL", "USD", date(2024, 3, 15)),
            Some(dec!(150.00))
        );

        // Lookup before any price returns None
        assert_eq!(db.get_price("AAPL", "USD", date(2023, 12, 31)), None);
    }

    #[test]
    fn test_inverse_price() {
        let mut db = PriceDatabase::new();

        // Add USD in terms of EUR
        db.add_price(&PriceDirective {
            date: date(2024, 1, 1),
            currency: "USD".into(),
            amount: Amount::new(dec!(0.92), "EUR"),
            meta: Default::default(),
        });

        // Sort
        db.sort_prices();

        // Can lookup USD->EUR
        assert_eq!(
            db.get_price("USD", "EUR", date(2024, 1, 1)),
            Some(dec!(0.92))
        );

        // Can lookup EUR->USD via inverse
        let inverse = db.get_price("EUR", "USD", date(2024, 1, 1)).unwrap();
        // 1/0.92 ≈ 1.087
        assert!(inverse > dec!(1.08) && inverse < dec!(1.09));
    }

    #[test]
    fn test_convert() {
        let mut db = PriceDatabase::new();

        db.add_price(&PriceDirective {
            date: date(2024, 1, 1),
            currency: "AAPL".into(),
            amount: Amount::new(dec!(150.00), "USD"),
            meta: Default::default(),
        });

        db.sort_prices();

        let shares = Amount::new(dec!(10), "AAPL");
        let usd = db.convert(&shares, "USD", date(2024, 1, 1)).unwrap();

        assert_eq!(usd.number, dec!(1500.00));
        assert_eq!(usd.currency, "USD");
    }

    #[test]
    fn test_same_currency_convert() {
        let db = PriceDatabase::new();
        let amount = Amount::new(dec!(100), "USD");

        let result = db.convert(&amount, "USD", date(2024, 1, 1)).unwrap();
        assert_eq!(result.number, dec!(100));
        assert_eq!(result.currency, "USD");
    }

    #[test]
    fn test_from_directives() {
        let directives = vec![
            Directive::Price(PriceDirective {
                date: date(2024, 1, 1),
                currency: "AAPL".into(),
                amount: Amount::new(dec!(150.00), "USD"),
                meta: Default::default(),
            }),
            Directive::Price(PriceDirective {
                date: date(2024, 1, 1),
                currency: "EUR".into(),
                amount: Amount::new(dec!(1.10), "USD"),
                meta: Default::default(),
            }),
        ];

        let db = PriceDatabase::from_directives(&directives);

        assert_eq!(db.len(), 2);
        assert!(db.has_prices("AAPL"));
        assert!(db.has_prices("EUR"));
    }

    #[test]
    fn test_chained_price_lookup() {
        let mut db = PriceDatabase::new();

        // Add AAPL -> USD price
        db.add_price(&PriceDirective {
            date: date(2024, 1, 1),
            currency: "AAPL".into(),
            amount: Amount::new(dec!(150.00), "USD"),
            meta: Default::default(),
        });

        // Add USD -> EUR price
        db.add_price(&PriceDirective {
            date: date(2024, 1, 1),
            currency: "USD".into(),
            amount: Amount::new(dec!(0.92), "EUR"),
            meta: Default::default(),
        });

        // Sort
        db.sort_prices();

        // Direct lookup AAPL -> USD works
        assert_eq!(
            db.get_price("AAPL", "USD", date(2024, 1, 1)),
            Some(dec!(150.00))
        );

        // Direct lookup USD -> EUR works
        assert_eq!(
            db.get_price("USD", "EUR", date(2024, 1, 1)),
            Some(dec!(0.92))
        );

        // Chained lookup AAPL -> EUR should work (AAPL -> USD -> EUR)
        // 150 USD * 0.92 EUR/USD = 138 EUR
        let chained = db.get_price("AAPL", "EUR", date(2024, 1, 1)).unwrap();
        assert_eq!(chained, dec!(138.00));
    }

    #[test]
    fn test_chained_price_with_inverse() {
        let mut db = PriceDatabase::new();

        // Add BTC -> USD price
        db.add_price(&PriceDirective {
            date: date(2024, 1, 1),
            currency: "BTC".into(),
            amount: Amount::new(dec!(40000.00), "USD"),
            meta: Default::default(),
        });

        // Add EUR -> USD price (inverse of what we need for USD -> EUR)
        db.add_price(&PriceDirective {
            date: date(2024, 1, 1),
            currency: "EUR".into(),
            amount: Amount::new(dec!(1.10), "USD"),
            meta: Default::default(),
        });

        // Sort
        db.sort_prices();

        // BTC -> EUR should work via BTC -> USD -> EUR
        // BTC -> USD = 40000
        // USD -> EUR = 1/1.10 ≈ 0.909
        // BTC -> EUR = 40000 / 1.10 ≈ 36363.63
        let chained = db.get_price("BTC", "EUR", date(2024, 1, 1)).unwrap();
        // 40000 / 1.10 = 36363.636363...
        assert!(chained > dec!(36363) && chained < dec!(36364));
    }

    /// When several one-hop paths exist, the best-supported one wins, and it
    /// is the same one every run.
    ///
    /// The three tests around this one each build a single chain, so nothing
    /// pinned the multi-path behavior: the ranking could have been dropped in
    /// a refactor and they would all still pass (#2152).
    ///
    /// Two properties, in order of what matters. First, a chain is only as
    /// current as its OLDEST leg, so the path resting on more recent data
    /// wins even when the other sorts first alphabetically -- this is the case
    /// that used to go the wrong way. Second, when the evidence is equally
    /// good the currency name breaks the tie, which is what keeps the answer
    /// repeatable rather than dependent on hash-map order.
    #[test]
    fn chained_price_prefers_the_better_supported_path() {
        // AAAA sorts first but its data stops in 2019; ZZZZ sorts last and is
        // current. Modeled on ledger_prices.beancount, where the real BTC to
        // CNY pair has exactly this shape and the two answers differ by 68%.
        let stale_vs_fresh = || {
            let mut db = PriceDatabase::new();
            db.add_price(&price(date(2019, 7, 16), "XCOIN", dec!(10757.30), "AAAA"));
            db.add_price(&price(date(2019, 7, 16), "AAAA", dec!(6.95), "CNY"));
            db.add_price(&price(date(2020, 11, 24), "XCOIN", dec!(19107.45), "ZZZZ"));
            db.add_price(&price(date(2020, 11, 24), "ZZZZ", dec!(6.5868), "CNY"));
            db.sort_prices();
            db
        };
        let db = stale_vs_fresh();
        assert_eq!(
            db.get_latest_price("XCOIN", "CNY"),
            Some(dec!(19107.45) * dec!(6.5868)),
            "the path with the more recent oldest-leg must win, not the one that sorts first",
        );
        assert_eq!(
            db.get_price("XCOIN", "CNY", date(2021, 1, 1)),
            Some(dec!(19107.45) * dec!(6.5868)),
            "the as-of variant must rank paths the same way the latest variant does",
        );

        // Equally-supported paths: same dates on both, so the name decides and
        // keeps the answer stable. Rebuilt repeatedly because the underlying
        // map is a hash map, and insertion-order luck shows up across
        // constructions rather than within one run.
        let equally_good = || {
            let mut db = PriceDatabase::new();
            db.add_price(&price(date(2024, 1, 5), "XCOIN", dec!(2.00), "AAA"));
            db.add_price(&price(date(2024, 1, 5), "AAA", dec!(10.00), "USD"));
            db.add_price(&price(date(2024, 1, 5), "XCOIN", dec!(5.00), "MMM"));
            db.add_price(&price(date(2024, 1, 5), "MMM", dec!(10.00), "USD"));
            db.sort_prices();
            db
        };
        for _ in 0..8 {
            let db = equally_good();
            assert_eq!(
                db.get_price("XCOIN", "USD", date(2024, 6, 1)),
                Some(dec!(20.00))
            );
            assert_eq!(db.get_latest_price("XCOIN", "USD"), Some(dec!(20.00)));
        }
    }

    #[test]
    fn test_chained_price_no_path() {
        let mut db = PriceDatabase::new();

        // Add AAPL -> USD price
        db.add_price(&PriceDirective {
            date: date(2024, 1, 1),
            currency: "AAPL".into(),
            amount: Amount::new(dec!(150.00), "USD"),
            meta: Default::default(),
        });

        // Add GBP -> EUR price (disconnected from USD)
        db.add_price(&PriceDirective {
            date: date(2024, 1, 1),
            currency: "GBP".into(),
            amount: Amount::new(dec!(1.17), "EUR"),
            meta: Default::default(),
        });

        // Sort
        db.sort_prices();

        // No path from AAPL to GBP
        assert_eq!(db.get_price("AAPL", "GBP", date(2024, 1, 1)), None);
    }

    // ============================================================================
    // Transaction postings never feed the database (issue #3393)
    // ============================================================================
    //
    // Beancount's `build_price_map` reads `Price` entries only. A
    // posting's `@` / `@@` price or cost reaches it only once the
    // `implicit_prices` plugin has inserted a `Price` directive for it,
    // so `from_directives` ignores transactions entirely.

    /// The posting shapes the `implicit_prices` plugin turns into a
    /// price — `@`, `@@`, cost only, cost plus `@` — add nothing to the
    /// database without that plugin.
    #[test]
    fn test_from_directives_ignores_transaction_prices() {
        use rustledger_core::{CostSpec, Posting, PriceAnnotation, Transaction};

        let per_unit_cost = |value| {
            CostSpec::default()
                .with_number(rustledger_core::CostNumber::PerUnit { value })
                .with_currency("EUR")
        };
        let directives = vec![
            // `@` per-unit annotation.
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "At")
                    .with_synthesized_posting(
                        Posting::new("Assets:Euro", Amount::new(dec!(100), "EUR"))
                            .with_price(PriceAnnotation::unit(Amount::new(dec!(1.10), "USD"))),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-110.00), "USD"),
                    )),
            ),
            // `@@` total annotation.
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "AtAt")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stocks", Amount::new(dec!(-10), "ABC"))
                            .with_price(PriceAnnotation::total(Amount::new(dec!(1500), "USD"))),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(1500), "USD"),
                    )),
            ),
            // Cost only.
            Directive::Transaction(
                Transaction::new(date(2024, 1, 10), "Cost")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stocks", Amount::new(dec!(10), "XYZ"))
                            .with_cost(per_unit_cost(dec!(50.00))),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-500.00), "EUR"),
                    )),
            ),
            // Cost plus `@`.
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Cost and price")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stocks", Amount::new(dec!(-5), "DEF"))
                            .with_cost(per_unit_cost(dec!(1.25)))
                            .with_price(PriceAnnotation::unit(Amount::new(dec!(1.40), "EUR"))),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(7.00), "EUR"),
                    )),
            ),
        ];

        let db = PriceDatabase::from_directives(&directives);

        assert!(db.is_empty());
        assert_eq!(db.len(), 0);
        assert_eq!(db.get_price("EUR", "USD", date(2024, 1, 15)), None);
        assert_eq!(db.get_price("ABC", "USD", date(2024, 1, 15)), None);
        assert_eq!(db.get_price("XYZ", "EUR", date(2024, 1, 10)), None);
        assert_eq!(db.get_price("DEF", "EUR", date(2024, 1, 15)), None);
        assert_eq!(
            db.convert_latest(&Amount::new(dec!(100), "EUR"), "USD"),
            None
        );
    }

    /// A transaction's `@` price does not override or add to a `price`
    /// directive: the latest rate is the directive's, even though the
    /// transaction is later and priced differently.
    #[test]
    fn test_from_directives_transaction_price_does_not_shadow_directive() {
        use rustledger_core::{Posting, PriceAnnotation, Transaction};

        let directives = vec![
            Directive::Price(PriceDirective {
                date: date(2024, 1, 10),
                currency: "ABC".into(),
                amount: Amount::new(dec!(1.30), "EUR"),
                meta: Default::default(),
            }),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Sell")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stocks", Amount::new(dec!(-5), "ABC"))
                            .with_price(PriceAnnotation::unit(Amount::new(dec!(1.40), "EUR"))),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(7.00), "EUR"),
                    )),
            ),
        ];

        let db = PriceDatabase::from_directives(&directives);

        assert_eq!(db.len(), 1);
        assert_eq!(db.get_latest_price("ABC", "EUR"), Some(dec!(1.30)));
        assert_eq!(
            db.get_price("ABC", "EUR", date(2024, 1, 15)),
            Some(dec!(1.30))
        );
    }

    /// With the `implicit_prices` plugin, its output — one Price
    /// directive per priced posting, appended next to the transactions
    /// it came from — is exactly what the database holds: two
    /// transactions on the same date at the same price give two
    /// entries (as bean-query's `#prices` shows, #1006), and the
    /// transactions themselves add none.
    #[test]
    fn test_from_directives_counts_plugin_prices_once() {
        use rustledger_core::{CostSpec, Posting, Transaction};

        let sale = |narration, units, cash| {
            Directive::Transaction(
                Transaction::new(date(2017, 12, 15), narration)
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(units, "BAM")).with_cost(
                            CostSpec::default()
                                .with_number(rustledger_core::CostNumber::PerUnit {
                                    value: dec!(0.5113),
                                })
                                .with_currency("EUR"),
                        ),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(cash, "EUR"),
                    )),
            )
        };
        let plugin_price = || {
            Directive::Price(PriceDirective {
                date: date(2017, 12, 15),
                currency: "BAM".into(),
                amount: Amount::new(dec!(0.5113), "EUR"),
                meta: Default::default(),
            })
        };
        let directives = vec![
            plugin_price(),
            plugin_price(),
            sale("Sale 1", dec!(-10), dec!(5.113)),
            sale("Sale 2", dec!(-20), dec!(10.226)),
        ];

        let db = PriceDatabase::from_directives(&directives);

        assert_eq!(db.len(), 2);
        assert_eq!(
            db.get_price("BAM", "EUR", date(2017, 12, 15)),
            Some(dec!(0.5113))
        );
    }

    // ============================================================================
    // Issue #1759 regressions — direction-blind date recency
    // ============================================================================
    //
    // Beancount's `build_price_map` materializes both directions of
    // every pair, so a lookup picks the most recent rate regardless
    // of which direction it was declared in. Pre-fix, rustledger
    // returned any direct entry before consulting the inverse
    // direction, so an OLDER direct rate shadowed a NEWER inverse
    // one.

    /// A reciprocal as beancount's price map holds it: `ONE / rate` in
    /// Python's 28-digit context.
    fn recip(rate: Decimal) -> Decimal {
        py_div(Decimal::ONE, rate).expect("a nonzero rate")
    }

    fn price(date_: NaiveDate, base: &str, number: Decimal, quote: &str) -> PriceDirective {
        PriceDirective {
            date: date_,
            currency: base.into(),
            amount: Amount::new(number, quote),
            meta: Default::default(),
        }
    }

    /// The core #1759 shape: USD→GBP declared on the 12th, GBP→USD
    /// declared on the 13th. The newer inverse must win for USD→GBP.
    #[test]
    fn test_newer_inverse_beats_older_direct() {
        let mut db = PriceDatabase::new();
        db.add_price(&price(date(2026, 7, 12), "USD", dec!(0.7472), "GBP"));
        db.add_price(&price(date(2026, 7, 13), "GBP", dec!(1.2655), "USD"));
        db.sort_prices();

        // Latest USD→GBP is the 13th's inverted GBP→USD rate.
        assert_eq!(db.get_latest_price("USD", "GBP"), Some(recip(dec!(1.2655))));
        assert_eq!(
            db.get_price("USD", "GBP", date(2026, 7, 13)),
            Some(recip(dec!(1.2655)))
        );
        // On the 12th the direct rate is still the most recent.
        assert_eq!(
            db.get_price("USD", "GBP", date(2026, 7, 12)),
            Some(dec!(0.7472))
        );
        // And the other direction mirrors it.
        assert_eq!(db.get_latest_price("GBP", "USD"), Some(dec!(1.2655)));
        assert_eq!(
            db.get_price("GBP", "USD", date(2026, 7, 12)),
            Some(recip(dec!(0.7472)))
        );
    }

    /// Symmetric sanity: when the DIRECT rate is newer it still wins.
    #[test]
    fn test_newer_direct_beats_older_inverse() {
        let mut db = PriceDatabase::new();
        db.add_price(&price(date(2026, 7, 12), "GBP", dec!(1.2655), "USD"));
        db.add_price(&price(date(2026, 7, 13), "USD", dec!(0.7472), "GBP"));
        db.sort_prices();

        // Equal counts: beancount swallows USD→GBP into GBP→USD as `1 / 0.7472`
        // and inverts it back, so its 0.7472 reads back as beancount's
        // double reciprocal, the digits bean-query's `getprice` shows.
        assert_eq!(
            db.get_latest_price("USD", "GBP"),
            Some(dec!(0.7471999999999999999999999999))
        );
        assert_eq!(
            db.get_latest_price("USD", "GBP"),
            Some(recip(recip(dec!(0.7472))))
        );
    }

    /// The swallow rule: the direction with fewer rates is inverted
    /// into the one with more, and date recency is decided on the
    /// merged list.
    #[test]
    fn test_swallow_smaller_direction_into_larger() {
        let mut db = PriceDatabase::new();
        db.add_price(&price(date(2026, 7, 10), "USD", dec!(0.75), "GBP"));
        db.add_price(&price(date(2026, 7, 12), "USD", dec!(0.7472), "GBP"));
        db.add_price(&price(date(2026, 7, 13), "GBP", dec!(1.2655), "USD"));
        db.sort_prices();

        // Merged USD→GBP list: 10th direct, 12th direct, 13th inverted.
        assert_eq!(
            db.get_price("USD", "GBP", date(2026, 7, 11)),
            Some(dec!(0.75))
        );
        assert_eq!(
            db.get_price("USD", "GBP", date(2026, 7, 12)),
            Some(dec!(0.7472))
        );
        assert_eq!(db.get_latest_price("USD", "GBP"), Some(recip(dec!(1.2655))));
    }

    /// Same-date tie between a direct and an inverse rate: Python's
    /// `sorted_uniquify(..., last=True)` keeps ONE rate per date, and
    /// with equal counts the first-seen direction survives the
    /// swallow, so its list is [direct, appended-inverted] and the
    /// inverted rate wins the stable sort's last position.
    #[test]
    fn test_same_date_direct_and_inverse_last_wins() {
        let mut db = PriceDatabase::new();
        db.add_price(&price(date(2026, 7, 12), "USD", dec!(0.75), "GBP"));
        db.add_price(&price(date(2026, 7, 12), "GBP", dec!(1.25), "USD"));
        db.sort_prices();

        // 1/1.25 = 0.8 — the inverted entry replaces the direct one.
        assert_eq!(
            db.get_price("USD", "GBP", date(2026, 7, 12)),
            Some(dec!(0.8))
        );
        assert_eq!(db.get_latest_price("GBP", "USD"), Some(dec!(1.25)));
    }

    /// Zero rates (zero-cost postings, e.g. gifted options) stay in
    /// their declared direction but are never inverted — no division
    /// by zero, and the reverse direction simply has no rate.
    #[test]
    fn test_zero_rate_not_inverted() {
        let mut db = PriceDatabase::new();
        db.add_price(&price(date(2026, 7, 12), "OPT", Decimal::ZERO, "USD"));
        db.sort_prices();

        assert_eq!(
            db.get_price("OPT", "USD", date(2026, 7, 12)),
            Some(Decimal::ZERO)
        );
        assert_eq!(db.get_price("USD", "OPT", date(2026, 7, 12)), None);
    }

    /// End-to-end #1759 shape via `from_directives`: the Price
    /// directives the `implicit_prices` plugin emits for the issue's
    /// Format C (`12.70 USD @@ 9.49 GBP`, USD→GBP on the 12th) and
    /// Format D (`-18.68 GBP @ 1.2655 USD`, GBP→USD on the 13th). The
    /// newer one, declared as the inverse, wins.
    #[test]
    fn test_plugin_inverse_price_wins_by_date() {
        let directives = vec![
            Directive::Price(price(
                date(2026, 7, 12),
                "USD",
                dec!(9.49) / dec!(12.70),
                "GBP",
            )),
            Directive::Price(price(date(2026, 7, 13), "GBP", dec!(1.2655), "USD")),
        ];
        let db = PriceDatabase::from_directives(&directives);

        // Beancount converts 100 USD to 79.02 GBP using the 13th's
        // inverted rate, not 74.72 GBP from the 12th's direct one.
        let converted = db
            .convert_latest(&Amount::new(dec!(100.00), "USD"), "GBP")
            .expect("USD→GBP rate available");
        assert_eq!(converted.number.round_dp(2), dec!(79.02));

        // The raw provenance store is untouched by the index build:
        // both entries remain, in their declared directions.
        assert_eq!(db.len(), 2);
    }

    /// Chained lookups go through the bidirectional index too: an
    /// inverse-declared leg participates in an A→B→C path with the
    /// same date-recency rule per leg.
    #[test]
    fn test_chained_lookup_uses_newest_rate_per_leg() {
        let mut db = PriceDatabase::new();
        // AAPL→USD.
        db.add_price(&price(date(2026, 7, 10), "AAPL", dec!(150.00), "USD"));
        // USD→EUR twice: old direct, newer inverse.
        db.add_price(&price(date(2026, 7, 11), "USD", dec!(0.92), "EUR"));
        db.add_price(&price(date(2026, 7, 12), "EUR", dec!(1.10), "USD"));
        db.sort_prices();

        // AAPL→EUR = 150 / 1.10, not 150 × 0.92: the inverted leg divides by
        // the rate as written (#3453).
        assert_eq!(
            db.get_latest_price("AAPL", "EUR"),
            Some(py_div(dec!(150.00), dec!(1.10)).unwrap())
        );
    }

    // ============================================================================
    // Issue #3453 — the pair, then the cost currency, then a chain
    // ============================================================================

    /// The issue's ledger: a path through the position's cost currency (USD)
    /// and one through GBP, quoted on the same day. A position goes through
    /// its cost currency, as beancount's `convert_position` does; a bare
    /// amount has none, so only the chain answers it, and the chain's ranking
    /// (#2158) picks GBP.
    #[test]
    fn test_convert_via_takes_the_cost_currency_before_any_chain() {
        let mut db = PriceDatabase::new();
        db.add_price(&price(date(2024, 1, 1), "HOOL", dec!(100), "USD"));
        db.add_price(&price(date(2024, 1, 1), "USD", dec!(0.90), "EUR"));
        db.add_price(&price(date(2024, 1, 1), "HOOL", dec!(80), "GBP"));
        db.add_price(&price(date(2024, 1, 1), "GBP", dec!(1.20), "EUR"));
        db.sort_prices();
        let units = Amount::new(dec!(10), "HOOL");

        for date_ in [Some(date(2024, 6, 1)), None] {
            let via_cost = db.convert_via(&units, Some("USD"), "EUR", date_).unwrap();
            assert_eq!(via_cost, Amount::new(dec!(900.00), "EUR"));
            let bare = db.convert_via(&units, None, "EUR", date_).unwrap();
            assert_eq!(bare, Amount::new(dec!(960.00), "EUR"));
        }
        // The value currency is only a fallback: a direct price wins.
        db.add_price(&price(date(2024, 1, 1), "HOOL", dec!(95), "EUR"));
        db.sort_prices();
        assert_eq!(
            db.convert_via(&units, Some("USD"), "EUR", None).unwrap(),
            Amount::new(dec!(950), "EUR")
        );
    }

    /// The hop reads both legs for the same date, as beancount does: before
    /// the second leg was quoted, it does not complete, and the chain (here
    /// through no other currency) finds nothing either.
    #[test]
    fn test_convert_via_reads_both_legs_on_the_same_date() {
        let mut db = PriceDatabase::new();
        db.add_price(&price(date(2024, 1, 1), "HOOL", dec!(100), "USD"));
        db.add_price(&price(date(2024, 3, 1), "USD", dec!(0.90), "EUR"));
        db.sort_prices();
        let units = Amount::new(dec!(10), "HOOL");

        assert_eq!(
            db.convert_via(&units, Some("USD"), "EUR", Some(date(2024, 2, 1))),
            None
        );
        assert_eq!(
            db.convert_via(&units, Some("USD"), "EUR", Some(date(2024, 3, 1))),
            Some(Amount::new(dec!(900.00), "EUR"))
        );
    }

    /// A chain through a price declared the other way round divides by the
    /// written rate: the issue's `4.80 SAR per GBP` over `3.75 SAR per USD`
    /// is exactly `1.28`, with no digit left over from a stored `1 / 3.75`.
    #[test]
    fn test_chained_price_divides_by_an_inverted_legs_written_rate() {
        let mut db = PriceDatabase::new();
        db.add_price(&price(date(2024, 1, 1), "GBP", dec!(4.80), "SAR"));
        db.add_price(&price(date(2024, 1, 1), "USD", dec!(3.75), "SAR"));
        db.sort_prices();

        assert_eq!(db.get_latest_price("GBP", "USD"), Some(dec!(1.28)));
        let converted = db
            .convert_latest(&Amount::new(dec!(100.00), "GBP"), "USD")
            .unwrap();
        assert_eq!(converted.number.to_string(), "128.00");
        let back = db
            .convert_latest(&Amount::new(dec!(128.00), "USD"), "GBP")
            .unwrap();
        assert_eq!(back.number.to_string(), "100.00");
    }
}
