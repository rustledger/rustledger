//! Beancount booking engine with interpolation.
//!
//! This crate provides:
//! - Transaction interpolation (filling in missing amounts)
//! - Transaction balancing verification
//! - Tolerance calculation
//!
//! # Interpolation
//!
//! When a transaction has exactly one posting per currency without an amount,
//! that amount can be calculated to make the transaction balance.
//!
//! ```ignore
//! use rustledger_booking::interpolate;
//!
//! // Transaction with one missing amount
//! // 2024-01-15 * "Groceries"
//! //   Expenses:Food  50.00 USD
//! //   Assets:Cash               <- amount inferred as -50.00 USD
//! ```

#![forbid(unsafe_code)]
#![warn(missing_docs)]

mod book;
mod disposal;
mod interpolate;
mod pad;
mod record;
mod unread;

pub use book::{
    AppliedTransaction, BOOKING_FAILURE_CODE, Balances, BookedTransaction, BookingEngine,
    BookingError, CapitalGain, LedgerBookResult, PreBooked, PreBooker, RealizeError,
    TransactionReplay, account_balances, book, book_transactions, clear_interpolated_marks,
    posting_lot_total, present_inventory,
};
pub use disposal::UnclassifiedDisposal;
pub use interpolate::{
    AmbiguousElision, InterpolationError, InterpolationResult, Rollback, UnknownGroup,
    ambiguous_elision, elided_unknown_groups, interpolate, interpolate_in_place,
    interpolate_with_tolerance_map, interpolate_with_tolerances,
};
pub use pad::{
    PadError, PadOrigin, PadPlan, PadResult, PaddedAtCost, Padding, PlannedPadding,
    SYNTH_PAD_NARRATION_PREFIX, SourcePosition, UnusedPad, balance_tolerance, is_synthesized_pad,
    merge_with_padding, merge_with_padding_owned, merge_with_padding_spanned,
    pad_plan_reads_positions, pad_view, plan_pads, process_pads, process_pads_at,
};
pub use record::BookingRecord;
pub use unread::UnreadInventories;

use bigdecimal::BigDecimal;
use rust_decimal::Decimal;
use rust_decimal::prelude::Signed;
use rustc_hash::FxHashMap;
use rustledger_core::{Amount, Currency, IncompleteAmount, Transaction};

/// Beancount's default `tolerance_multiplier` option, 0.5: for a caller that
/// has no ledger options, such as a WIT call that carries none.
pub const DEFAULT_TOLERANCE_MULTIPLIER: Decimal = Decimal::from_parts(5, 0, 0, false, 1);

/// Option knobs for [`transaction_tolerances`], mirroring the ledger options
/// that drive tolerance inference (`tolerance_multiplier`,
/// `infer_tolerance_from_cost`, `inferred_tolerance_default`).
#[derive(Debug, Clone)]
pub struct ToleranceOptions<'a> {
    /// Multiplier applied to each amount's quantum (beancount default 0.5).
    pub multiplier: Decimal,
    /// Whether per-unit costs and prices feed the tolerance (accumulated,
    /// then max'd per currency), per `option "infer_tolerance_from_cost"`.
    pub infer_from_cost: bool,
    /// Per-currency tolerances from `option "inferred_tolerance_default"`,
    /// as beancount applies them (#2685): a named currency's default is a
    /// floor for that currency wherever the transaction mentions it (units,
    /// cost or price); the key `"*"` is not a floor but the fallback for a
    /// mentioned currency left with no tolerance at all.
    pub defaults: &'a FxHashMap<String, Decimal>,
}

/// Owned counterpart of [`ToleranceOptions`].
///
/// For holders that outlive any one borrow — the booking engine carries one
/// across a whole ledger so every transaction it interpolates rounds against
/// the ledger's own knobs.
#[derive(Debug, Clone)]
pub struct TolerancePolicy {
    /// See [`ToleranceOptions::multiplier`].
    pub multiplier: Decimal,
    /// See [`ToleranceOptions::infer_from_cost`].
    pub infer_from_cost: bool,
    /// See [`ToleranceOptions::defaults`].
    pub defaults: FxHashMap<String, Decimal>,
}

impl Default for TolerancePolicy {
    /// Beancount's defaults: `inferred_tolerance_multiplier` 0.5,
    /// `infer_tolerance_from_cost` false, no `inferred_tolerance_default`.
    ///
    /// Written by hand rather than derived on purpose. A derived `Default`
    /// would give `multiplier: 0`, which reads downstream as "this currency
    /// has no tolerance" and would silently switch off both the balance
    /// check's slack and interpolation's quantization.
    fn default() -> Self {
        Self {
            multiplier: DEFAULT_TOLERANCE_MULTIPLIER,
            infer_from_cost: false,
            defaults: FxHashMap::default(),
        }
    }
}

impl TolerancePolicy {
    /// Borrowed view, for passing to [`transaction_tolerances`].
    #[must_use]
    pub const fn options(&self) -> ToleranceOptions<'_> {
        ToleranceOptions {
            multiplier: self.multiplier,
            infer_from_cost: self.infer_from_cost,
            defaults: &self.defaults,
        }
    }
}

/// Calculate the quantum (smallest unit) of a decimal number based on its precision.
/// For example: 10.436 has quantum 0.001, 100.00 has quantum 0.01
#[must_use]
pub fn decimal_quantum(value: Decimal) -> Decimal {
    let scale = value.scale();
    if scale == 0 {
        Decimal::ONE
    } else {
        Decimal::new(1, scale)
    }
}

/// Calculate per-currency balance tolerances for a transaction — the
/// canonical tolerance semantics used by the validation pipeline.
///
/// This is the tolerance model that decides whether a transaction balances
/// (beancount's `infer_tolerance_from_quantum`): each posting amount with
/// decimal places contributes `quantum(amount) x multiplier`, max'd per
/// currency; integer amounts contribute nothing (exact balance required).
///
/// When `infer_tolerance_from_cost` is enabled, each posting's cost and
/// price contribute `min(units_quantum * multiplier * number, 0.5)`, capped
/// at beancount's `MAXIMUM_TOLERANCE` one contribution at a time (#2717);
/// these contributions are ACCUMULATED (summed) per cost or price currency
/// across the transaction's postings, and the accumulated value is then
/// max'd against the base quantum tolerance for that currency. The number
/// is the per-unit cost, or for a cost spec as written the minimum over its
/// per-unit and total numbers (`cost_contribution`), and the per-unit
/// price, which for `@@` is the total over the units.
///
/// A tolerance needing more digits than a `Decimal` holds is rounded DOWN,
/// so the balance check is never looser than the exact tolerance (#2582).
/// Interpolation's rounding grid is rounded to nearest instead (see
/// `InterpolationTolerances`).
#[must_use]
pub fn transaction_tolerances(
    txn: &Transaction,
    opts: &ToleranceOptions<'_>,
) -> FxHashMap<rustledger_core::Currency, Decimal> {
    tolerances_rounded(txn, opts, ToleranceRounding::Down).0
}

/// The tolerances interpolation rounds with (#2582): the grid a solved
/// number is quantized to, from the transaction AS WRITTEN (see
/// `BookingEngine::prepare` for why). Whether the quantized amount is kept is
/// judged against the balance check's own tolerance on the booked
/// transaction instead ([`balance_check_tolerance`], #2591).
///
/// The grid is `written`, the balance check's computation
/// ([`transaction_tolerances`], rounded down) on the written transaction,
/// unless a tolerance needed more digits than a `Decimal` holds: then it is
/// `grid`, the same computation rounded to nearest. `grid` is `None` for
/// every ordinary transaction, so only such a one pays for the second
/// computation.
#[derive(Debug, Clone)]
pub(crate) struct InterpolationTolerances {
    pub(crate) written: FxHashMap<rustledger_core::Currency, Decimal>,
    pub(crate) grid: Option<FxHashMap<rustledger_core::Currency, Decimal>>,
    /// The `*` of `option "inferred_tolerance_default"`, for a currency the
    /// transaction as written does not mention, so neither map holds it: one
    /// booking reads off an account's balance (`Assets:Cash  @ 1.25 USD` solved
    /// in EUR, #3413). Beancount's tolerance map answers every lookup with the
    /// `*` default, so it rounds such a number to that grid too.
    pub(crate) default: Option<Decimal>,
}

/// The tolerance the balance check will give `currency` on the transaction
/// booking produces, from `booked`, [`transaction_tolerances`] of the
/// transaction being interpolated with every posting solved so far flagged
/// (and so left out, #3414).
///
/// A currency `booked` does not list is one no posting mentions yet: the
/// posting being solved will, and [`transaction_tolerances`] gives a
/// mentioned currency with no tolerance of its own its named
/// `inferred_tolerance_default`, else the `*` one, else none (an exact
/// balance).
pub(crate) fn balance_check_tolerance(
    booked: &FxHashMap<rustledger_core::Currency, Decimal>,
    opts: &ToleranceOptions<'_>,
    currency: &rustledger_core::Currency,
) -> Option<Decimal> {
    booked.get(currency).copied().or_else(|| {
        opts.defaults
            .get(currency.as_str())
            .or_else(|| opts.defaults.get("*"))
            .copied()
    })
}

/// The tolerances booking interpolates with: see [`InterpolationTolerances`].
///
/// Rounding down is right for the check and wrong for the grid. The grid is
/// the last digit of `2 x tolerance`, so `0.0049999…9` (28 digits, the floor
/// of an exact `0.00499999999999999999999999995`) quantizes nothing where
/// `0.005` quantizes to cents, and an auto-posting booked
/// `-0.9999999999999999999999999999` where beancount, which rounds its
/// tolerances to 28 digits, books `-1.00` (#2582 review).
#[must_use]
pub(crate) fn interpolation_tolerances(
    txn: &Transaction,
    opts: &ToleranceOptions<'_>,
) -> InterpolationTolerances {
    let (written, rounded) = tolerances_rounded(txn, opts, ToleranceRounding::Down);
    let grid = rounded.then(|| tolerances_rounded(txn, opts, ToleranceRounding::Nearest).0);
    InterpolationTolerances {
        written,
        grid,
        default: opts.defaults.get("*").copied(),
    }
}

/// Which way a tolerance needing more digits than a `Decimal` holds rounds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ToleranceRounding {
    /// Toward negative infinity: never looser, for the balance check.
    Down,
    /// To nearest: for interpolation's rounding grid.
    Nearest,
}

/// Whether booking interpolated `posting`: it carries the interpolation mark
/// plugins see ([`rustledger_core::AUTOMATIC_META`]; presence is what counts,
/// as in beancount), or the flag booking sets on every posting it solves and
/// the loader keeps after removing the mark
/// ([`rustledger_core::Posting::solved`], #3414).
fn is_interpolated(posting: &rustledger_core::Posting) -> bool {
    posting.is_interpolated() || posting.meta.contains_key(rustledger_core::AUTOMATIC_META)
}

fn tolerances_rounded(
    txn: &Transaction,
    opts: &ToleranceOptions<'_>,
    rounding: ToleranceRounding,
) -> (FxHashMap<rustledger_core::Currency, Decimal>, bool) {
    // Whether any tolerance needed rounding (its exact value has no `Decimal`).
    let mut rounded = false;
    // Pre-allocate for typical case (1-2 currencies)
    let mut tolerances: FxHashMap<rustledger_core::Currency, Decimal> =
        FxHashMap::with_capacity_and_hasher(txn.postings.len().min(4), Default::default());

    // Default tolerance based on quantum of amounts in postings.
    // Only amounts with decimal places contribute (Python's `if expo < 0:` guard).
    // Integer amounts (scale=0) don't contribute — if all amounts for a currency
    // are integers, the tolerance for that currency stays at 0 (exact balance required).
    for posting in &txn.postings {
        // A posting booking interpolated carries no precision of its own,
        // so it widens nothing, as in beancount's `infer_tolerances`, which
        // skips a posting marked `__automatic__`. A plugin sees the mark
        // (#2653), the balance check the flag booking sets in its place
        // (#3414): beancount's check leaves the posting out too, so a
        // quantized auto-posting does not narrow its currency's tolerance
        // below the `inferred_tolerance_default` it was rounded to. Booking
        // computes its own tolerances before marking anything.
        if is_interpolated(posting) {
            continue;
        }
        if let Some(units) = posting.amount()
            && units.number.scale() > 0
        {
            let quantum = decimal_quantum(units.number);
            // Use half the quantum as base tolerance (like Python beancount).
            // Exact, or rounded DOWN when the product needs more digits than
            // a `Decimal` holds (a multiplier written to many places): a bare
            // `*` rounds to nearest, which can widen the tolerance (#2582).
            let base_tolerance = rustledger_core::checked_mul_exact(quantum, opts.multiplier)
                .unwrap_or_else(|| {
                    rounded = true;
                    ToleranceSum::Exact(to_big(quantum) * to_big(opts.multiplier)).value(rounding)
                });

            tolerances
                .entry(units.currency.clone())
                .and_modify(|t| *t = (*t).max(base_tolerance))
                .or_insert(base_tolerance);
        }
    }

    // Calculate cost-inferred tolerance if enabled.
    // In Python, cost/price tolerance is only computed for postings where units
    // have decimal places (expo < 0). Each contribution is capped at
    // `MAXIMUM_TOLERANCE`, the capped contributions are ACCUMULATED (summed)
    // across postings, then max'd with the existing tolerance per currency.
    if opts.infer_from_cost {
        // Accumulated cost/price tolerances per currency
        let mut cost_tolerances: FxHashMap<rustledger_core::Currency, ToleranceSum> =
            FxHashMap::with_capacity_and_hasher(txn.postings.len().min(4), Default::default());

        for posting in &txn.postings {
            if is_interpolated(posting) {
                continue;
            }
            // A units number written without its currency counts here too
            // (#2465): beancount's `infer_tolerances` reads `units.number`
            // whatever the currency, and only the units tolerance lands under
            // the MISSING currency (which is why the loop above skips it). The
            // cost or price tolerance it implies is keyed by the cost or price
            // currency, which is written. Skipping it left an auto-posting
            // beside `-5.5 {10 USD}` unquantized (`44.75` where beancount, and
            // rledger with `HOOL` written, book `45`).
            let units_number = match &posting.units {
                Some(rustledger_core::IncompleteAmount::Complete(units)) => Some(units.number),
                Some(rustledger_core::IncompleteAmount::NumberOnly(number)) => Some(*number),
                _ => None,
            };
            if let Some(units_number) = units_number {
                // Only process postings with decimal amounts (Python: if expo < 0)
                if units_number.scale() == 0 {
                    continue;
                }
                let units_quantum = decimal_quantum(units_number);

                // Each contribution is CAPPED at `MAXIMUM_TOLERANCE` (0.5)
                // before it joins the sum, as in beancount's
                // `infer_tolerances` (#2717). Uncapped, `10.0 X {100000 USD}`
                // allowed 5,000 USD of imbalance where beancount allows 0.5.
                if let Some(cost_spec) = &posting.cost
                    && let Some(cost_currency) = &cost_spec.currency
                {
                    cost_tolerances
                        .entry(cost_currency.clone())
                        .or_default()
                        .add(cost_contribution(
                            units_quantum,
                            opts.multiplier,
                            cost_spec.number.as_ref(),
                        ));
                }

                // Price contribution: only complete amounts contribute
                // (incomplete/empty price annotations are filled in by
                // interpolation later).
                if let Some(price) = &posting.price
                    && let Some(price_amt) = price
                        .amount
                        .as_ref()
                        .and_then(rustledger_core::IncompleteAmount::as_amount)
                {
                    cost_tolerances
                        .entry(price_amt.currency.clone())
                        .or_default()
                        .add(price_contribution(
                            units_quantum,
                            opts.multiplier,
                            price.kind,
                            price_amt.number,
                            units_number,
                        ));
                }
            }
        }

        // Merge cost tolerances: take max of existing and cost-inferred
        for (currency, cost_tol) in cost_tolerances {
            rounded |= matches!(cost_tol, ToleranceSum::Exact(_));
            let cost_tol = cost_tol.value(rounding);
            tolerances
                .entry(currency)
                .and_modify(|t| *t = (*t).max(cost_tol))
                .or_insert(cost_tol);
        }
    }

    // Apply `inferred_tolerance_default`, by beancount's rule
    // (`interpolate.infer_tolerances`, #2685):
    //
    // * A NAMED currency's default is a floor, and only for a currency the
    //   transaction mentions (as units, cost or price currency): beancount
    //   seeds its dict with the defaults of the currencies it has seen, then
    //   `max`es every inferred tolerance into it.
    // * `*` is NOT a floor. Beancount pops it at the end and makes it the
    //   dict's default value, so it reaches only a currency left with no
    //   tolerance at all (its amounts all integers, say). Flooring every
    //   currency with it let `*:0.05` pass a two-decimal transaction off by
    //   0.04, which beancount rejects. Every consumer of this map looks up a
    //   currency the transaction mentions and treats a missing one as zero,
    //   so `*` is written under each mentioned currency still missing here.
    if !opts.defaults.is_empty() {
        let mut seen: smallvec::SmallVec<[Currency; 4]> = smallvec::SmallVec::new();
        let mut see = |currency: &Currency| {
            if !seen.contains(currency) {
                seen.push(currency.clone());
            }
        };
        for posting in &txn.postings {
            match &posting.units {
                Some(IncompleteAmount::Complete(units)) => see(&units.currency),
                Some(IncompleteAmount::CurrencyOnly(currency)) => see(currency),
                _ => {}
            }
            if let Some(currency) = posting.cost.as_ref().and_then(|c| c.currency.as_ref()) {
                see(currency);
            }
            match posting.price.as_ref().and_then(|p| p.amount.as_ref()) {
                Some(IncompleteAmount::Complete(price)) => see(&price.currency),
                Some(IncompleteAmount::CurrencyOnly(currency)) => see(currency),
                _ => {}
            }
        }
        let wildcard = opts.defaults.get("*");
        for currency in seen {
            let named = opts.defaults.get(currency.as_str());
            match tolerances.entry(currency) {
                std::collections::hash_map::Entry::Occupied(mut entry) => {
                    if let Some(named) = named {
                        let t = entry.get_mut();
                        *t = (*t).max(*named);
                    }
                }
                std::collections::hash_map::Entry::Vacant(entry) => {
                    if let Some(default) = named.or(wildcard) {
                        entry.insert(*default);
                    }
                }
            }
        }
    }

    (tolerances, rounded)
}

/// The largest tolerance one cost or price can contribute: beancount's
/// `interpolate.MAXIMUM_TOLERANCE` (#2717).
const MAXIMUM_TOLERANCE: Decimal = Decimal::from_parts(5, 0, 0, false, 1);

/// A cost or price number a contribution multiplies the units tolerance by.
#[derive(Debug, Clone, Copy)]
enum Rate {
    /// A number as written (or as booking left it).
    Number(Decimal),
    /// `total / |units|`, a `@@` price whose per-unit number has no `Decimal`
    /// (`rustledger_core::per_unit_price` is `None`), divided exactly.
    Quotient { total: Decimal, units: Decimal },
}

/// A posting's capped cost contribution, as beancount's `infer_tolerances`
/// computes it for a `Cost` (after booking) or a `CostSpec` (as written).
///
/// A `Cost` is one per-unit number: `min(tolerance x number, 0.5)`. That is
/// [`CostNumber::PerUnit`] and booking's [`CostNumber::PerUnitFromTotal`],
/// whose per-unit number is the booked `Cost`'s.
///
/// A `CostSpec` takes the minimum over `number_per` and `number_total`,
/// skipping a missing one, starting from 0.5. Beancount's parser reads
/// `{{T}}` as `number_per = 0`, `number_total = T`, so a total cost written
/// so contributes `min(0, tolerance x T)`, zero for a positive total, and
/// still names the currency. `{USD}` (no number at all) contributes 0.5.
///
/// [`CostNumber::Compound`] cannot tell an omitted side from a written zero
/// (`{# 10 USD}` and `{0 # 10 USD}` parse alike), so a zero side counts as
/// omitted, which is beancount's reading of the one-sided forms. A written
/// `0 #` contributes `min(0.5, tolerance x total)` where beancount
/// contributes 0: a deliberate divergence, for a form no real ledger writes.
/// With both sides written zero (`{0 # 0}`) both count as omitted, so the
/// cost contributes the 0.5 cap where beancount contributes 0 — the same
/// divergence, taken twice.
///
/// [`CostNumber::PerUnit`]: rustledger_core::CostNumber::PerUnit
/// [`CostNumber::PerUnitFromTotal`]: rustledger_core::CostNumber::PerUnitFromTotal
/// [`CostNumber::Compound`]: rustledger_core::CostNumber::Compound
fn cost_contribution(
    quantum: Decimal,
    multiplier: Decimal,
    number: Option<&rustledger_core::CostNumber>,
) -> ToleranceSum {
    use rustledger_core::CostNumber;
    let rates: smallvec::SmallVec<[Rate; 2]> = match number {
        None => smallvec::SmallVec::new(),
        Some(CostNumber::PerUnit { value }) => smallvec::smallvec![Rate::Number(*value)],
        Some(CostNumber::PerUnitFromTotal(booked)) => {
            smallvec::smallvec![Rate::Number(booked.per_unit)]
        }
        Some(CostNumber::Total { value }) => {
            smallvec::smallvec![Rate::Number(Decimal::ZERO), Rate::Number(*value)]
        }
        Some(CostNumber::Compound { per_unit, total }) => [*per_unit, *total]
            .into_iter()
            .filter(|n| !n.is_zero())
            .map(Rate::Number)
            .collect(),
    };
    ToleranceSum::capped(quantum, multiplier, &rates)
}

/// A posting's capped price contribution, `min(tolerance x price, 0.5)`.
///
/// Beancount's parser turns `@@ T` into the per-unit price `T / |units|`
/// (zero for zero units), so that is the number a total price contributes
/// with; it used to contribute the whole total (#2717).
fn price_contribution(
    quantum: Decimal,
    multiplier: Decimal,
    kind: rustledger_core::PriceKind,
    number: Decimal,
    units: Decimal,
) -> ToleranceSum {
    let rate = match kind {
        rustledger_core::PriceKind::Unit => Rate::Number(number),
        rustledger_core::PriceKind::Total if units.is_zero() => Rate::Number(Decimal::ZERO),
        rustledger_core::PriceKind::Total => rustledger_core::per_unit_price(number, units).map_or(
            Rate::Quotient {
                total: number,
                units,
            },
            Rate::Number,
        ),
    };
    ToleranceSum::capped(quantum, multiplier, &[rate])
}

/// One currency's accumulated cost/price tolerance: a sum of
/// `min(units quantum x multiplier x cost or price, 0.5)` contributions
/// (also the type of one contribution, see `ToleranceSum::capped`).
///
/// Since the cap (#2717) a positive contribution is at most 0.5, so only
/// negative costs or prices (errors in their own right, E4005) still drive a
/// sum far out of range; the escalation below stays for them, and for
/// products that need more digits than a `Decimal` holds.
///
/// The bare `*` and `+=` it replaces PANICKED: a price near `Decimal::MAX`
/// times a tolerance of `0.05`, accumulated over twenty-odd postings, leaves
/// the range, and so does one product under a large `tolerance_multiplier`
/// (#2554). An ordinary transaction stays on the `Decimal` sum; the first
/// product or sum that would overflow, OR ROUND, moves this currency to
/// `BigDecimal`, where nothing does. Rounding counts because `checked_mul`
/// and `checked_add` round to nearest past 28 digits and still answer:
/// `0.005 x 1.23456789012345678901234567` came back `...7284` against an
/// exact `...72835`, a tolerance wider than the true one (#2582).
#[derive(Debug)]
enum ToleranceSum {
    Fast(Decimal),
    Exact(BigDecimal),
}

impl Default for ToleranceSum {
    fn default() -> Self {
        Self::Fast(Decimal::ZERO)
    }
}

impl ToleranceSum {
    /// Add `quantum x multiplier x rate` uncapped, for the tests of the sum
    /// itself: a capped contribution never exceeds 0.5, so only this reaches
    /// the range's top from a handful of terms.
    #[cfg(test)]
    fn add_product(&mut self, quantum: Decimal, multiplier: Decimal, rate: Decimal) {
        use rustledger_core::checked_mul_exact;
        let product = checked_mul_exact(quantum, multiplier)
            .and_then(|tolerance| checked_mul_exact(tolerance, rate))
            .map_or_else(
                || Self::Exact(to_big(quantum) * to_big(multiplier) * to_big(rate)),
                Self::Fast,
            );
        self.add(product);
    }

    /// Add one contribution, exactly.
    fn add(&mut self, contribution: Self) {
        use rustledger_core::checked_add_exact;
        if let (Self::Fast(sum), Self::Fast(term)) = (&mut *self, &contribution)
            && let Some(next) = checked_add_exact(*sum, *term)
        {
            *sum = next;
            return;
        }
        let term = match contribution {
            Self::Fast(term) => to_big(term),
            Self::Exact(term) => term,
        };
        *self = Self::Exact(match std::mem::take(self) {
            Self::Fast(sum) => to_big(sum) + term,
            Self::Exact(sum) => sum + term,
        });
    }

    /// `min(MAXIMUM_TOLERANCE, quantum x multiplier x rate, ...)` over
    /// `rates`, exactly: beancount's capped contribution (#2717).
    ///
    /// The units tolerance `quantum x multiplier` is a factor here, not a
    /// precomputed `Decimal`: rounding it first would carry its error into the
    /// product, and in either direction, since a rate can be negative.
    fn capped(quantum: Decimal, multiplier: Decimal, rates: &[Rate]) -> Self {
        use rustledger_core::checked_mul_exact;
        let fast = rates.iter().try_fold(MAXIMUM_TOLERANCE, |min, rate| {
            let Rate::Number(rate) = rate else {
                return None;
            };
            let product = checked_mul_exact(quantum, multiplier)
                .and_then(|tolerance| checked_mul_exact(tolerance, *rate))?;
            Some(min.min(product))
        });
        if let Some(min) = fast {
            return Self::Fast(min);
        }
        let tolerance = to_big(quantum) * to_big(multiplier);
        let min = rates
            .iter()
            .map(|rate| match rate {
                Rate::Number(rate) => &tolerance * to_big(*rate),
                Rate::Quotient { total, units } => {
                    &tolerance * to_big(*total) / to_big(units.abs())
                }
            })
            .fold(to_big(MAXIMUM_TOLERANCE), std::cmp::min);
        // Back on the fast path when the minimum is a `Decimal` exactly: a
        // product that overflowed and lost to the cap leaves nothing rounded.
        rustledger_core::decimal_from_big_exact(&min).map_or(Self::Exact(min), Self::Fast)
    }

    /// The tolerance, CLAMPED to `±Decimal::MAX` when the exact sum is past it.
    ///
    /// The one place this crate clamps, and why it is not the saturation #1863
    /// rejected: that fabricated an AMOUNT, which flows into balances. A
    /// tolerance is only ever the right-hand side of `|residual| <= tolerance`.
    /// A booked residual is a `Decimal`, at most `MAX`, so every one of them is
    /// inside both the true tolerance and the clamped one -- the comparison
    /// gives the same answer. Only the validator's exact residual
    /// (`calculate_residual_precise`, a `BigDecimal`) can exceed `MAX`, and
    /// against it the clamp is the STRICTER bound: it can report an imbalance
    /// the true tolerance would have allowed, never hide one. A negative sum
    /// (negative prices, E4005) past `-MAX` loses to the base tolerance in the
    /// `max` that follows, exactly as the true value would.
    ///
    /// An exact sum back inside the range is rounded DOWN, never to nearest,
    /// for the same reason: rounding `MAX - 0.4` to nearest gave `MAX`, a
    /// tolerance wider than the true one, which could pass a residual the
    /// true tolerance fails. Rounded down it can only be stricter
    /// (`a_tolerance_is_never_looser_than_its_exact_sum`).
    ///
    /// [`ToleranceRounding::Nearest`] rounds an in-range sum to nearest
    /// instead, for interpolation's grid only (see
    /// [`interpolation_tolerances`]); the cap is the same.
    fn value(self, rounding: ToleranceRounding) -> Decimal {
        match self {
            Self::Fast(sum) => sum,
            Self::Exact(sum) if rounding == ToleranceRounding::Nearest => {
                use std::str::FromStr;
                let cap = if sum.sign() == bigdecimal::num_bigint::Sign::Minus {
                    -Decimal::MAX
                } else {
                    Decimal::MAX
                };
                // The parser rounds excess digits to nearest itself; 28
                // places first so it is never handed more than that scale.
                let rounded = sum.with_scale_round(28, bigdecimal::RoundingMode::HalfEven);
                Decimal::from_str(&rounded.to_plain_string()).unwrap_or(cap)
            }
            Self::Exact(sum) => {
                use std::str::FromStr;
                let cap = if sum.sign() == bigdecimal::num_bigint::Sign::Minus {
                    -Decimal::MAX
                } else {
                    Decimal::MAX
                };
                // At most 28 fractional digits, floored, so the parser is
                // never handed more than a `Decimal`'s scale; `to_plain_string`,
                // not `Display` (exponent form). The parser still rounds the
                // digits to NEAREST and fails only on magnitude.
                let floored = sum.with_scale_round(28, bigdecimal::RoundingMode::Floor);
                let Ok(nearest) = Decimal::from_str(&floored.to_plain_string()) else {
                    return cap;
                };
                if to_big(nearest) <= sum {
                    return nearest;
                }
                // Rounded up: step one unit in its last place down. Nearest
                // rounding is off by at most half that unit, so the step lands
                // below `sum`. The only step that leaves the mantissa's range
                // is below `-MAX`, where any negative tolerance answers alike.
                Decimal::try_from_i128_with_scale(nearest.mantissa() - 1, nearest.scale())
                    .unwrap_or(-Decimal::MAX)
            }
        }
    }
}

/// Calculate the tolerance for a bare set of amounts (low-level primitive).
///
/// Tolerance is the maximum of all individual amount tolerances, using each
/// amount's fixed [`Amount::inferred_tolerance`]. This is **not** the
/// pipeline's transaction-balancing tolerance: it ignores the ledger options
/// (`tolerance_multiplier`, `infer_tolerance_from_cost`,
/// `inferred_tolerance_default`). For the semantics that decide whether a
/// transaction balances, use [`transaction_tolerances`].
#[must_use]
pub fn calculate_tolerance(amounts: &[&Amount]) -> FxHashMap<Currency, Decimal> {
    // Pre-allocate for typical case (1-3 currencies per transaction)
    let mut tolerances: FxHashMap<Currency, Decimal> =
        FxHashMap::with_capacity_and_hasher(amounts.len().min(4), Default::default());

    for amount in amounts {
        let tol = amount.inferred_tolerance();
        tolerances
            .entry(amount.currency.clone())
            .and_modify(|t| *t = (*t).max(tol))
            .or_insert(tol);
    }

    tolerances
}

/// Extract the currency named in a posting's price annotation, if any.
///
/// Returns the currency on `IncompleteAmount::Complete`. `CurrencyOnly`,
/// `NumberOnly`, and the bare-sigil form (`amount: None`) all return
/// `None` — they're shapes where the currency is either missing or
/// supplied later by interpolation. `kind` (Unit vs Total) is irrelevant
/// at this layer.
#[must_use]
pub(crate) fn price_currency_of(posting: &rustledger_core::Posting) -> Option<Currency> {
    posting
        .price
        .as_ref()
        .and_then(|p| p.amount.as_ref())
        .and_then(IncompleteAmount::as_amount)
        .map(|a| a.currency.clone())
}

/// Infer the cost currency from other postings in the transaction.
///
/// Python beancount infers cost currency from simple postings (those without
/// cost specs) when a cost is specified without a currency like `{100}`.
///
/// Currency inference follows this priority:
/// 1. An explicit currency in the cost specification itself (handled by the caller).
/// 2. A price annotation on a simple posting (the price currency takes precedence).
/// 3. The currency of other simple postings (units or currency-only amounts).
/// 4. The currency from a cost spec (e.g., `{0 USD}` for zero-cost items).
#[must_use]
pub(crate) fn infer_cost_currency_from_postings(transaction: &Transaction) -> Option<Currency> {
    // First pass: look for simple postings (no cost spec) - these take priority
    for posting in &transaction.postings {
        // Skip postings with cost specs in first pass
        if posting.cost.is_some() {
            continue;
        }

        // Get the currency from this posting's units
        if let Some(units) = &posting.units {
            match units {
                IncompleteAmount::Complete(amount) => {
                    // If this posting has a price annotation, the "real" currency
                    // is the price currency, not the units currency
                    if let Some(c) = price_currency_of(posting) {
                        return Some(c);
                    }
                    // Simple posting - use its currency
                    return Some(amount.currency.clone());
                }
                IncompleteAmount::CurrencyOnly(currency) => {
                    return Some(currency.clone());
                }
                IncompleteAmount::NumberOnly(_) => {}
            }
        }
    }

    // Second pass: look for cost spec currencies (e.g., `{0 USD}`)
    // This handles zero-cost postings where the cost currency should be used
    for posting in &transaction.postings {
        if let Some(cost) = &posting.cost
            && let Some(currency) = &cost.currency
        {
            return Some(currency.clone());
        }
    }

    None
}

/// Numeric backend for the posting-weight engine. `Decimal` is the fast path;
/// `BigDecimal` the arbitrary-precision path used near the `rust_decimal`
/// 28-digit ceiling. Both implement this trait so the balance-weight ladder
/// (cost-spec resolution + price formula) lives in exactly ONE place
/// ([`residual_weight`]): a new `CostNumber` variant or a sign fix then forces a
/// compile error / change at a single site instead of silently drifting between
/// the fast and precise residual functions.
///
/// `abs`/`signum` are taken on the source `Decimal` (exact — they add no
/// digits); only the *multiplications* run in `D`, so `D = BigDecimal`
/// reproduces the precise path's arithmetic byte-for-byte.
/// Arithmetic is CHECKED, not saturating. `rust_decimal` has a hard 96-bit
/// magnitude ceiling (~7.9e28) whose `+`/`*` panic on overflow, and clamping
/// instead is not an option here: `Decimal::MIN == -Decimal::MAX` exactly, so a
/// clamped debit and a clamped credit cancel to a residual of *precisely zero*
/// and the transaction certifies as balanced (PR #1890 shipped that and was
/// closed — a ledger off by 1e40 passed `rledger check`). So `D = Decimal`
/// reports "cannot represent" and the caller escalates to `D = BigDecimal`,
/// which has no ceiling and gives Python beancount's answer exactly.
trait WeightNum: Clone + Default {
    fn from_decimal(d: Decimal) -> Self;
    /// `None` when the product is outside this backend's range.
    fn checked_mul(self, rhs: Self) -> Option<Self>;
    /// `None` when the sum is outside this backend's range.
    fn checked_add(self, rhs: Self) -> Option<Self>;
}

impl WeightNum for Decimal {
    fn from_decimal(d: Decimal) -> Self {
        d
    }
    fn checked_mul(self, rhs: Self) -> Option<Self> {
        Self::checked_mul(self, rhs)
    }
    fn checked_add(self, rhs: Self) -> Option<Self> {
        Self::checked_add(self, rhs)
    }
}

/// The balance check's fast tier (#3460): `Decimal`, except that a product
/// `rust_decimal` would have to ROUND is "cannot represent", as an overflow
/// is, so the caller escalates to `BigDecimal`.
///
/// `Decimal`'s `checked_mul` does not fail when the product needs more than
/// 28 decimal places: it rounds, and at the bottom of the range it rounds to
/// zero (`1e-18 × 1e-11` is `0`, where beancount, whose context counts
/// significant digits, keeps `1E-29`). A residual summed from such a product
/// can come out exactly zero and pass an unbalanced transaction. The
/// residual's own SUMS still round, as beancount's 28-digit context rounds
/// them: `1e28 + 0.01 - 1e28` passes bean-check 3.2.3 too.
///
/// Costs nothing measurable: an exact product keeps the sum of its factors'
/// scales, so [`rustledger_core::checked_mul_exact`] compares two scales and
/// reaches `BigDecimal` only for a product whose scale dropped.
#[derive(Clone, Copy, Default)]
pub(crate) struct ExactProductDecimal(pub(crate) Decimal);

impl WeightNum for ExactProductDecimal {
    fn from_decimal(d: Decimal) -> Self {
        Self(d)
    }
    fn checked_mul(self, rhs: Self) -> Option<Self> {
        rustledger_core::checked_mul_exact(self.0, rhs.0).map(Self)
    }
    fn checked_add(self, rhs: Self) -> Option<Self> {
        self.0.checked_add(rhs.0).map(Self)
    }
}

/// beancount's own arithmetic (#3623): every product and sum rounded to 28
/// significant digits, with no exponent floor. Never out of range.
///
/// A sum onto zero is the other operand as it is, unrounded: beancount sums
/// a residual into an `Inventory`, which drops a position that reaches zero
/// and starts the next one from the weight itself (`Position(units)`), so
/// only an addition onto a non-zero running total is rounded.
///
/// Every `Decimal` a weight is computed from is a number of the ledger (or
/// `-1`, `0`, `1`, a units' sign), so it is read as beancount's parser reads
/// it ([`rustledger_core::PyDecimal::from_ledger_number`]): a negative one
/// of 29 significant digits keeps 28.
impl WeightNum for rustledger_core::PyDecimal {
    fn from_decimal(d: Decimal) -> Self {
        Self::from_ledger_number(d)
    }
    fn checked_mul(self, rhs: Self) -> Option<Self> {
        Some(self.mul(&rhs))
    }
    fn checked_add(self, rhs: Self) -> Option<Self> {
        Some(if self.is_zero() { rhs } else { self.add(&rhs) })
    }
}

impl WeightNum for BigDecimal {
    fn from_decimal(d: Decimal) -> Self {
        to_big(d)
    }
    // Arbitrary precision and unbounded magnitude: these never fail, which is
    // what makes BigDecimal a sound escalation target for the Decimal tier.
    fn checked_mul(self, rhs: Self) -> Option<Self> {
        Some(self * rhs)
    }
    fn checked_add(self, rhs: Self) -> Option<Self> {
        Some(self + rhs)
    }
}

/// Resolve the currency a posting's cost weight is denominated in: the explicit
/// cost currency, else the price currency, else `infer_currency()` (called
/// lazily — only when the first two are absent). Returns `None` if the posting
/// has no cost spec or no currency can be determined.
#[must_use]
pub(crate) fn cost_currency_of(
    posting: &rustledger_core::Posting,
    infer_currency: impl FnOnce() -> Option<Currency>,
) -> Option<Currency> {
    let cost_spec = posting.cost.as_deref()?;
    cost_spec
        .currency
        .clone()
        .or_else(|| price_currency_of(posting))
        .or_else(infer_currency)
}

/// The canonical per-posting **cost** weight contribution — the single
/// `CostNumber` ladder shared by [`residual_weight`] and `interpolate` (so the
/// "cost beats price" weight rule and a future `CostNumber` variant live in one
/// place rather than drifting between balance-checking and interpolation).
///
/// Returns `None` for a posting with no cost spec, an empty `{}` spec (no
/// determinable number), or when no cost currency resolves. `interpolate`
/// instantiates this at `Decimal`.
/// The weight arithmetic left this backend's range. Distinct from `Ok(None)`,
/// which means the posting legitimately contributes no cost weight.
struct Overflow;

fn cost_weight<D: WeightNum>(
    posting: &rustledger_core::Posting,
    units: &Amount,
    infer_currency: impl FnOnce() -> Option<Currency>,
) -> Result<Option<(Currency, D)>, Overflow> {
    let Some(cost_spec) = posting.cost.as_deref() else {
        return Ok(None);
    };
    // Match the number FIRST so an empty `{}` spec short-circuits without
    // resolving (and possibly inferring) the cost currency.
    let Some(number) = cost_spec.number.as_ref() else {
        return Ok(None);
    };
    let weight = cost_number_weight_generic::<D>(units.number, number).ok_or(Overflow)?;
    let Some(cost_curr) = cost_currency_of(posting, infer_currency) else {
        return Ok(None);
    };
    Ok(Some((cost_curr, weight)))
}

/// [`cost_weight`] at `Decimal`, as interpolation sums it, and whether
/// `Decimal` had to round the product (#3460). The rounded weight is still
/// the one summed; the flag tells interpolation that a residual of exactly
/// zero may not be beancount's (see [`python_residual`]), and that the
/// balance check's fast tier ([`residual_is_zero`]) will not find it zero
/// either.
///
/// The exact attempt comes first, so an ordinary posting computes its weight
/// once; only a rounded product computes it twice.
fn cost_weight_noting_rounding(
    posting: &rustledger_core::Posting,
    units: &Amount,
    infer_currency: impl Fn() -> Option<Currency>,
) -> Result<(Option<(Currency, Decimal)>, bool), Overflow> {
    if let Ok(exact) = cost_weight::<ExactProductDecimal>(posting, units, &infer_currency) {
        return Ok((exact.map(|(currency, weight)| (currency, weight.0)), false));
    }
    let rounded = cost_weight::<Decimal>(posting, units, &infer_currency)?;
    let was_rounded = rounded.is_some();
    Ok((rounded, was_rounded))
}

/// The residual beancount computes in `currency` from the complete postings
/// of `transaction` while interpolation is still solving it (#3623): the
/// residual of [`calculate_residual_beancount_with_allowance`], by the same
/// weight rule and arithmetic, except that a price with no number yet (a
/// sigil being solved) weighs nothing rather than its units, as beancount
/// leaves the posting being solved out of the sum.
///
/// Interpolation reads this only when its own `Decimal` residual is exactly
/// zero and a product in `currency` was rounded, to tell a zero beancount
/// also computes from one it does not:
///
/// * `1.000000000000000000000000001 X @ 1.000000000000000000000000001 USD`
///   against `-1.000000000000000000000000002 USD`: Python rounds the product
///   to 28 significant digits too, and the residual is 0 there as well.
/// * `0.000000000000000001 BTC @ 0.00000000001 USD`: `1E-29` in Python, `0`
///   in a `Decimal` (compatibility.md B-21).
///
/// `inferred_cost_currency` is the cost currency interpolation inferred from
/// the transaction as it was handed in.
pub(crate) fn python_residual(
    transaction: &Transaction,
    currency: &Currency,
    inferred_cost_currency: &Option<Currency>,
) -> BigDecimal {
    let mut residuals = InlineResiduals::<rustledger_core::PyDecimal>(smallvec::SmallVec::new());
    weigh_postings(
        transaction,
        &mut residuals,
        || inferred_cost_currency.clone(),
        UnpricedWeight::Nothing,
        |_, _, _, _| {},
    )
    .expect("PyDecimal arithmetic is unbounded and cannot overflow");
    residuals
        .0
        .iter()
        .find(|(c, _)| c == currency)
        .map_or_else(BigDecimal::default, |(_, residual)| {
            residual.to_bigdecimal()
        })
}

/// The `CostNumber`-variant weight arithmetic, generic over the numeric
/// backend — the single implementation behind [`cost_number_weight`] and
/// [`cost_weight`]. A new `CostNumber` variant forces a change HERE and
/// nowhere else.
fn cost_number_weight_generic<D: WeightNum>(
    units_number: Decimal,
    number: &rustledger_core::CostNumber,
) -> Option<D> {
    let signum = units_number.signum();
    // `PerUnitFromTotal` and `Total` both carry a preserved total — using it
    // avoids the division-then-multiplication precision loss of recomputing from
    // `per_unit`. `PerUnit` goes through multiplication.
    match *number {
        rustledger_core::CostNumber::Total { value: total } => {
            D::from_decimal(total).checked_mul(D::from_decimal(signum))
        }
        rustledger_core::CostNumber::PerUnitFromTotal(b) => {
            D::from_decimal(b.total).checked_mul(D::from_decimal(signum))
        }
        rustledger_core::CostNumber::PerUnit { value: per_unit } => {
            D::from_decimal(units_number).checked_mul(D::from_decimal(per_unit))
        }
        // Compound `{a # b}` (beancount compound_amount): the cost totals
        // `N*a + b`, so the weight is the per-unit product (sign embedded
        // in `units`) plus the signed lump total (#1700).
        //
        // DELIBERATE DIVERGENCE FROM PYTHON — see #1943.
        //
        // We compute the weight from what the author WROTE. beancount instead
        // treats a `#` cost spec as incomplete and SOLVES it from the residual,
        // discarding the written number when the two disagree:
        //
        //   10 AAPL {# 9.95 USD} against -9.95 USD    both -> 0.995   (agree)
        //   10 AAPL {# 9.95 USD} against -19.90 USD   beancount -> 1.990
        //                                             ours      -> 0.995, E3001
        //   20 AAPL {45.23 # USD} against -45.23 USD  beancount -> 2.2615
        //                                             ours      -> 45.23,  E3001
        //
        // In the second row the user typed a total of 9.95 and beancount books
        // 19.90. Silently replacing a cost basis is the failure an accounting
        // tool should least want: it propagates into capital gains and every
        // cost-denominated report with nothing to indicate it. E3001 instead
        // says the file is inconsistent, which is true and actionable.
        //
        // The cost of the deviation: we reject three `parser-lima` fixtures
        // beancount accepts. No real-world file in the compat corpus hits it.
        // Registered in `KNOWN_POSTING_DIVERGENCES` (scripts/compat-values.py)
        // so the oracle does not re-report it, and pinned by
        // `compound_cost_uses_the_written_numbers` below.
        rustledger_core::CostNumber::Compound { per_unit, total } => {
            let w = D::from_decimal(units_number).checked_mul(D::from_decimal(per_unit))?;
            w.checked_add(D::from_decimal(total).checked_mul(D::from_decimal(signum))?)
        }
    }
}

/// The canonical weight of a cost number: what `units_number` of a posting
/// with this cost spec contributes to the transaction balance, in the cost
/// currency (Beancount's "weight" of a costed posting).
///
/// This is the exact arithmetic the balance validator's residual uses —
/// `Total`/`PerUnitFromTotal` take the preserved total (sign following
/// units), avoiding the division-then-multiplication precision loss of
/// recomputing from `per_unit` (#1106/#1113); `Compound {a # b}` totals
/// `N·a + b` (#1700). Consumers surfacing a per-posting weight (BQL `weight`
/// column, `currency_accounts` grouping) MUST use this rather than re-derive
/// the ladder, or they drift from `rledger check` on those shapes.
///
/// Returns `None` when the weight is outside `rust_decimal`'s ~7.9e28 range.
/// Callers that need an answer regardless must recompute in `BigDecimal` (as
/// the balance validator does); callers that merely display a weight should
/// omit it rather than substitute a clamped figure, which would be reported as
/// exact.
///
/// Deliberately checked rather than saturating: `Decimal::MIN` is exactly
/// `-Decimal::MAX`, so clamped opposite-sign weights cancel to a residual of
/// zero and an unbalanced transaction certifies as balanced (#1863).
#[must_use]
pub fn cost_number_weight(
    units_number: Decimal,
    number: &rustledger_core::CostNumber,
) -> Option<Decimal> {
    cost_number_weight_generic::<Decimal>(units_number, number)
}

/// The canonical weight of a price annotation: what `units_number` of a
/// posting priced `@`/`@@` contributes to the transaction balance, in the
/// price currency.
///
/// `@` (per-unit): `|units| × price × sign(units)`. `@@` (total): the price
/// is a positive magnitude in the source, so the weight is
/// `price × sign(units)` — credit-side postings flip to `−price`
/// (issue #1052). Zero units weigh zero for both kinds. Same single-source
/// rule as [`cost_number_weight`], including its `None`-on-overflow contract.
///
/// Deliberately more exact than beancount: an `@@` total is weighed at the
/// total as written (#2031). Beancount divides it to a per-unit price at 28
/// significant digits and multiplies back, so `3 HOOL @@ 1000 USD` weighs
/// `999.9999999999999999999999999 USD` there and, with a zero tolerance, a
/// transaction balanced to the cent is refused (#2831). See
/// `docs/reference/compatibility.md`, "Total Prices That Do Not Divide
/// Evenly"; pinned by `crates/rustledger-loader/tests/total_price_face_value_test.rs`.
#[must_use]
pub fn price_weight(
    units_number: Decimal,
    price_number: Decimal,
    kind: rustledger_core::PriceKind,
) -> Option<Decimal> {
    price_weight_generic::<Decimal>(units_number, price_number, kind)
}

/// The canonical weight of a whole posting: the amount, **in the currency the
/// posting contributes to the transaction balance**, that this posting is worth.
///
/// This is the *ladder* that selects between the two weight arithmetics
/// ([`cost_number_weight`] and [`price_weight`]), matching Beancount — cost
/// beats price:
///
/// - a cost spec with both a number and an explicit currency → cost weight, in
///   the cost currency;
/// - else a complete price annotation → price weight, in the price currency;
/// - else the units themselves, in the units currency.
///
/// `None` for a posting whose units are unresolved (elided, pre-interpolation).
///
/// Consumers that surface a per-posting weight — the BQL `weight` column, the
/// budget report's actual-spend accrual — MUST call this rather than re-derive
/// the ladder, so they cannot drift from each other.
///
/// # This is NOT byte-for-byte the `rledger check` rule
///
/// [`calculate_residual`]'s `residual_weight` is the balance validator's rule
/// and differs in two places, both of which only matter for cost specs:
///
/// - a cost spec with a number but NO explicit currency: the residual infers
///   the cost currency from the transaction's other postings
///   (`infer_cost_currency_from_postings`); this function falls through to the
///   price branch instead;
/// - a bare `{}` with no determinable number: the residual contributes NOTHING
///   and deliberately refuses to fall through to a price annotation, because
///   the canonical weight of a cost-tracked posting is `units × cost`, not
///   `units × price` (issue #1026); this function does fall through.
///
/// Aligning the two would change BQL `weight` results, so it is deliberately
/// left alone here — but do not describe this as "the rule `check` uses".
///
/// Also `None` when the weight leaves `rust_decimal`'s range: BQL's `weight`
/// column and the budget report render this figure directly, and a clamped
/// number displayed as an exact total is worse than a blank cell.
#[must_use]
pub fn posting_weight(posting: &rustledger_core::Posting) -> Option<Amount> {
    let units = posting.amount()?;
    if let Some(cost_spec) = &posting.cost
        && let Some(number) = &cost_spec.number
        && let Some(currency) = cost_spec.currency.clone()
    {
        return Some(Amount::new(
            cost_number_weight(units.number, number)?,
            currency,
        ));
    }
    if let Some(price_ann) = &posting.price
        && let Some(price_amt) = price_ann.amount()
    {
        return Some(Amount::new(
            price_weight(units.number, price_amt.number, price_ann.kind)?,
            price_amt.currency.clone(),
        ));
    }
    Some(units.clone())
}

/// The price-annotation weight arithmetic, generic over the numeric backend —
/// the single implementation behind [`price_weight`] and [`residual_weight`].
///
/// The expanded `abs * price * signum` form (rather than `units * price`) is
/// kept so `D = Decimal` and `D = BigDecimal` reproduce the pre-refactor
/// residual arithmetic exactly.
fn price_weight_generic<D: WeightNum>(
    units_number: Decimal,
    price_number: Decimal,
    kind: rustledger_core::PriceKind,
) -> Option<D> {
    let signum = units_number.signum();
    match kind {
        rustledger_core::PriceKind::Unit => D::from_decimal(units_number.abs())
            .checked_mul(D::from_decimal(price_number))?
            .checked_mul(D::from_decimal(signum)),
        rustledger_core::PriceKind::Total => {
            D::from_decimal(price_number).checked_mul(D::from_decimal(signum))
        }
    }
}

/// The canonical per-posting balance weight, summed per currency, generic over
/// the numeric backend. Single source of truth for [`calculate_residual`] and
/// [`calculate_residual_precise`].
///
/// DELIBERATELY not the same rule as [`posting_weight`], which serves BQL's
/// `weight` column and the budget report. That one infers a cost number with no
/// currency and refuses to let a bare `{}` fall through to a price; this one
/// does neither, because #1026 turns on it — aligning the two flips E3001
/// pass/fail for every ledger containing a bare-cost-plus-price posting. See
/// `posting_weight`'s docs for the other half of this pair. Revisit only if
/// #1026 is settled such that one rule can serve both.
///
/// Weight rule (Beancount): a cost spec puts the weight in the cost currency
/// (`cost` beats `price`); else a price annotation puts it in the price
/// currency; else the weight is the units themselves.
fn residual_weight<D: WeightNum>(transaction: &Transaction) -> Option<FxHashMap<Currency, D>> {
    // Pre-allocate for typical case (1-2 currencies per transaction)
    let mut residuals: FxHashMap<Currency, D> =
        FxHashMap::with_capacity_and_hasher(transaction.postings.len().min(4), Default::default());
    residual_weight_into(transaction, &mut residuals)?;
    Some(residuals)
}

/// Where [`residual_weight_into`] sums each currency's weights. Whatever the
/// container, a currency's first weight is added to `D::default()` and each
/// later one to the running sum, by the one `accumulate!` in
/// `residual_weight_into`.
trait ResidualSink<D> {
    /// The running sum of `currency`, created at `D::default()`.
    fn slot(&mut self, currency: &Currency) -> &mut D;
}

impl<D: Default> ResidualSink<D> for FxHashMap<Currency, D> {
    fn slot(&mut self, currency: &Currency) -> &mut D {
        // `entry` takes the key owned: a clone of an interned name is a
        // reference-count bump.
        self.entry(currency.clone()).or_default()
    }
}

/// A sink for the one or two currencies a transaction's weights land in, on
/// the stack. [`residual_is_zero`] reads only whether every sum is zero, so it
/// needs no map, and the allocation the map makes per transaction was the
/// larger part of the check. Currencies are told apart by `==`, the equality
/// the map's keys use.
struct InlineResiduals<D>(smallvec::SmallVec<[(Currency, D); 2]>);

impl<D: Default> ResidualSink<D> for InlineResiduals<D> {
    fn slot(&mut self, currency: &Currency) -> &mut D {
        let at = if let Some(at) = self.0.iter().position(|(c, _)| c == currency) {
            at
        } else {
            self.0.push((currency.clone(), D::default()));
            self.0.len() - 1
        };
        &mut self.0[at].1
    }
}

/// [`residual_weight`], summing into `residuals`: the one implementation of
/// the weight rule, whichever container the caller sums into. `None` when the
/// arithmetic leaves `D`'s range.
fn residual_weight_into<D: WeightNum>(
    transaction: &Transaction,
    residuals: &mut impl ResidualSink<D>,
) -> Option<()> {
    residual_weight_observed(transaction, residuals, |_, _, _, _| {})
}

/// Which of a posting's numbers its balance weight is computed from, as the
/// weight rule of [`residual_weight_observed`] chose it.
#[derive(Debug, Clone, Copy)]
enum WeightBasis<'a> {
    /// The units themselves.
    Units,
    /// The cost spec's number, in the cost currency.
    Cost(&'a rustledger_core::CostNumber),
    /// The price annotation's number, in the price currency.
    Price(Decimal, rustledger_core::PriceKind),
}

/// [`residual_weight_into`], telling `observe` each posting it weighs: the
/// posting, its units, the currency its weight lands in, and which of its
/// numbers the weight comes from. The exact tier's rounding allowance
/// ([`calculate_residual_precise_with_allowance`]) reads the weight rule
/// through this, so it cannot pick a different currency or number than the
/// residual does. The no-op observer of the fast tier compiles away.
fn residual_weight_observed<'t, D: WeightNum>(
    transaction: &'t Transaction,
    residuals: &mut impl ResidualSink<D>,
    observe: impl FnMut(&'t rustledger_core::Posting, &'t Amount, &Currency, WeightBasis<'t>),
) -> Option<()> {
    // Lazily compute inferred currency only when needed (most transactions don't need it)
    let mut inferred_cost_currency: Option<Option<Currency>> = None;
    weigh_postings(
        transaction,
        residuals,
        || {
            inferred_cost_currency
                .get_or_insert_with(|| infer_cost_currency_from_postings(transaction))
                .clone()
        },
        UnpricedWeight::Units,
        observe,
    )
}

/// What a posting with units and a price annotation with no number (`@`,
/// `@ USD`) weighs in [`weigh_postings`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum UnpricedWeight {
    /// Its units, in the units currency: the balance check's rule, for a
    /// transaction booking has finished.
    Units,
    /// Nothing: interpolation's, whose sigil is an unknown still to be
    /// solved ([`python_residual`]).
    Nothing,
}

/// The weight rule of [`residual_weight_observed`], with the cost currency to
/// infer for a cost spec that names none taken from `infer_cost_currency`,
/// and `unpriced` choosing what a price with no number weighs. The one
/// implementation of the rule: the balance check's tiers and interpolation's
/// [`python_residual`] differ only in those two inputs.
fn weigh_postings<'t, D: WeightNum>(
    transaction: &'t Transaction,
    residuals: &mut impl ResidualSink<D>,
    mut infer_cost_currency: impl FnMut() -> Option<Currency>,
    unpriced: UnpricedWeight,
    mut observe: impl FnMut(&'t rustledger_core::Posting, &'t Amount, &Currency, WeightBasis<'t>),
) -> Option<()> {
    for posting in &transaction.postings {
        // Only process complete amounts
        let Some(IncompleteAmount::Complete(units)) = &posting.units else {
            continue;
        };

        // Accumulate `amount` into `currency`'s running residual, or bail out
        // of the whole computation if the sum leaves `D`'s range.
        macro_rules! accumulate {
            ($currency:expr, $amount:expr) => {{
                let slot = residuals.slot(&$currency);
                *slot = std::mem::take(slot).checked_add($amount)?;
            }};
        }

        // Determine the "weight" of this posting for balance purposes.
        let cost_contribution = cost_weight::<D>(posting, units, &mut infer_cost_currency).ok()?;

        if let Some((currency, amount)) = cost_contribution {
            // Cost-based posting: weight is in the cost currency
            if let Some(number) = posting.cost.as_deref().and_then(|c| c.number.as_ref()) {
                observe(posting, units, &currency, WeightBasis::Cost(number));
            }
            accumulate!(currency, amount);
        } else if posting.cost.is_some() {
            // Cost spec exists but has no determinable cost number
            // (e.g., empty `{}`). The CANONICAL weight of a cost-tracked
            // posting is `units × cost`, NOT `units × price` — even if a
            // price annotation is present. Falling through to the price
            // branch would silently produce a balanced residual using
            // the wrong weight (issue #1026). Skip contribution; the
            // booking pass will resolve via lot matching, and the
            // interpolation rule (in `interpolate.rs`) accounts for
            // this posting as one cost-unknown for its currency group.
        } else if let Some(price) = &posting.price {
            // Price annotation: converts units to the price currency.
            if let Some(amt) = price.amount.as_ref().and_then(IncompleteAmount::as_amount) {
                let signed = price_weight_generic::<D>(units.number, amt.number, price.kind)?;
                observe(
                    posting,
                    units,
                    &amt.currency,
                    WeightBasis::Price(amt.number, price.kind),
                );
                accumulate!(amt.currency, signed);
            } else if unpriced == UnpricedWeight::Units {
                // Incomplete or bare-sigil price annotation — can't
                // calculate a price-currency conversion, fall back to units.
                observe(posting, units, &units.currency, WeightBasis::Units);
                accumulate!(units.currency, D::from_decimal(units.number));
            }
        } else {
            // Simple posting: weight is just the units
            observe(posting, units, &units.currency, WeightBasis::Units);
            accumulate!(units.currency, D::from_decimal(units.number));
        }
    }

    Some(())
}

/// Calculate the residual (imbalance) of a transaction.
///
/// Returns a map of currency -> residual amount.
/// A balanced transaction has all residuals within tolerance.
///
/// # TLA+ Specification
///
/// Implements balance checking from `DoubleEntry.tla`:
/// - Invariant: `TransactionsBalance` - For every transaction, `sum(postings) = 0`
/// - Each currency is checked independently
/// - A non-zero residual indicates a violation of double-entry bookkeeping
///
/// See: `spec/tla/DoubleEntry.tla`
#[must_use]
// clippy::implicit_hasher still fires for a concrete `FxBuildHasher` (it wants
// the fn generic over `S: BuildHasher`); the explicit fast hasher is the point.
#[allow(clippy::implicit_hasher)]
/// Returns `None` when the residual arithmetic leaves `rust_decimal`'s ~7.9e28
/// range. `None` means "unknown", NOT "balanced" — a caller must escalate to
/// [`calculate_residual_precise`], which cannot fail. Treating `None` as an
/// empty map would certify an arbitrarily unbalanced transaction as clean.
///
/// A product that needs more than 28 decimal places is ROUNDED here, to zero
/// at the bottom of the range, so an all-zero map is not proof of balance
/// either (#3460). The balance check's fast tier is [`residual_is_zero`],
/// which counts such a product as unknown.
pub fn calculate_residual(transaction: &Transaction) -> Option<FxHashMap<Currency, Decimal>> {
    residual_weight::<Decimal>(transaction)
}

/// Whether the residual is exactly zero in every currency, every product exact.
///
/// The balance check's fast tier, computed in `Decimal`: it reports nothing
/// for such a transaction, and a `true` here needs no
/// [`calculate_residual_precise`].
///
/// `false` means "unknown", never "unbalanced": the residual is not zero, or
/// its arithmetic left `Decimal`'s range, or a posting's weight is a product
/// `Decimal` could only round (#3460: `1e-18 BTC @ 1e-11 EUR` weighs `1E-29
/// EUR`, which `rust_decimal` rounds to zero, so [`calculate_residual`] finds
/// a transaction balanced that beancount reports). The caller escalates to
/// [`calculate_residual_precise`] on `false`.
///
/// The weights are [`calculate_residual`]'s, by the same weight rule, summed
/// on the stack rather than into a map, since only the verdict is read.
#[must_use]
pub fn residual_is_zero(transaction: &Transaction) -> bool {
    let mut residuals = InlineResiduals::<ExactProductDecimal>(smallvec::SmallVec::new());
    residual_weight_into(transaction, &mut residuals).is_some()
        && residuals.0.iter().all(|(_, residual)| residual.0.is_zero())
}

/// Convert a `rust_decimal::Decimal` to `BigDecimal` for arbitrary-precision arithmetic.
///
/// Individual `Decimal` values are representable exactly (≤28 significant digits).
/// The precision loss only occurs during arithmetic, so converting before operations
/// preserves full precision.
fn to_big(d: Decimal) -> BigDecimal {
    // The canonical conversion lives in core, shared with the weighted-average
    // escalation (#2353); this crate's precise residual (#1240) uses the same
    // one so the two cannot drift.
    rustledger_core::to_bigdecimal(d)
}

/// Split `value` in the ratio `num / den`, correctly rounded.
///
/// Multiply-before-divide is the fast path, and the reason it comes first:
/// `value * num / den` makes a set of shares covering the whole sum come back
/// to exactly `value`, where dividing first leaves a residue on each share.
/// Beancount splits this way and rledger matches it.
///
/// The catch is that the intermediate product can leave `Decimal` when the
/// answer does not — at either end. At the top, splitting `5e14` over `1e15`
/// of `1e15` gives an ordinary `5e14`, while `value * num` is `5e29`. At the
/// bottom, `1e-16 * 1e-13` needs 29 decimal places, `checked_mul` rounds it to
/// zero without failing, and the representable share `1e-19` would come back
/// `Some(0)`. Whenever the product is not exact, it is formed in `BigDecimal`
/// instead, divided there, and rounded ONCE into `Decimal`.
///
/// # Why not divide first, which is what the budget crate's copy did
///
/// Because every reordering underflows on some input, and an underflow does
/// not fail — it returns a number. `2 * MAX / MAX` is `2`; dividing first gives
/// `2 / MAX`, about `2.5e-29`, below `Decimal`'s `1e-28` floor, so it rounds to
/// zero and the share comes back `Some(0)`. Dividing the OTHER operand first
/// fails the same way on `MAX * 2 / MAX`. Choosing the larger numerator avoids
/// the outright zero (both quotients cannot underflow at once while the
/// product overflows) but still keeps as few as ~14 significant digits in the
/// worst case. Exact-then-round keeps all of them, and only runs when the fast
/// path's product was not exact.
///
/// This is the same underflow class as #2344, where a `checked_div` that
/// SUCCEEDED returned a zero that could not reproduce its total. Checked
/// arithmetic catches the top of the range; the bottom has to be designed
/// out.
///
/// # Callers
///
/// Two derived this independently before it was shared: the budget accrual
/// split (`rustledger-budget`) and the per-lot share of a `@@` total price in
/// this crate's gains (#2346). Both carried the divide-first fallback, so both
/// carried the underflow.
///
/// # Rounding and scale
///
/// The slow path rounds to nearest with ties away from zero, which is what
/// `Decimal::from_str` does; `rust_decimal` arithmetic on the fast path breaks
/// ties to even. They can only disagree on an exact tie at the 29th
/// significant digit, one unit in the last place. The one tie that is NOT
/// left to the fast path is the one whose even neighbor is zero, a share of
/// exactly half of `1e-28`: that would make a nonzero share zero, so it is
/// handed to the slow path, which gives `1e-28`.
///
/// For an EXACT quotient whose ideal scale is non-negative, both paths give
/// Python's ideal-exponent scale, `value.scale() + num.scale() - den.scale()`:
/// `900 * 1 / 1000` is `0.9`, not `rust_decimal`'s `0.90`, and
/// `100.00 * 1 / 1` keeps its `100.00`. The fast path gets there
/// through `checked_div_python_scale`; the exact path gets there through
/// `with_ideal_scale`, the same helper, because `BigDecimal` division does not
/// reliably do it on its own. The fast path's
/// scale was previously `rust_decimal`'s, which put invented trailing zeros
/// into anything that emits a `Decimal` verbatim — the capgains CSV and JSON
/// exports (#2349).
///
/// An INEXACT quotient is a deliberate deviation, not covered by the above.
/// Python rounds it to its 28-significant-digit context (`100 / 3` is
/// `33.33333333333333333333333333`); `rust_decimal` keeps as many digits as its
/// 96-bit mantissa holds, up to 29 (`33.333333333333333333333333333`). That is
/// more precision, not less, and it is untouched by the ideal-exponent step:
/// `rust_decimal` never emits a trailing zero on an inexact quotient — none in
/// 210,563 integer quotients and 103,207 with fractional operands measured —
/// so there is nothing for the normalization to strip.
///
/// A NEGATIVE ideal scale is the other deliberate deviation. It arises when the
/// divisor is finer than the dividend — a whole-number total split across
/// fractional lots — and Python then switches to exponent form: `900 * 1 / 1.5`
/// is `6.0E+2`. `rust_decimal` has no negative scale, so it writes `600`. Same
/// value; and `600` is what a CSV or JSON consumer expects anyway.
///
/// An ideal scale ABOVE 28 — 18-decimal lots sold by a posting written with
/// one place asks for `18 + 18 - 1 = 35` — is padded to at most
/// `Decimal::MAX_SCALE`, the most a `Decimal` can validly hold. Python's own
/// digit count there comes from its 28-digit context rounding the product
/// before dividing, so the number of trailing zeros can differ; the value
/// does not.
///
/// # Returns
///
/// `None` when `den` is zero, or when the correctly rounded result is outside
/// `Decimal`'s range. Nothing clamps or saturates: a fabricated share presented
/// as the user's own money is the failure this area exists to avoid.
#[must_use]
pub fn prorate(value: Decimal, num: Decimal, den: Decimal) -> Option<Decimal> {
    use std::str::FromStr;

    if den.is_zero() {
        return None;
    }
    // The fast path is taken only when the product is EXACT. `checked_mul`
    // does not fail when the product needs more than 28 decimal places or more
    // than 96 bits — it rounds and returns `Some` anyway, and at the bottom of
    // the range that rounding is to ZERO: `1e-16 * 1e-13` becomes `0`, and the
    // share `1e-19` comes back `Some(0)`. An exact product keeps the sum of its
    // factors' scales (`rust_decimal` does not normalize), so a smaller scale
    // is the tell. The check can reject an exact product whose trailing zeros
    // were dropped to fit; that only costs the exact path's time.
    //
    // `checked_div_python_scale`, not `checked_div`: `rust_decimal` keeps a
    // non-minimal scale for an exact quotient (`900 / 1000` is `0.90`), where
    // Python reduces to the ideal exponent (`0.9`). With the product exact, its
    // scale IS `value.scale() + num.scale()`, so an exact share lands on
    // Python's scale for the whole of `value * num / den` (#2349). An inexact
    // one keeps `rust_decimal`'s precision; see the doc above.
    //
    // A ZERO share of a nonzero product falls through too. `rust_decimal`'s
    // division breaks ties to even, so a quotient of exactly half the `1e-28`
    // floor rounds to zero: `1e-25 * 0.002 / 4` is `5e-29`, which this path
    // returned as `0`, a nonzero share flushed to nothing, the same class as
    // the underflow above. The exact path rounds that tie away from zero, to
    // `1e-28`. Every other zero quotient is below half the floor, and the
    // exact path rounds it to zero as well, so the fall-through costs time
    // only, and only for a zero share.
    if let Some(share) = value
        .checked_mul(num)
        .filter(|p| p.scale() == value.scale() + num.scale())
        .and_then(|p| {
            rustledger_core::checked_div_python_scale(p, den)
                .filter(|share| !share.is_zero() || p.is_zero())
        })
    {
        return Some(share);
    }
    // Reached when the product overflowed, was rounded to fit, or divided to
    // a zero it should not be. Either way
    // the exact product is formed here and divided, and the result is rounded
    // once. A share genuinely below `Decimal`'s `1e-28` floor rounds to the
    // nearest representable value (`6e-29` to `1e-28`, `1e-29` to `0`), which
    // is correct rounding rather than the silent flush the fast path did.
    let exact = to_big(value) * to_big(num) / to_big(den);
    // `to_plain_string`, not `Display`: `Display` switches to exponent form
    // (`5e+20`), which `Decimal::from_str` accepts today only by coincidence.
    // Parsing rounds to what `Decimal` can hold, and fails if the magnitude
    // cannot fit at all — which is exactly the `None` wanted.
    //
    let rounded = Decimal::from_str(&exact.to_plain_string()).ok()?;
    // `BigDecimal`'s division does NOT reliably land on Python's ideal
    // exponent. It does on small scales — `100.00` keeps its places, `900/1000`
    // is `0.9` — but `0.500000000000000000 * 1.000000000000000000 /
    // 2.000000000000000000`, an ordinary 18-decimal token split, comes out `0.25`
    // where Python gives `0.250000000000000000`. So an EXACT share gets the
    // ideal scale explicitly, through the same helper `checked_div_python_scale`
    // uses. An inexact one is left as parsed: normalizing it could strip a
    // trailing zero that is a significant rounded digit, which Python keeps.
    if to_big(rounded) == exact {
        let ideal_scale =
            i64::from(value.scale()) + i64::from(num.scale()) - i64::from(den.scale());
        return Some(rustledger_core::with_ideal_scale(rounded, ideal_scale));
    }
    Some(rounded)
}

/// Calculate the residual of a transaction using arbitrary-precision arithmetic.
///
/// This mirrors [`calculate_residual`] but uses `BigDecimal` to avoid precision loss
/// when amounts have near-28-digit precision. `rust_decimal` is limited to 28-29
/// significant digits; this function handles arbitrary precision correctly.
#[must_use]
#[allow(clippy::implicit_hasher)]
pub fn calculate_residual_precise(transaction: &Transaction) -> FxHashMap<Currency, BigDecimal> {
    // `BigDecimal`'s `WeightNum` ops are total, so `residual_weight` cannot
    // return `None` here. This is the property that makes the Decimal tier's
    // `None` recoverable rather than fatal.
    residual_weight::<BigDecimal>(transaction)
        .expect("BigDecimal arithmetic is unbounded and cannot overflow")
}

/// A transaction's exact residual, and per currency how much of it the
/// rounding of booking's solved numbers may account for (#3421).
///
/// See [`calculate_residual_precise_with_allowance`].
#[derive(Debug, Clone, Default)]
pub struct PreciseResidual {
    /// [`calculate_residual_precise`]: every currency's exact residual.
    pub residuals: FxHashMap<Currency, BigDecimal>,
    /// Per currency, the most the numbers booking solved can leave in that
    /// currency's residual by being rounded to a `Decimal`. A currency no
    /// solved number weighs in is absent (no allowance).
    pub allowances: FxHashMap<Currency, BigDecimal>,
}

/// [`calculate_residual_precise`], with the rounding allowance of every
/// number booking solved (#3421).
///
/// # The rule
///
/// A number booking solves by dividing (units through a price or a cost, a
/// per-unit price from the units) usually has no finite decimal expansion,
/// so no stored `Decimal` balances the transaction exactly: `EUR @ 17374
/// USD` against `-3552760 USD` books `204.4871647289052607344307586 EUR`,
/// whose weight misses by `8.36E-23 USD`. Beancount's 28-digit arithmetic
/// rounds that weight back to `3552760`; the exact residual (#1240) does
/// not, and a currency written only in whole numbers has no tolerance to
/// absorb it. So a solved number is judged by whether it is the correctly
/// rounded exact solution: such a number is within half a unit in its last
/// place of the exact one, and that error reaches the residual scaled by
/// the number's weight factor, what turns the number into the residual's
/// currency.
///
/// Each number booking solved ([`rustledger_core::Posting::solved`] records
/// which, #3423) adds `½ ulp(number) × |factor|` to the allowance of the
/// currency its posting's weight lands in, by the weight rule of the residual
/// itself:
///
/// | Weight | Solved number | Allowance |
/// |---|---|---|
/// | the units | units | `½ ulp(units)` |
/// | units `@` price | units | `½ ulp(units) × price` |
/// | units `@` price | the price | `½ ulp(price) × units` |
/// | units `@@` total | the total | `½ ulp(total)` |
/// | units `{c}` per-unit cost, or a reduction at its lot's `{c}` | units | `½ ulp(units) × c` |
/// | a reduction's share of its lot, booked as a total (an elided-units sale, #2657) | units | `½ ulp(units) × per-unit + ½ ulp(total)` (the share is rounded once more) |
/// | a cost solved from the residual (`{}`, `{USD}`), booked as a total | the cost | `½ ulp(total)` |
///
/// A number written beside the solved one gets nothing; units beside a
/// solved `@@` total, or under a total cost, do not reach the weight at all.
/// A price beside a cost is never solved (booking refuses the sigil), and
/// does not reach the weight; nor is a lot's cost, which a reduction takes.
///
/// A posting whose flag came back from the plugins' mark
/// ([`rustledger_core::AUTOMATIC_META`], or that carries the mark itself
/// while plugins run) is known to have a solved number but not which
/// ([`rustledger_core::SolvedNumbers::UNRECORDED`]). Where its weight is a
/// product of two numbers it gets the smaller of the two allowances, never
/// more than the true one (see `unrecorded_solved_number_allowance`).
///
/// The exact factor matters where the solved number is the coarser in
/// proportion to its size, which booking does produce: a per-unit price
/// solved against units of 15 or more digits (`9024964022381449 EUR @ USD`
/// against `-49 USD`) keeps only the places a `Decimal`'s 28-place scale
/// leaves it, 14 significant digits there, so its rounding moves the weight
/// by up to `½ × 1e-28 × 9.0e15 ≈ 4.5e-13`, where the other candidate,
/// `½ ulp(units) × price ≈ 2.7e-15`, is less than the `1.5e-14` it misses by
/// (bean-check accepts it). A number booking quantized to its
/// currency's grid is the other such case; booking kept it only because it
/// is within the tolerance (#2591). The ulp of a zero is `1e-28`, the finest
/// a `Decimal` has, so a zero widens nothing.
///
/// Numbers the user wrote get no allowance, so an over-precise imbalance
/// among written amounts (#1240) is reported as before, and the residual is
/// still recomputed in full, so a solved number booking stored wrongly (by
/// more than its own rounding) is still reported.
///
/// # Not covered
///
/// A solved number computed from a residual that was itself rounded (an
/// elided posting beside two or more written weights whose products need
/// more than 28 digits) can be off by more than its own half ulp; that
/// stays reported, as before.
#[must_use]
pub fn calculate_residual_precise_with_allowance(transaction: &Transaction) -> PreciseResidual {
    residual_with_allowance::<BigDecimal>(transaction, |exact| exact)
}

/// [`calculate_residual_precise_with_allowance`], with the residual summed as
/// beancount sums it: the balance check's exact tier.
///
/// beancount's `validation.check_balance` takes `interpolate.compute_residual`
/// of the transaction, which adds each posting's weight into an `Inventory`
/// in posting order in Python's default `decimal` context: every product and
/// every sum onto a non-zero total rounded half-even to 28 SIGNIFICANT
/// digits, with no exponent floor ([`rustledger_core::PyDecimal`]). So this
/// is neither the exact residual nor `rust_decimal`'s:
///
/// * a residual below `1e-28` is kept: `1e-18 BTC @ 1e-11 EUR` against `0
///   EUR` leaves `1E-29 EUR`, which `rust_decimal` rounds to zero (#3460);
/// * digits past the 28th of a product or a running sum are lost as Python
///   loses them: `1000 USD`, a `1E-29 USD` product, `-1000 USD` leaves 0,
///   because `1000 + 1E-29` is `1000.000000000000000000000000`, where the
///   exact residual is `1E-29` (bean-check 3.2.3 passes it); the same three
///   with the product last leave `1E-29`, which both report;
/// * an over-precise residual among normal-precision products that Python
///   computes stays reported (#1240: `beancount-lazy-plugins`'
///   `some_fund_output`).
///
/// The weight rule is rledger's, as everywhere (`residual_weight_observed`),
/// including its deliberate differences from beancount's (an `@@` or `{{}}`
/// total weighed as written, #2031). Booking's `python_residual` is this
/// residual on a transaction still being solved. The allowances are
/// [`calculate_residual_precise_with_allowance`]'s.
#[must_use]
pub fn calculate_residual_beancount_with_allowance(transaction: &Transaction) -> PreciseResidual {
    residual_with_allowance::<rustledger_core::PyDecimal>(transaction, |sum| sum.to_bigdecimal())
}

/// The residual in `D`'s arithmetic, each currency's turned into a
/// `BigDecimal` by `to_big`, with the allowances of the numbers booking
/// solved (see [`calculate_residual_precise_with_allowance`]).
fn residual_with_allowance<D: WeightNum>(
    transaction: &Transaction,
    to_big: impl Fn(D) -> BigDecimal,
) -> PreciseResidual {
    // Summed in the order the currencies are first seen, then moved into the
    // map in that order: the map the exact residual used to be summed into
    // directly was filled in that order, and the balance check reports the
    // currencies in the map's order, so it stays the same.
    let mut sums = InlineResiduals::<D>(smallvec::SmallVec::new());
    let mut allowances: FxHashMap<Currency, BigDecimal> = FxHashMap::default();
    residual_weight_observed(transaction, &mut sums, |posting, units, currency, basis| {
        if is_interpolated(posting) {
            let allowance = solved_number_allowance(posting, units.number, basis);
            if allowance.sign() == bigdecimal::num_bigint::Sign::Plus {
                *allowances.entry(currency.clone()).or_default() += allowance;
            }
        }
    })
    .expect("BigDecimal and PyDecimal arithmetic is unbounded and cannot overflow");
    let mut residuals: FxHashMap<Currency, BigDecimal> =
        FxHashMap::with_capacity_and_hasher(transaction.postings.len().min(4), Default::default());
    residuals.extend(
        sums.0
            .into_iter()
            .map(|(currency, sum)| (currency, to_big(sum))),
    );
    PreciseResidual {
        residuals,
        allowances,
    }
}

/// `½ ulp(number) × |factor|`, exactly: how far `number`, correctly rounded
/// to its own last place, can move a weight `factor` times it. The ulp of a
/// zero is `Decimal`'s finest, `1e-28`.
fn half_ulp_times(number: Decimal, factor: Decimal) -> BigDecimal {
    let scale = if number.is_zero() {
        Decimal::MAX_SCALE
    } else {
        number.scale()
    };
    // 5 × 10^-(scale + 1) = ½ × 10^-scale.
    BigDecimal::new(
        bigdecimal::num_bigint::BigInt::from(5),
        i64::from(scale) + 1,
    ) * to_big(factor.abs())
}

/// The rounding allowance of one solved posting whose weight comes from
/// `basis`: `½ ulp × |factor|` of each number booking solved there
/// ([`rustledger_core::Posting::solved`]), with the factor that number has
/// in the weight. See [`calculate_residual_precise_with_allowance`].
///
/// Booking solves at most one number of a posting (two unknowns are
/// refused), so at most one term below applies; summing them is the first
/// order bound should two ever be recorded.
fn solved_number_allowance(
    posting: &rustledger_core::Posting,
    units: Decimal,
    basis: WeightBasis<'_>,
) -> BigDecimal {
    use rustledger_core::{BookingDecision, CostNumber, PriceKind, SolvedNumbers};
    let solved = if posting.solved.is_empty() {
        // Marked for the plugins but not yet turned back into the flag
        // (`clear_interpolated_marks`): the mark does not say which.
        SolvedNumbers::UNRECORDED
    } else {
        posting.solved
    };
    if solved.contains(SolvedNumbers::UNRECORDED) {
        return unrecorded_solved_number_allowance(posting, units, basis);
    }
    let one = Decimal::ONE;
    let units_solved = solved.contains(SolvedNumbers::UNITS);
    let price_solved = solved.contains(SolvedNumbers::PRICE);
    let cost_solved = solved.contains(SolvedNumbers::COST);
    let mut allowance = BigDecimal::default();
    let mut add = |solved: bool, number: Decimal, factor: Decimal| {
        if solved {
            allowance += half_ulp_times(number, factor);
        }
    };
    // A reduction's cost is its lot's, never solved: only its units can be.
    let reduces = matches!(posting.booking, BookingDecision::Reduce);
    match basis {
        // A price still to be solved (a sigil left unanswered on a zero
        // residual) does not reach the weight, which is the units.
        WeightBasis::Units => add(units_solved, units, one),
        WeightBasis::Price(price, PriceKind::Unit) => {
            add(units_solved, units, price);
            add(price_solved, price, units);
        }
        // A total weighs as written, signed by the units: the units' number
        // does not reach the weight.
        WeightBasis::Price(total, PriceKind::Total) => add(price_solved, total, one),
        WeightBasis::Cost(CostNumber::PerUnit { value }) => {
            add(units_solved, units, *value);
            add(cost_solved, *value, units);
        }
        WeightBasis::Cost(CostNumber::Total { value }) => add(cost_solved, *value, one),
        // A reduction's share of its lot, booked as a total (#2417): the
        // product of its solved units and the lot's per-unit cost, rounded
        // once more to a `Decimal`. An elided-units sale (#2657) books here.
        // A cost solved from the residual (`{}`, an augmentation): its total
        // is the residual, and the per-unit cost derived from it does not
        // reach the weight; nor do the units.
        WeightBasis::Cost(CostNumber::PerUnitFromTotal(booked)) => {
            let share = units_solved && reduces;
            add(share, units, booked.per_unit);
            add(share || cost_solved, booked.total, one);
        }
        // Booking solves neither number of a compound cost, nor units beside
        // one (it refuses both); a solved cost here has the smaller of its
        // two parts' allowances, as `unrecorded_solved_number_allowance`.
        WeightBasis::Cost(CostNumber::Compound { per_unit, total }) => {
            add(units_solved, units, *per_unit);
            if cost_solved {
                allowance += half_ulp_times(*per_unit, units).min(half_ulp_times(*total, one));
            }
        }
    }
    allowance
}

/// [`solved_number_allowance`] for a posting known to have a solved number
/// but not which ([`rustledger_core::SolvedNumbers::UNRECORDED`]): its flag
/// came back from the plugins' [`rustledger_core::AUTOMATIC_META`] mark,
/// which says no more (`clear_interpolated_marks` in `book.rs`, which names
/// this site). Where the weight is a product of two numbers either of which
/// may be the solved one, the smaller of the two allowances is taken, which
/// is never more than the true one, so a written number never loosens the
/// check. It is stricter than the true one where the solved number is the
/// coarser in proportion to its size (a per-unit price solved against a
/// units number of 15 or more digits keeps only the places a `Decimal`'s
/// 28-digit scale leaves it); such a posting can still be reported, as it
/// was before booking recorded which number it solved (#3423). Revisit if
/// the mark ever carries which number it stands for. (A posting's value at
/// its price, which `sellgains` reads, tells the number from the booked
/// shape instead: `solved_numbers_at_price`.)
fn unrecorded_solved_number_allowance(
    posting: &rustledger_core::Posting,
    units: Decimal,
    basis: WeightBasis<'_>,
) -> BigDecimal {
    use rustledger_core::{BookingDecision, CostNumber, PriceKind};
    let one = Decimal::ONE;
    // A product of two numbers, either of which booking may have solved.
    let product = |a: Decimal, b: Decimal| half_ulp_times(a, b).min(half_ulp_times(b, a));
    // A reduction's cost is its lot's, never solved: only its units can be.
    let reduces = matches!(posting.booking, BookingDecision::Reduce);
    match basis {
        WeightBasis::Units => half_ulp_times(units, one),
        WeightBasis::Price(price, PriceKind::Unit) => product(units, price),
        // A total weighs as written, signed by the units: the units' number
        // does not reach the weight, so only the total can be the solved one.
        WeightBasis::Price(total, PriceKind::Total) => half_ulp_times(total, one),
        WeightBasis::Cost(CostNumber::PerUnit { value }) if reduces => {
            half_ulp_times(units, *value)
        }
        WeightBasis::Cost(CostNumber::PerUnit { value }) => product(units, *value),
        WeightBasis::Cost(CostNumber::Total { value }) => half_ulp_times(*value, one),
        WeightBasis::Cost(CostNumber::PerUnitFromTotal(booked)) if reduces => {
            half_ulp_times(units, booked.per_unit) + half_ulp_times(booked.total, one)
        }
        WeightBasis::Cost(CostNumber::PerUnitFromTotal(booked)) => {
            half_ulp_times(booked.total, one)
        }
        WeightBasis::Cost(CostNumber::Compound { per_unit, total }) => {
            product(units, *per_unit).min(half_ulp_times(*total, one))
        }
    }
}

/// [`calculate_residual_precise_with_allowance`] of the postings of
/// `transaction` that `keep` selects, each allowance capped (#3427).
///
/// The sums are exact, per the currency each posting weighs in. Each
/// currency's allowance is capped by what the rounding of solved numbers
/// actually left in the whole transaction ([`calculate_residual_precise`];
/// see "The cap" in [`priced_value_precise_with_allowance`]). For a check
/// comparing part of a transaction with another part, as beancount's
/// `sellgains` compares a sale's proceeds with its priced value.
#[must_use]
pub fn weights_precise_with_allowance(
    transaction: &Transaction,
    keep: impl Fn(&rustledger_core::Posting) -> bool,
) -> PreciseResidual {
    let whole = calculate_residual_precise(transaction);
    let mut kept = transaction.clone();
    kept.postings.retain(|posting| keep(posting));
    let mut sums = calculate_residual_precise_with_allowance(&kept);
    for (currency, allowance) in &mut sums.allowances {
        // A solved number weighs in its own currency here as in the
        // residual: the factor is the same.
        let cap = whole.get(currency).map(BigDecimal::abs).unwrap_or_default();
        if cap < *allowance {
            *allowance = cap;
        }
    }
    sums
}

/// The priced value of the lots of `transaction`, exactly, with the
/// rounding allowance of the numbers booking solved (#3427).
///
/// Each posting held at cost and priced is weighed at its price
/// ([`price_weight`]) instead of its cost: the priced value beancount's
/// `sellgains` compares with a sale's proceeds. `residuals` holds, per price currency, the exact sum of `units × price`
/// (signed as the units); `allowances`, how much of it the rounding of a
/// number booking solved accounts for, as the balance check's
/// [`calculate_residual_precise_with_allowance`] allows for it, and through
/// it.
///
/// # Which number
///
/// A posting at cost reaches its priced value through its units and its
/// price only, so of the numbers booking may have solved there only the
/// units count (`½ ulp(units) × price`). Where booking recorded which number
/// it solved ([`rustledger_core::Posting::solved`]), that is read as is. A
/// posting known only by the plugins' [`rustledger_core::AUTOMATIC_META`]
/// mark is told from its booked shape (`solved_numbers_at_price`), not by
/// the `min` that `unrecorded_solved_number_allowance` takes for a weight,
/// which assumes either number of the product may be the solved one: beside
/// a cost the price never is, and the cost, which may be, is not in the
/// product.
///
/// # The cap
///
/// `½ ulp × factor` bounds a solved number's rounding; it is not the
/// rounding. In the balance check the difference is nothing but that
/// rounding, so the bound is all it needs. Here the difference also holds
/// how far the price is from the cost, so a loose bound would hide it: units
/// solved to an exact `2` through `{5 USD}` against `-10 USD` have no
/// rounding at all, yet `½ ulp(2) × 6 USD` would pass `@ 6 USD`, `2 USD`
/// off. So each allowance is capped by the rounding the number really left.
/// Booking solves at most one number per currency of the residual, and
/// solves it so the exact residual is that number's rounding times its
/// factor there: units through `{c}` leave `|residual| / c` units of error,
/// `|residual| × price / c` at the price. A residual of zero (an exact
/// quotient) allows nothing; one rounded to the tolerance grid (#2591)
/// allows its share of what the tolerance already let through.
#[must_use]
pub fn priced_value_precise_with_allowance(transaction: &Transaction) -> PreciseResidual {
    use rustledger_core::{CostNumber, SolvedNumbers};
    let whole = calculate_residual_precise(transaction);
    let mut priced = PreciseResidual::default();
    for posting in &transaction.postings {
        let Some(cost) = posting.cost.as_deref() else {
            continue;
        };
        let Some(price) = posting
            .price
            .as_ref()
            .and_then(|price| price.amount.as_ref())
            .and_then(IncompleteAmount::as_amount)
        else {
            continue;
        };
        let mut at_price = posting.clone();
        // The solved numbers that reach `units × price`, recorded so the
        // canonical allowance reads them instead of the mark.
        at_price.solved = solved_numbers_at_price(posting);
        at_price.meta.remove(rustledger_core::AUTOMATIC_META);
        // Without its cost the posting weighs at its price.
        at_price.cost = None;
        let solved_units = at_price.solved.contains(SolvedNumbers::UNITS);
        let mut one = Transaction::new(transaction.date, "");
        one.postings.push(at_price);
        let sums = calculate_residual_precise_with_allowance(&one);
        for (currency, residual) in sums.residuals {
            *priced.residuals.entry(currency).or_default() += residual;
        }
        let Some(allowance) = sums.allowances.get(&price.currency) else {
            continue;
        };
        // The cap: the units' rounding, read off the residual of the cost
        // currency, at the price. Only units through a per-unit cost are
        // solved here (`solved_numbers_at_price`).
        let cap = match (&cost.number, &cost.currency) {
            (Some(CostNumber::PerUnit { value }), Some(currency))
                if solved_units && !value.is_zero() =>
            {
                whole.get(currency).map(BigDecimal::abs).unwrap_or_default()
                    * to_big(price.number.abs())
                    / to_big(value.abs())
            }
            _ => BigDecimal::default(),
        };
        *priced.allowances.entry(price.currency.clone()).or_default() += if cap < *allowance {
            cap
        } else {
            allowance.clone()
        };
    }
    priced
}

/// Which numbers booking solved that reach a priced posting's value at its
/// price, `units × price`, where the posting is held at cost
/// ([`priced_value_precise_with_allowance`]).
///
/// Recorded ([`rustledger_core::Posting::solved`]): as recorded. Known only
/// to be solved (the plugins' [`rustledger_core::AUTOMATIC_META`] mark, or
/// [`rustledger_core::SolvedNumbers::UNRECORDED`]), the booked shape says
/// which, because booking never solves a price beside a cost (it refuses the
/// sigil) and books a cost it solved (an augmentation's `{}`, `{USD}`,
/// `{date}`) as [`rustledger_core::CostNumber::PerUnitFromTotal`]
/// (`interpolate.rs`, where it records `COST`):
///
/// - a per-unit cost (written, or the lot's a reduction took): the units;
/// - a cost booked from its total: the cost, which the priced value does
///   not read, or the units of a reduction's share of a lot booked as a
///   total, which the shape does not tell from it. Nothing is taken, which
///   is never more than the true allowance, so a written number never
///   loosens the check (the rule of `unrecorded_solved_number_allowance`'s
///   `min`);
/// - any other cost (a total, a compound, none): booking solves no units
///   beside it, so nothing.
///
/// Revisit if the mark ever carries which number it stands for (as
/// `unrecorded_solved_number_allowance`).
fn solved_numbers_at_price(posting: &rustledger_core::Posting) -> rustledger_core::SolvedNumbers {
    use rustledger_core::{CostNumber, SolvedNumbers};
    if !is_interpolated(posting) {
        return SolvedNumbers::NONE;
    }
    if !posting.solved.is_empty() && !posting.solved.contains(SolvedNumbers::UNRECORDED) {
        return posting.solved;
    }
    match posting
        .cost
        .as_deref()
        .and_then(|cost| cost.number.as_ref())
    {
        Some(CostNumber::PerUnit { .. }) => SolvedNumbers::UNITS,
        _ => SolvedNumbers::NONE,
    }
}

/// Check if a transaction is balanced within the given tolerances
/// (low-level primitive).
///
/// The caller supplies the tolerance map. The validation pipeline does not
/// call this: it computes tolerances via [`transaction_tolerances`] and
/// escalates non-zero residuals to [`calculate_residual_precise`] (the
/// two-tier check from #1240). Pair this with [`transaction_tolerances`] —
/// not [`calculate_tolerance`] — if you need pipeline-equivalent balancing.
#[must_use]
#[allow(clippy::implicit_hasher)]
pub fn is_balanced(transaction: &Transaction, tolerances: &FxHashMap<Currency, Decimal>) -> bool {
    // Overflow in the fast tier means this tier has no answer, NOT that the
    // transaction is unbalanced: accumulation is order-dependent, so postings
    // of `[+7e28, +7e28, -7e28, -7e28]` overflow the running sum even though
    // they total exactly zero. Returning `false` is therefore a conservative
    // under-approximation — it can report a balanced transaction as unbalanced,
    // never the reverse.
    //
    // Acceptable only because this is a low-level primitive that the pipeline
    // does not use (see the doc above): `validate_transaction_balance`
    // escalates to `calculate_residual_precise`, which has no ceiling and gets
    // the exact answer. A caller who needs that must do the same rather than
    // trust this `false`.
    let Some(residuals) = calculate_residual(transaction) else {
        return false;
    };

    for (currency, residual) in residuals {
        let tolerance = tolerances.get(&currency).copied().unwrap_or(Decimal::ZERO); // Default 0 (exact balance for integer-only currencies)

        if residual.abs() > tolerance {
            return false;
        }
    }

    true
}

/// Normalize total prices (`@@`) to per-unit prices (`@`) on a transaction.
///
/// This converts a `PriceAnnotation` with `PriceKind::Total` to one with
/// `PriceKind::Unit` by dividing
/// the total price by the number of units. This should be called AFTER validation
/// (balance checking) to preserve exact total prices for precise residual calculation.
///
/// Matches Python beancount behavior where `@@` is converted to `@`.
pub fn normalize_prices(txn: &mut Transaction) {
    use rustledger_core::{PriceAnnotation, PriceKind};

    for posting in &mut txn.postings {
        if let (Some(IncompleteAmount::Complete(units)), Some(price)) =
            (&posting.units, &posting.price)
            && price.kind == PriceKind::Total
        {
            let normalized = match price.amount.as_ref().and_then(IncompleteAmount::as_amount) {
                Some(total_amount) if !units.number.is_zero() => {
                    // Checked (#2327 follow-up, found by the widened fuzzer in
                    // #2340): a total far larger than the unit count makes this
                    // quotient leave `Decimal`'s range, where a bare `/` PANICS.
                    // `None` leaves the `@@` price as written, which is what the
                    // zero-units arm below already does when it cannot convert.
                    // So does a quotient that underflowed to zero.
                    rustledger_core::per_unit_price(total_amount.number, units.number).map(
                        |per_unit| {
                            PriceAnnotation::unit(Amount::new(per_unit, &total_amount.currency))
                        },
                    )
                }
                Some(_) => None, // units.number is zero — leave alone
                None => {
                    // Empty (`@@` with no amount) — Total → Unit sigil swap.
                    // `total_incomplete` with no complete amount cannot be
                    // normalized because we don't have a number to divide.
                    if price.amount.is_none() {
                        Some(PriceAnnotation::unit_empty())
                    } else {
                        None
                    }
                }
            };
            // Overwrite the existing box in place — the pattern above matched
            // `Some`, so the slot is there — rather than boxing a second
            // annotation and dropping the parse-time one.
            if let (Some(normalized_price), Some(slot)) = (normalized, posting.price.as_mut()) {
                **slot = normalized_price;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;
    use rustledger_core::{CostSpec, IncompleteAmount, NaiveDate, Posting, PriceAnnotation};

    fn date(year: i32, month: u32, day: u32) -> NaiveDate {
        rustledger_core::naive_date(year, month, day).unwrap()
    }

    /// #3460: `1e-18 BTC @ 1e-11 EUR` weighs `1E-29 EUR`, which `Decimal`'s
    /// multiplication rounds to zero, so the rounded residual is exactly zero
    /// against `0 EUR`. The fast tier must call that unknown, not balanced,
    /// so the check escalates and finds the residual bean-check reports.
    #[test]
    fn test_residual_is_zero_rounded_product_is_unknown() {
        use std::str::FromStr;

        let tiny = |sign: Decimal| {
            Posting::new(
                "Assets:A",
                Amount::new(sign * dec!(0.000000000000000001), "BTC"),
            )
            .with_price(PriceAnnotation::unit(Amount::new(
                dec!(0.00000000001),
                "EUR",
            )))
        };
        let txn = Transaction::new(date(2023, 1, 1), "tiny")
            .with_synthesized_posting(tiny(Decimal::ONE))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(0), "EUR")));
        // The rounded residual is zero; that is the bug's whole mechanism.
        let rounded = calculate_residual(&txn).expect("fixture fits in Decimal");
        assert!(rounded.values().all(Decimal::is_zero), "{rounded:?}");
        assert!(!residual_is_zero(&txn));
        assert_eq!(
            calculate_residual_precise(&txn).get("EUR"),
            Some(&BigDecimal::from_str("1E-29").unwrap())
        );

        // The same at a per-unit cost.
        let at_cost = Transaction::new(date(2023, 1, 1), "tiny cost")
            .with_synthesized_posting(
                Posting::new("Assets:A", Amount::new(dec!(0.000000000000000001), "BTC")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(0.00000000001),
                        })
                        .with_currency("EUR"),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(0), "EUR")));
        assert!(!residual_is_zero(&at_cost));

        // Two rounded products that cancel exactly: unknown to the fast tier,
        // zero to the exact one, so the check still passes it.
        let cancels = Transaction::new(date(2023, 1, 1), "cancels")
            .with_synthesized_posting(tiny(Decimal::ONE))
            .with_synthesized_posting(tiny(Decimal::NEGATIVE_ONE));
        assert!(!residual_is_zero(&cancels));
        assert!(
            calculate_residual_precise(&cancels)
                .values()
                .all(bigdecimal::Zero::is_zero)
        );

        // An exact product is decided by the fast tier alone.
        let exact = Transaction::new(date(2023, 1, 1), "exact")
            .with_synthesized_posting(
                Posting::new("Assets:A", Amount::new(dec!(1.5), "BTC"))
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(2.25), "EUR"))),
            )
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-3.375), "EUR")));
        assert!(residual_is_zero(&exact));
    }

    // =========================================================================
    // cost_number_weight / price_weight — the public single-source arithmetic
    // =========================================================================

    #[test]
    fn cost_number_weight_covers_all_variants() {
        use rustledger_core::{BookedCost, CostNumber};
        // PerUnit: units × per_unit.
        assert_eq!(
            cost_number_weight(dec!(10), &CostNumber::PerUnit { value: dec!(5.00) }),
            Some(dec!(50.00)),
        );
        // Total: preserved total, sign following units.
        assert_eq!(
            cost_number_weight(
                dec!(3),
                &CostNumber::Total {
                    value: dec!(100.00)
                }
            ),
            Some(dec!(100.00)),
        );
        assert_eq!(
            cost_number_weight(
                dec!(-3),
                &CostNumber::Total {
                    value: dec!(100.00)
                }
            ),
            Some(dec!(-100.00)),
        );
        // PerUnitFromTotal: the preserved total EXACTLY — not per_unit × units,
        // which for 100/3 would give 99.99999... at the 28-digit ceiling.
        let booked = CostNumber::PerUnitFromTotal(BookedCost {
            per_unit: dec!(100.00) / dec!(3),
            total: dec!(100.00),
        });
        assert_eq!(cost_number_weight(dec!(3), &booked), Some(dec!(100.00)));
        assert_eq!(cost_number_weight(dec!(-3), &booked), Some(dec!(-100.00)));
        // Compound {a # b}: N·a + b, lump signed with units (#1700).
        let compound = CostNumber::Compound {
            per_unit: dec!(5.00),
            total: dec!(10.00),
        };
        assert_eq!(cost_number_weight(dec!(10), &compound), Some(dec!(60.00)));
        assert_eq!(cost_number_weight(dec!(-10), &compound), Some(dec!(-60.00)));
    }

    /// #1943: a compound `{a # b}` cost weighs what the AUTHOR WROTE.
    ///
    /// Deliberately stricter than Python. beancount treats a `#` spec as
    /// incomplete and solves it from the residual, so `{# 9.95 USD}` on 10
    /// units against -19.90 cash books a per-unit cost of 1.990 — discarding
    /// the 9.95 the user typed. We weigh the written total and let the balance
    /// validator report the inconsistency as E3001.
    ///
    /// Pinned here because the divergence is easy to "fix" by accident: making
    /// the weight follow the residual would make three parser-lima fixtures
    /// pass and would silently reintroduce cost bases the user never wrote.
    #[test]
    fn compound_cost_uses_the_written_numbers() {
        use rust_decimal_macros::dec;
        use rustledger_core::CostNumber;
        // `{# 9.95}` — per-unit 0, total 9.95, 10 units.
        assert_eq!(
            cost_number_weight(
                dec!(10),
                &CostNumber::Compound {
                    per_unit: dec!(0),
                    total: dec!(9.95),
                }
            ),
            Some(dec!(9.95)),
            "the weight is the WRITTEN total, not one solved from the residual",
        );
        // `{45.23 # }` — per-unit 45.23, total 0, 20 units.
        assert_eq!(
            cost_number_weight(
                dec!(20),
                &CostNumber::Compound {
                    per_unit: dec!(45.23),
                    total: dec!(0),
                }
            ),
            Some(dec!(904.60)),
            "a written per-unit stays per-unit; beancount would divide by units",
        );
    }

    #[test]
    fn price_weight_unit_and_total_signs() {
        use rustledger_core::PriceKind;
        // `@` per-unit: units × price, sign through units.
        assert_eq!(
            price_weight(dec!(10), dec!(1.50), PriceKind::Unit),
            Some(dec!(15.00)),
        );
        assert_eq!(
            price_weight(dec!(-10), dec!(1.50), PriceKind::Unit),
            Some(dec!(-15.00)),
        );
        // `@@` total: positive magnitude in source, sign follows units —
        // the #1052 credit-side flip.
        assert_eq!(
            price_weight(dec!(10), dec!(15.00), PriceKind::Total),
            Some(dec!(15.00)),
        );
        assert_eq!(
            price_weight(dec!(-10), dec!(15.00), PriceKind::Total),
            Some(dec!(-15.00)),
        );
        // Zero units weigh zero for both kinds.
        assert_eq!(
            price_weight(dec!(0), dec!(15.00), PriceKind::Total),
            Some(dec!(0))
        );
    }

    // =========================================================================
    // Basic residual tests (existing)
    // =========================================================================

    #[test]
    fn test_calculate_residual_balanced() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-50.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    #[test]
    fn test_calculate_residual_unbalanced() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-45.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        assert_eq!(residual.get("USD"), Some(&dec!(5.00)));
    }

    #[test]
    fn test_is_balanced() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-50.00), "USD"),
            ));

        let tolerances = calculate_tolerance(&[
            &Amount::new(dec!(50.00), "USD"),
            &Amount::new(dec!(-50.00), "USD"),
        ]);

        assert!(is_balanced(&txn, &tolerances));
    }

    #[test]
    fn test_is_balanced_within_tolerance() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.004), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-50.00), "USD"),
            ));

        let tolerances = calculate_tolerance(&[
            &Amount::new(dec!(50.004), "USD"),
            &Amount::new(dec!(-50.00), "USD"),
        ]);

        // 0.004 is within tolerance of 0.005 (scale 2 -> 0.005)
        assert!(is_balanced(&txn, &tolerances));
    }

    #[test]
    fn test_is_balanced_detects_imbalance() {
        // Mutation guard (#1238): the existing is_balanced tests only
        // assert the TRUE (balanced) cases, so replacing the whole body
        // with `true` survived the suite — the balance check could be
        // wholly broken and no test would notice. Assert the FALSE case.
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-49.00), "USD"),
            ));
        // Residual is 1.00 USD against zero tolerance — clearly unbalanced.
        let mut tolerances = FxHashMap::default();
        tolerances.insert(Currency::from("USD"), Decimal::ZERO);
        assert!(
            !is_balanced(&txn, &tolerances),
            "a 1.00 USD residual with zero tolerance must be detected as unbalanced"
        );
    }

    #[test]
    fn test_is_balanced_at_exact_tolerance_boundary() {
        // Mutation guard (#1238): the comparison is `residual.abs() >
        // tolerance`, so a residual EXACTLY at the tolerance is balanced
        // (strict greater-than). This kills the `>`->`>=` and `>`->`==`
        // mutants, both of which would wrongly reject the boundary case.
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.01), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-50.00), "USD"),
            ));
        // Residual 0.01 exactly equals the tolerance: balanced under `>`.
        let mut tolerances = FxHashMap::default();
        tolerances.insert(Currency::from("USD"), dec!(0.01));
        assert!(
            is_balanced(&txn, &tolerances),
            "a residual exactly at the tolerance must be treated as balanced"
        );
    }

    #[test]
    fn test_calculate_tolerance() {
        let amounts = [
            Amount::new(dec!(100), "USD"),    // scale 0 -> tol 0.5
            Amount::new(dec!(50.00), "USD"),  // scale 2 -> tol 0.005
            Amount::new(dec!(25.000), "EUR"), // scale 3 -> tol 0.0005
        ];

        let refs: Vec<&Amount> = amounts.iter().collect();
        let tolerances = calculate_tolerance(&refs);

        // USD should use the max tolerance (0.5 from scale 0)
        assert_eq!(tolerances.get("USD"), Some(&dec!(0.5)));
        assert_eq!(tolerances.get("EUR"), Some(&dec!(0.0005)));
    }

    // =========================================================================
    // Cost-based residual tests
    // =========================================================================

    /// Test residual calculation with per-unit cost.
    /// Buy 10 AAPL at $150 each = $1500 total cost in USD.
    #[test]
    fn test_calculate_residual_with_per_unit_cost() {
        let txn = Transaction::new(date(2024, 1, 15), "Buy stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(150.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-1500.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Cost posting contributes 10 * 150 = 1500 USD
        // Cash posting contributes -1500 USD
        // Residual should be 0
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
        // AAPL should not appear in residuals (cost converts to USD)
        assert_eq!(residual.get("AAPL"), None);
    }

    /// Fitness function: the fast (`Decimal`) and precise (`BigDecimal`) residual
    /// paths now share one generic engine ([`residual_weight`]), so they must
    /// produce equal residuals per currency. Guards against a future
    /// re-specialization of one path drifting from the other. Exercises every
    /// weight arm in a single transaction.
    #[test]
    fn fast_and_precise_residual_agree_across_weight_arms() {
        use std::str::FromStr;

        let txn = Transaction::new(date(2024, 1, 15), "Every weight arm")
            // per-unit cost
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(150.00),
                        })
                        .with_currency("USD"),
                ),
            )
            // total cost, negative units
            .with_synthesized_posting(
                Posting::new("Assets:Bond", Amount::new(dec!(-3), "BOND")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total {
                            value: dec!(450.00),
                        })
                        .with_currency("USD"),
                ),
            )
            // unit price
            .with_synthesized_posting(
                Posting::new("Assets:USD", Amount::new(dec!(-100.00), "USD"))
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(0.85), "EUR"))),
            )
            // total price
            .with_synthesized_posting(
                Posting::new("Assets:GBP", Amount::new(dec!(20.00), "GBP"))
                    .with_price(PriceAnnotation::total(Amount::new(dec!(26.00), "EUR"))),
            )
            // simple
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-12.34), "USD"),
            ));

        let fast = calculate_residual(&txn).expect("fixture fits in Decimal");
        let precise = calculate_residual_precise(&txn);

        assert_eq!(
            fast.len(),
            precise.len(),
            "fast {fast:?} and precise {precise:?} cover different currency sets"
        );
        for (currency, fval) in &fast {
            let pval = precise.get(currency).expect("currency present in precise");
            // Compare via the precise value's string form parsed back to Decimal
            // (exact for these values) — avoids BigDecimal scale-sensitive `==`.
            let pval_as_dec = Decimal::from_str(&pval.to_string()).unwrap();
            assert_eq!(
                *fval, pval_as_dec,
                "fast and precise residual disagree for {currency}: {fval} vs {pval}"
            );
        }
    }

    /// Test residual calculation with total cost.
    /// Buy 10 AAPL with total cost of $1500.
    #[test]
    fn test_calculate_residual_with_total_cost() {
        let txn = Transaction::new(date(2024, 1, 15), "Buy stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total {
                            value: dec!(1500.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-1500.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Total cost posting contributes 1500 * signum(10) = 1500 USD
        // Cash posting contributes -1500 USD
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    /// Test residual calculation with total cost and negative units (sell).
    #[test]
    fn test_calculate_residual_with_total_cost_negative_units() {
        let txn = Transaction::new(date(2024, 1, 15), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-10), "AAPL")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total {
                            value: dec!(1500.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(1500.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Total cost with negative units: 1500 * signum(-10) = -1500 USD
        // Cash posting contributes +1500 USD
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    /// Test cost spec without amount/currency falls back to units.
    #[test]
    fn test_calculate_residual_cost_without_amount_skips() {
        // When a posting has an empty cost spec (e.g., `{}`) and no price annotation,
        // it doesn't contribute to the residual because the cost will be determined
        // by lot matching during booking. This matches Python beancount behavior.
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL"))
                    .with_cost(CostSpec::empty()), // Empty cost spec - doesn't contribute
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-10), "AAPL")));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Empty cost spec posting doesn't contribute, only the second posting does
        assert_eq!(residual.get("AAPL"), Some(&dec!(-10)));
    }

    /// Issue #1026: when an empty cost spec is paired with a price
    /// annotation (`{} @ price`), the residual computation must NOT
    /// fall through to using the price as the posting's weight. The
    /// canonical weight of a cost-tracked posting is `units × cost`,
    /// not `units × price`. Pre-fix, this branch produced a balanced
    /// residual using the wrong weight; the htsec compat fixture (and
    /// the interpolate.rs caller chain) was the visible victim.
    ///
    /// Pinned here at the lib.rs level so a future revert of the
    /// branch reordering would fail this test directly, independent
    /// of the interpolate.rs end-to-end tests.
    #[test]
    fn test_calculate_residual_empty_cost_spec_with_price_skips_not_uses_price() {
        let txn = Transaction::new(date(2024, 1, 15), "Sale, empty cost + price")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-10), "HOOL"))
                    .with_cost(CostSpec::empty())
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(150),
                        "USD",
                    ))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(1500), "USD")));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Pre-fix: residual[USD] = 0 (price-as-weight contributed
        // -1500, cancelling cash's +1500).
        // Post-fix: residual[USD] = +1500 (cost-unknown skipped, only
        // cash contributes; the residual stays open for booking-pass
        // lot matching to resolve via cost basis).
        assert_eq!(residual.get("USD"), Some(&dec!(1500)));
    }

    /// Companion to the previous test for the `BigDecimal` variant.
    /// Same fix, same semantics.
    #[test]
    fn test_calculate_residual_precise_empty_cost_spec_with_price_skips_not_uses_price() {
        use bigdecimal::BigDecimal;
        use std::str::FromStr;

        let txn = Transaction::new(date(2024, 1, 15), "Sale, empty cost + price")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-10), "HOOL"))
                    .with_cost(CostSpec::empty())
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(150),
                        "USD",
                    ))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(1500), "USD")));

        let residual = calculate_residual_precise(&txn);
        assert_eq!(
            residual.get("USD"),
            Some(&BigDecimal::from_str("1500").unwrap())
        );
    }

    /// The allowance of one posting, with `solved` recorded as booking solved.
    fn allowance_of(
        mut posting: Posting,
        solved: rustledger_core::SolvedNumbers,
    ) -> FxHashMap<Currency, BigDecimal> {
        posting.solved = solved;
        let txn = Transaction::new(date(2024, 1, 2), "t").with_synthesized_posting(posting);
        calculate_residual_precise_with_allowance(&txn).allowances
    }

    fn big(s: &str) -> BigDecimal {
        use std::str::FromStr;
        BigDecimal::from_str(s).unwrap()
    }

    fn in_currency(currency: &str, allowance: &str) -> FxHashMap<Currency, BigDecimal> {
        let mut m = FxHashMap::default();
        m.insert(Currency::from(currency), big(allowance));
        m
    }

    /// Each kind of solved number gets `½ ulp × |factor|` in the currency its
    /// weight lands in, the factor the one that turns it into that currency
    /// (#3421), and booking records which number it solved, so the factor is
    /// the exact one (#3423). A posting booking did not solve gets nothing,
    /// nor does a solved number that does not reach the weight.
    #[test]
    fn test_calculate_residual_precise_with_allowance_per_solved_number_kind() {
        use rustledger_core::SolvedNumbers as S;
        let usd = |s: &str| in_currency("USD", s);
        let units = Posting::new(
            "Assets:Eur",
            Amount::new(dec!(204.4871647289052607344307586), "EUR"),
        );
        // Units alone: factor 1, in the units currency.
        assert_eq!(
            allowance_of(units.clone(), S::UNITS),
            in_currency("EUR", "5E-26")
        );
        assert!(allowance_of(units.clone(), S::NONE).is_empty());
        // Units solved through `@ 17374 USD`: ½ × 1e-25 × 17374.
        let priced = units
            .clone()
            .with_price(PriceAnnotation::unit(Amount::new(dec!(17374), "USD")));
        assert_eq!(allowance_of(priced.clone(), S::UNITS), usd("8.687E-22"));
        assert!(allowance_of(priced.clone(), S::NONE).is_empty());
        // The same posting with its price solved instead: ½ ulp(17374) × units.
        assert_eq!(
            allowance_of(priced, S::PRICE),
            usd("102.2435823644526303672153793")
        );
        // A per-unit price solved beside written units: ½ ulp(price) × units.
        let solved_price = Posting::new("Assets:Eur", Amount::new(dec!(3), "EUR")).with_price(
            PriceAnnotation::unit(Amount::new(dec!(3.3333333333333333333333333333), "USD")),
        );
        assert_eq!(allowance_of(solved_price.clone(), S::PRICE), usd("1.5E-28"));
        // Its units solved instead: ½ × 1 × the price.
        assert_eq!(
            allowance_of(solved_price, S::UNITS),
            usd("1.66666666666666666666666666665")
        );
        // A total price weighs as written: ½ ulp(total) × 1 when it is the
        // solved number, nothing when the units are (they do not weigh).
        let total = Posting::new("Assets:Eur", Amount::new(dec!(3), "EUR"))
            .with_price(PriceAnnotation::total(Amount::new(dec!(10.5), "USD")));
        assert_eq!(allowance_of(total.clone(), S::PRICE), usd("0.05"));
        assert!(allowance_of(total, S::UNITS).is_empty());
        // Units through a per-unit cost: ½ ulp(units) × cost; the cost
        // solved: ½ ulp(cost) × units.
        let lot = |value| {
            CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnit { value })
                .with_currency("USD")
        };
        let at_cost = units.with_cost(lot(dec!(17374)));
        assert_eq!(allowance_of(at_cost.clone(), S::UNITS), usd("8.687E-22"));
        assert_eq!(
            allowance_of(at_cost, S::COST),
            usd("102.2435823644526303672153793")
        );
        // A reduction at its lot's cost: the units, ½ ulp(units) × cost.
        let mut sold =
            Posting::new("Assets:Stock", Amount::new(dec!(-0.125), "X")).with_cost(lot(dec!(80)));
        sold.booking = rustledger_core::BookingDecision::Reduce;
        assert_eq!(allowance_of(sold, S::UNITS), usd("0.040"));
        // A cost booked from its total (`{}`): the total weighs, ½ ulp × 1;
        // units under it do not weigh.
        let booked = rustledger_core::BookedCost::try_new(
            dec!(1.428571428571428571428571429),
            dec!(10),
            dec!(7),
        )
        .unwrap();
        let from_total = Posting::new("Assets:Stock", Amount::new(dec!(7), "HOOL")).with_cost(
            CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnitFromTotal(booked))
                .with_currency("USD"),
        );
        assert_eq!(allowance_of(from_total.clone(), S::COST), usd("0.5"));
        assert!(allowance_of(from_total.clone(), S::UNITS).is_empty());
        // The same as a reduction's share of its lot with solved units
        // (an elided-units sale): ½ ulp(units) × per-unit + ½ ulp(total).
        let mut share = from_total;
        share.booking = rustledger_core::BookingDecision::Reduce;
        assert_eq!(
            allowance_of(share, S::UNITS),
            usd("1.2142857142857142857142857145")
        );
        // A zero's ulp is `Decimal`'s finest.
        let zero = Posting::new("Assets:Cash", Amount::new(dec!(0), "USD"));
        assert_eq!(allowance_of(zero, S::UNITS), usd("5E-29"));
    }

    /// A posting whose flag came back from the plugins' mark, which does not
    /// say which number was solved, keeps #3422's rule: the smallest
    /// candidate where the weight is a product (#3423). So does a posting
    /// still carrying the mark itself.
    #[test]
    fn test_calculate_residual_precise_with_allowance_unrecorded_takes_the_smaller() {
        use rustledger_core::SolvedNumbers as S;
        let usd = |s: &str| in_currency("USD", s);
        let priced = Posting::new(
            "Assets:Eur",
            Amount::new(dec!(204.4871647289052607344307586), "EUR"),
        )
        .with_price(PriceAnnotation::unit(Amount::new(dec!(17374), "USD")));
        // min(½ × 1e-25 × 17374, ½ × 1 × 204.48...).
        assert_eq!(
            allowance_of(priced.clone(), S::UNRECORDED),
            usd("8.687E-22")
        );
        let mut marked = priced;
        marked.meta.insert(
            rustledger_core::AUTOMATIC_META.to_string(),
            rustledger_core::MetaValue::Bool(true),
        );
        assert_eq!(allowance_of(marked, S::NONE), usd("8.687E-22"));
        // A units number of 15 digits under a price of 14 significant
        // digits: the price is the coarser, so `min` picks the units' term,
        // nine times smaller than the price's own rounding, which booking
        // recording `PRICE` allows.
        let coarse =
            Posting::new("Assets:Tok", Amount::new(dec!(300000000000007), "TOK")).with_price(
                PriceAnnotation::unit(Amount::new(dec!(0.0000000000000033333333333333), "USD")),
            );
        assert_eq!(
            allowance_of(coarse.clone(), S::UNRECORDED),
            usd("1.66666666666665E-15")
        );
        assert_eq!(
            allowance_of(coarse, S::PRICE),
            usd("1.5000000000000350E-14")
        );
        // A compound cost: the smallest of its three candidates
        // (units 0.5 × 1.25, per-unit 0.005 × 7, total 0.005 × 1).
        let compound = Posting::new("Assets:Stock", Amount::new(dec!(7), "HOOL")).with_cost(
            CostSpec::empty()
                .with_number(rustledger_core::CostNumber::Compound {
                    per_unit: dec!(1.25),
                    total: dec!(10.00),
                })
                .with_currency("USD"),
        );
        assert_eq!(allowance_of(compound, S::UNRECORDED), usd("0.005"));
    }

    /// `units {cost} @ price` beside a written cash leg, `units` solved as
    /// `solved` says.
    fn sale(
        units: Decimal,
        cost: rustledger_core::CostNumber,
        price: Decimal,
        solved: rustledger_core::SolvedNumbers,
        cash: Decimal,
    ) -> Transaction {
        let mut lot = Posting::new("Assets:Stock", Amount::new(units, "DYNE"))
            .with_cost(CostSpec::empty().with_number(cost).with_currency("USD"))
            .with_price(PriceAnnotation::unit(Amount::new(price, "USD")));
        lot.solved = solved;
        Transaction::new(date(2021, 3, 20), "t")
            .with_synthesized_posting(lot)
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(cash, "USD")))
    }

    /// The priced value of a lot (`units × price`, what `sellgains` reads)
    /// allows the units booking solved through the cost their rounding,
    /// the balance check's `½ ulp × price`, capped by the rounding they
    /// left in the residual (#3427). Told from the mark alone as from the
    /// recorded flag; a written number, a solved cost and an exact quotient
    /// allow nothing.
    #[test]
    fn test_priced_value_precise_with_allowance_units_solved_through_the_cost() {
        use rustledger_core::{BookedCost, CostNumber, SolvedNumbers as S};
        let usd = |s: &str| in_currency("USD", s);
        let per_unit = |value| CostNumber::PerUnit { value };
        // The issue's ledger: `DYNE {135.6559 USD} @ 135.6559 USD` against
        // `-1843 USD`. The units' exact weight misses 1843 by 5.48491E-26,
        // within their ½ ulp × price, 6.782795E-26: that is the allowance.
        let units = dec!(13.585844773430422119494986949);
        let price = dec!(135.6559);
        let repro = |solved| sale(units, per_unit(price), price, solved, dec!(-1843));
        let recorded = priced_value_precise_with_allowance(&repro(S::UNITS));
        assert_eq!(
            recorded.residuals.get("USD"),
            Some(&big("1843.0000000000000000000000000548491"))
        );
        assert_eq!(recorded.allowances, usd("5.48491E-26"));
        // The mark (what a plugin sees) and a flag restored from it are
        // told from the per-unit cost: the same allowance.
        let mut marked = repro(S::NONE);
        marked.postings[0].meta.insert(
            rustledger_core::AUTOMATIC_META.to_string(),
            rustledger_core::MetaValue::Bool(true),
        );
        assert_eq!(
            priced_value_precise_with_allowance(&marked).allowances,
            recorded.allowances
        );
        assert_eq!(
            priced_value_precise_with_allowance(&repro(S::UNRECORDED)).allowances,
            recorded.allowances
        );
        // The same units written by hand: nothing.
        assert!(
            priced_value_precise_with_allowance(&repro(S::NONE))
                .allowances
                .is_empty()
        );
        // The cap: `2 DYNE {5 USD}` solved exactly against `-10 USD` has no
        // rounding, where ½ ulp(2) × 6 would let `@ 6 USD` pass 2 USD off.
        let exact = priced_value_precise_with_allowance(&sale(
            dec!(2),
            per_unit(dec!(5)),
            dec!(6),
            S::UNITS,
            dec!(-10),
        ));
        assert_eq!(exact.residuals.get("USD"), Some(&big("12")));
        assert_eq!(exact.allowances, usd("0"));
        // A cost booked from its total: recorded, the solved number is the
        // cost, which the priced value does not read; marked, it may be
        // that or a reduction's units, and nothing is taken.
        let from_total = || {
            CostNumber::PerUnitFromTotal(
                BookedCost::try_new(dec!(134.6), dec!(1346), dec!(10)).unwrap(),
            )
        };
        for solved in [S::COST, S::UNRECORDED] {
            let sums = priced_value_precise_with_allowance(&sale(
                dec!(10),
                from_total(),
                dec!(135),
                solved,
                dec!(-1346),
            ));
            assert_eq!(sums.residuals.get("USD"), Some(&big("1350")));
            assert!(sums.allowances.is_empty(), "{solved:?}");
        }
    }

    /// The weights of part of a transaction keep the balance check's
    /// allowance, capped by the rounding the solved number left in the
    /// whole residual (#3427): cash solved exactly as `40.0` allows nothing,
    /// though ½ ulp(40.0) is 0.05; cash solved through a price as a
    /// non-terminating quotient keeps its own.
    #[test]
    fn test_weights_precise_with_allowance_capped_by_the_residual() {
        use rustledger_core::{CostNumber, SolvedNumbers as S};
        let mut exact = sale(
            dec!(-3),
            CostNumber::PerUnit { value: dec!(10.0) },
            dec!(13.33),
            S::NONE,
            dec!(40.0),
        );
        exact.postings[1].solved = S::UNITS;
        exact = exact
            .with_synthesized_posting(Posting::new("Income:Gains", Amount::new(dec!(-10), "USD")));
        let cash = |p: &Posting| p.account.as_str() == "Assets:Cash";
        let sums = weights_precise_with_allowance(&exact, cash);
        assert_eq!(sums.residuals.get("USD"), Some(&big("40.0")));
        assert_eq!(sums.allowances, in_currency("USD", "0"));

        // `EUR @ 3 USD` solved against a 10 USD sale: 3.33…3 EUR (28
        // places), whose weight misses 10 USD by 1E-28 USD, under its ½ ulp
        // × 3 = 1.5E-28.
        let mut eur = Posting::new(
            "Assets:Eur",
            Amount::new(dec!(3.3333333333333333333333333333), "EUR"),
        )
        .with_price(PriceAnnotation::unit(Amount::new(dec!(3), "USD")));
        eur.solved = S::UNITS;
        let proceeds = Transaction::new(date(2021, 3, 20), "t")
            .with_synthesized_posting(eur)
            .with_synthesized_posting(Posting::new("Income:Gains", Amount::new(dec!(-10), "USD")));
        let sums =
            weights_precise_with_allowance(&proceeds, |p| p.account.as_str() == "Assets:Eur");
        assert_eq!(
            sums.residuals.get("USD"),
            Some(&big("9.9999999999999999999999999999"))
        );
        assert_eq!(sums.allowances, in_currency("USD", "1E-28"));
    }

    // =========================================================================
    // Price annotation residual tests
    // =========================================================================

    /// Test residual with per-unit price annotation (@).
    /// -100 USD @ 0.85 EUR means we're converting 100 USD to EUR at 0.85 rate.
    #[test]
    fn test_calculate_residual_with_unit_price() {
        let txn = Transaction::new(date(2024, 1, 15), "Currency exchange")
            .with_synthesized_posting(
                Posting::new("Assets:USD", Amount::new(dec!(-100.00), "USD"))
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(0.85), "EUR"))),
            )
            .with_synthesized_posting(Posting::new("Assets:EUR", Amount::new(dec!(85.00), "EUR")));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Price posting: |-100| * 0.85 * signum(-100) = -85 EUR
        // EUR posting: +85 EUR
        // Total: 0 EUR
        assert_eq!(residual.get("EUR"), Some(&dec!(0)));
        // USD should not appear (converted to EUR)
        assert_eq!(residual.get("USD"), None);
    }

    /// Test residual with total price annotation (@@).
    #[test]
    fn test_calculate_residual_with_total_price() {
        let txn = Transaction::new(date(2024, 1, 15), "Currency exchange")
            .with_synthesized_posting(
                Posting::new("Assets:USD", Amount::new(dec!(-100.00), "USD"))
                    .with_price(PriceAnnotation::total(Amount::new(dec!(85.00), "EUR"))),
            )
            .with_synthesized_posting(Posting::new("Assets:EUR", Amount::new(dec!(85.00), "EUR")));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Total price: 85 * signum(-100) = -85 EUR
        // EUR posting: +85 EUR
        assert_eq!(residual.get("EUR"), Some(&dec!(0)));
    }

    /// Test residual with positive units and unit price.
    #[test]
    fn test_calculate_residual_with_unit_price_positive() {
        let txn = Transaction::new(date(2024, 1, 15), "Buy EUR")
            .with_synthesized_posting(
                Posting::new("Assets:EUR", Amount::new(dec!(85.00), "EUR"))
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(1.18), "USD"))),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:USD",
                Amount::new(dec!(-100.30), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Price posting: |85| * 1.18 * signum(85) = 100.30 USD
        // USD posting: -100.30 USD
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    /// Test `UnitIncomplete` price annotation with complete amount.
    #[test]
    fn test_calculate_residual_unit_incomplete_with_amount() {
        let txn = Transaction::new(date(2024, 1, 15), "Exchange")
            .with_synthesized_posting(
                Posting::new("Assets:USD", Amount::new(dec!(-100.00), "USD")).with_price(
                    PriceAnnotation::unit_incomplete(IncompleteAmount::Complete(Amount::new(
                        dec!(0.85),
                        "EUR",
                    ))),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:EUR", Amount::new(dec!(85.00), "EUR")));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        assert_eq!(residual.get("EUR"), Some(&dec!(0)));
    }

    /// Test `TotalIncomplete` price annotation with complete amount.
    #[test]
    fn test_calculate_residual_total_incomplete_with_amount() {
        let txn = Transaction::new(date(2024, 1, 15), "Exchange")
            .with_synthesized_posting(
                Posting::new("Assets:USD", Amount::new(dec!(-100.00), "USD")).with_price(
                    PriceAnnotation::total_incomplete(IncompleteAmount::Complete(Amount::new(
                        dec!(85.00),
                        "EUR",
                    ))),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:EUR", Amount::new(dec!(85.00), "EUR")));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        assert_eq!(residual.get("EUR"), Some(&dec!(0)));
    }

    /// Test `UnitIncomplete` without amount falls back to units.
    #[test]
    fn test_calculate_residual_unit_incomplete_no_amount_fallback() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(
                Posting::new("Assets:USD", Amount::new(dec!(100.00), "USD")).with_price(
                    PriceAnnotation::unit_incomplete(IncompleteAmount::NumberOnly(dec!(0.85))),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:USD",
                Amount::new(dec!(-100.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Falls back to units since no currency in incomplete amount
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    /// Test `TotalIncomplete` without amount falls back to units.
    #[test]
    fn test_calculate_residual_total_incomplete_no_amount_fallback() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(
                Posting::new("Assets:USD", Amount::new(dec!(100.00), "USD")).with_price(
                    PriceAnnotation::total_incomplete(IncompleteAmount::NumberOnly(dec!(85.00))),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:USD",
                Amount::new(dec!(-100.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    /// Test `UnitEmpty` price annotation falls back to units.
    #[test]
    fn test_calculate_residual_unit_empty_fallback() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(
                Posting::new("Assets:USD", Amount::new(dec!(100.00), "USD"))
                    .with_price(PriceAnnotation::unit_empty()),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:USD",
                Amount::new(dec!(-100.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Falls back to units
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    /// Test `TotalEmpty` price annotation falls back to units.
    #[test]
    fn test_calculate_residual_total_empty_fallback() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(
                Posting::new("Assets:USD", Amount::new(dec!(100.00), "USD"))
                    .with_price(PriceAnnotation::total_empty()),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:USD",
                Amount::new(dec!(-100.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    // =========================================================================
    // Mixed and edge case tests
    // =========================================================================

    /// Test transaction with both cost and regular postings.
    #[test]
    fn test_calculate_residual_mixed_cost_and_simple() {
        let txn = Transaction::new(date(2024, 1, 15), "Buy with fee")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(150.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Expenses:Fees",
                Amount::new(dec!(10.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-1510.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // 10 * 150 + 10 - 1510 = 0
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    /// Test sell with cost basis and capital gains.
    #[test]
    fn test_calculate_residual_sell_with_gains() {
        let txn = Transaction::new(date(2024, 6, 15), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-10), "AAPL"))
                    .with_cost(
                        CostSpec::empty()
                            .with_number(rustledger_core::CostNumber::PerUnit {
                                value: dec!(150.00),
                            })
                            .with_currency("USD"),
                    )
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(175.00), "USD"))),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(1750.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Income:CapitalGains",
                Amount::new(dec!(-250.00), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Stock posting with cost: -10 * 150 = -1500 USD (cost takes precedence)
        // Cash: +1750 USD
        // Gains: -250 USD
        // Total: -1500 + 1750 - 250 = 0
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    /// Test multi-currency transaction with costs.
    #[test]
    fn test_calculate_residual_multi_currency_with_cost() {
        let txn = Transaction::new(date(2024, 1, 15), "Multi-currency")
            .with_synthesized_posting(
                Posting::new("Assets:Stock:US", Amount::new(dec!(10), "AAPL")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(150.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(
                Posting::new("Assets:Stock:EU", Amount::new(dec!(5), "SAP")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(100.00),
                        })
                        .with_currency("EUR"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash:USD",
                Amount::new(dec!(-1500.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash:EUR",
                Amount::new(dec!(-500.00), "EUR"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
        assert_eq!(residual.get("EUR"), Some(&dec!(0)));
    }

    /// Test that incomplete units (auto postings) are skipped.
    #[test]
    fn test_calculate_residual_skips_incomplete_units() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Cash")); // No units

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Only the complete posting is counted
        assert_eq!(residual.get("USD"), Some(&dec!(50.00)));
    }

    // =========================================================================
    // Cost currency inference tests (issue #203)
    // =========================================================================

    /// Test cost currency is inferred from other postings.
    /// This is the exact case from issue #203.
    #[test]
    fn test_calculate_residual_infers_cost_currency_from_other_posting() {
        // 2026-01-01 * "Opening balance"
        //   Assets:Vanguard:IRA:Trad:VFIFX  10 VFIFX {100}
        //   Equity:Opening-Balances      -1000 USD
        //
        // Python beancount infers the cost currency as USD from the second posting.
        let txn = Transaction::new(date(2026, 1, 1), "Opening balance")
            .with_synthesized_posting(
                Posting::new(
                    "Assets:Vanguard:IRA:Trad:VFIFX",
                    Amount::new(dec!(10), "VFIFX"),
                )
                .with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(100) }),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Equity:Opening-Balances",
                Amount::new(dec!(-1000), "USD"),
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Cost posting should contribute 10 * 100 = 1000 USD (inferred from other posting)
        // Equity posting contributes -1000 USD
        // Residual should be 0
        assert_eq!(
            residual.get("USD"),
            Some(&dec!(0)),
            "Should balance when cost currency is inferred from other posting"
        );
        // VFIFX should not appear in residuals
        assert_eq!(residual.get("VFIFX"), None);
    }

    /// Test cost currency inference with total cost.
    #[test]
    fn test_calculate_residual_infers_cost_currency_total_cost() {
        // 10 VFIFX {{1000}} with -1000 USD posting
        let txn = Transaction::new(date(2026, 1, 1), "Test")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "VFIFX")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total { value: dec!(1000) }),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-1000), "USD")));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        assert_eq!(residual.get("USD"), Some(&dec!(0)));
    }

    /// Test that explicit cost currency takes precedence over inference.
    #[test]
    fn test_calculate_residual_explicit_cost_currency_takes_precedence() {
        // If cost has explicit currency, don't infer from other postings
        let txn = Transaction::new(date(2026, 1, 1), "Test")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(100) })
                        .with_currency("EUR"), // Explicit EUR
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-1000), "USD"), // USD posting
            ));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Should use EUR (explicit) not USD (from other posting)
        assert_eq!(residual.get("EUR"), Some(&dec!(1000)));
        assert_eq!(residual.get("USD"), Some(&dec!(-1000)));
    }

    /// Test that price annotation takes precedence over other posting inference.
    #[test]
    fn test_calculate_residual_price_annotation_takes_precedence() {
        // If cost has price annotation, use that currency
        let txn = Transaction::new(date(2026, 1, 1), "Test")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL"))
                    .with_cost(
                        CostSpec::empty()
                            .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(100) }),
                    )
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(105), "EUR"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-1000), "USD")));

        let residual = calculate_residual(&txn).expect("fixture fits in Decimal");
        // Should use EUR (from price annotation) not USD (from other posting)
        assert_eq!(residual.get("EUR"), Some(&dec!(1000)));
        assert_eq!(residual.get("USD"), Some(&dec!(-1000)));
    }

    // =========================================================================
    // infer_cost_currency_from_postings tests
    // =========================================================================

    /// Test that cost spec currency is used as fallback when no simple postings exist.
    #[test]
    fn test_infer_cost_currency_from_cost_spec() {
        // Transaction with only cost-spec posting - should get currency from cost spec
        let txn = Transaction::new(date(2022, 4, 16), "Free tokens")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(100), "TOKEN")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(0) })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::auto("Income:Bonus"));

        let inferred = infer_cost_currency_from_postings(&txn);
        assert_eq!(inferred.as_deref(), Some("USD"));
    }

    /// Test that simple posting currency takes precedence over cost spec currency.
    #[test]
    fn test_infer_cost_currency_simple_takes_precedence() {
        // Transaction with both simple posting and cost spec - simple should win
        let txn = Transaction::new(date(2022, 4, 16), "Trade")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(100), "TOKEN")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(10) })
                        .with_currency("EUR"),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-1000), "USD")));

        let inferred = infer_cost_currency_from_postings(&txn);
        // Should get USD from the simple posting, not EUR from cost spec
        assert_eq!(inferred.as_deref(), Some("USD"));
    }

    /// Test that zero-cost spec currency is still used for inference.
    #[test]
    fn test_infer_cost_currency_zero_cost() {
        // Zero cost should still provide the currency
        let txn = Transaction::new(date(2022, 4, 16), "Airdrop")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(1000), "SHIB")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(0) })
                        .with_currency("JPY"),
                ),
            )
            .with_synthesized_posting(Posting::auto("Income:Airdrop"));

        let inferred = infer_cost_currency_from_postings(&txn);
        assert_eq!(inferred.as_deref(), Some("JPY"));
    }

    /// #2554: the cost/price tolerance accumulated with bare `*` and `+=`.
    /// Twenty-two postings at a price of `MAX` sum `22 x 0.05 x MAX`, and
    /// one posting under a large multiplier overflows its own product: both
    /// panicked. Each product is past `MAX`; since #2717 each is capped at
    /// beancount's `MAXIMUM_TOLERANCE`, so the sum is `22 x 0.5`.
    #[test]
    fn cost_tolerance_past_the_range_clamps_instead_of_panicking() {
        let price = |n: Decimal| PriceAnnotation {
            kind: rustledger_core::PriceKind::Unit,
            amount: Some(IncompleteAmount::Complete(Amount::new(n, "USD"))),
        };
        let at = |units: Decimal, p: Decimal| {
            Posting::new("Assets:Stock", Amount::new(units, "CORP")).with_price(price(p))
        };
        let defaults = FxHashMap::default();
        let opts = |multiplier| ToleranceOptions {
            multiplier,
            infer_from_cost: true,
            defaults: &defaults,
        };
        let usd = Currency::from("USD");

        let mut many = Transaction::new(NaiveDate::default(), "many");
        for i in 0..22 {
            let units = if i % 2 == 0 { dec!(0.1) } else { dec!(-0.1) };
            many = many.with_synthesized_posting(at(units, Decimal::MAX));
        }
        assert_eq!(
            transaction_tolerances(&many, &opts(dec!(0.5)))[&usd],
            dec!(11)
        );
    }

    /// #2685: `inferred_tolerance_default "*"` is beancount's FALLBACK, not a
    /// floor. `*:0.05` leaves a currency written to cents at 0.005 (so a
    /// 0.04 residual fails, as bean-check reports it), reaches a currency
    /// written only in integers, and loses to a named default; a currency
    /// mentioned only as a price or cost currency gets it too.
    #[test]
    fn the_wildcard_default_is_a_fallback_not_a_floor() {
        let usd = Currency::from("USD");
        let eur = Currency::from("EUR");
        let tolerances = |defaults: &[(&str, Decimal)], txn: &Transaction| {
            let defaults: FxHashMap<String, Decimal> = defaults
                .iter()
                .map(|(c, d)| ((*c).to_string(), *d))
                .collect();
            transaction_tolerances(
                txn,
                &ToleranceOptions {
                    multiplier: dec!(0.5),
                    infer_from_cost: false,
                    defaults: &defaults,
                },
            )
        };
        let txn = |a: Amount, b: Amount| {
            Transaction::new(NaiveDate::default(), "t")
                .with_synthesized_posting(Posting::new("Assets:A", a))
                .with_synthesized_posting(Posting::new("Assets:B", b))
        };
        let cents = txn(
            Amount::new(dec!(10.00), "USD"),
            Amount::new(dec!(-9.96), "USD"),
        );
        let whole = txn(Amount::new(dec!(10), "USD"), Amount::new(dec!(-10), "USD"));

        // Inferred 0.005 stands; the wildcard does not raise it.
        assert_eq!(tolerances(&[("*", dec!(0.05))], &cents)[&usd], dec!(0.005));
        // Nothing inferred: the wildcard is the tolerance.
        assert_eq!(tolerances(&[("*", dec!(0.05))], &whole)[&usd], dec!(0.05));
        // A named default floors, and beats the wildcard where nothing is inferred.
        assert_eq!(
            tolerances(&[("*", dec!(0.05)), ("USD", dec!(0.02))], &cents)[&usd],
            dec!(0.02)
        );
        assert_eq!(
            tolerances(&[("*", dec!(0.05)), ("USD", dec!(0.001))], &whole)[&usd],
            dec!(0.001)
        );
        // A named default for a currency the transaction never mentions is
        // not in the map (beancount seeds only the currencies it has seen).
        assert!(!tolerances(&[("EUR", dec!(0.02))], &cents).contains_key(&eur));

        // A currency mentioned only as a price currency gets the wildcard.
        let priced = Transaction::new(NaiveDate::default(), "p")
            .with_synthesized_posting(
                Posting::new("Assets:Eur", Amount::new(dec!(-5), "EUR")).with_price(
                    PriceAnnotation {
                        kind: rustledger_core::PriceKind::Unit,
                        amount: Some(IncompleteAmount::Complete(Amount::new(dec!(2), "USD"))),
                    },
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Stock", Amount::new(dec!(1), "GGG")));
        assert_eq!(tolerances(&[("*", dec!(0.05))], &priced)[&usd], dec!(0.05));
    }

    /// The product alone: `0.1 x 1,000,000 x 9e23` is `9e28`, past `MAX`,
    /// and capped at 0.5 (#2717) without panicking.
    #[test]
    fn one_cost_tolerance_product_past_the_range_clamps() {
        let price = |n: Decimal| PriceAnnotation {
            kind: rustledger_core::PriceKind::Unit,
            amount: Some(IncompleteAmount::Complete(Amount::new(n, "USD"))),
        };
        let defaults = FxHashMap::default();
        let opts = ToleranceOptions {
            multiplier: dec!(1000000),
            infer_from_cost: true,
            defaults: &defaults,
        };
        let one = Transaction::new(NaiveDate::default(), "one").with_synthesized_posting(
            Posting::new("Assets:Stock", Amount::new(dec!(0.1), "CORP"))
                .with_price(price(dec!(900000000000000000000000))),
        );
        assert_eq!(
            transaction_tolerances(&one, &opts)[&Currency::from("USD")],
            dec!(0.5)
        );
    }

    /// #2582: the issue's transaction. `1.00 CORP @ 1.23456789012345678901234567
    /// USD` has an exact cost tolerance of `0.005 x` the price,
    /// `0.00617283945061728394506172835`, one digit more than a `Decimal`
    /// holds. `checked_mul` rounded it UP to `...7284`, so a residual `5e-30`
    /// past the true tolerance passed. It is rounded down now.
    #[test]
    fn a_cost_tolerance_needing_a_29th_digit_rounds_down() {
        let defaults = FxHashMap::default();
        let opts = ToleranceOptions {
            multiplier: dec!(0.5),
            infer_from_cost: true,
            defaults: &defaults,
        };
        let txn = Transaction::new(NaiveDate::default(), "t")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(1.00), "CORP")).with_price(
                    PriceAnnotation::unit(Amount::new(dec!(1.23456789012345678901234567), "USD")),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-1.2283950506728395050672839416), "USD"),
            ));
        let tolerance = transaction_tolerances(&txn, &opts)[&Currency::from("USD")];
        assert_eq!(tolerance.to_string(), "0.0061728394506172839450617283");
    }

    /// #2582 review: interpolation's grid takes the tolerance rounded to
    /// NEAREST. The exact `0.005 x 0.9999999999999999999999999999` needs 31
    /// digits; floored it is `0.0049999…9`, whose doubled last digit is in the
    /// 28th place, so an auto-posting went unquantized
    /// (`-0.9999999999999999999999999999`) where main and beancount book
    /// `-1.00`. The balance check keeps the floor.
    #[test]
    fn the_interpolation_grid_rounds_a_long_tolerance_to_nearest() {
        let defaults = FxHashMap::default();
        let opts = ToleranceOptions {
            multiplier: dec!(0.5),
            infer_from_cost: true,
            defaults: &defaults,
        };
        let txn = Transaction::new(NaiveDate::default(), "t")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(1.00), "CORP")).with_price(
                    PriceAnnotation::unit(Amount::new(dec!(0.9999999999999999999999999999), "USD")),
                ),
            )
            .with_synthesized_posting(Posting::auto("Assets:Cash"));
        let usd = Currency::from("USD");
        assert_eq!(
            transaction_tolerances(&txn, &opts)[&usd].to_string(),
            "0.0049999999999999999999999999"
        );
        assert_eq!(
            interpolation_tolerances(&txn, &opts).grid.expect("rounded")[&usd].to_string(),
            "0.0050000000000000000000000000"
        );
        let booked = crate::interpolate_with_tolerances(&txn, &opts).expect("interpolates");
        let cash = booked.transaction.postings[1].amount().expect("filled");
        assert_eq!(cash.number, dec!(-1.00));
    }

    /// A transaction whose cost tolerance needs a 29th digit, priced at
    /// `price`, under `multiplier`, beside an optional `other` USD posting and
    /// an auto-posting: its floored tolerance and the cash interpolation books.
    fn floored_tolerance_case(
        multiplier: Decimal,
        price: Decimal,
        other: Option<Decimal>,
    ) -> (Decimal, Decimal) {
        let defaults = FxHashMap::default();
        let opts = ToleranceOptions {
            multiplier,
            infer_from_cost: true,
            defaults: &defaults,
        };
        let mut txn = Transaction::new(NaiveDate::default(), "t").with_synthesized_posting(
            Posting::new("Assets:Stock", Amount::new(dec!(1.00), "CORP"))
                .with_price(PriceAnnotation::unit(Amount::new(price, "USD"))),
        );
        if let Some(n) = other {
            txn = txn.with_synthesized_posting(Posting::new("Assets:Other", Amount::new(n, "USD")));
        }
        txn = txn.with_synthesized_posting(Posting::auto("Assets:Cash"));
        let tolerance = transaction_tolerances(&txn, &opts)[&Currency::from("USD")];
        let booked = crate::interpolate_with_tolerances(&txn, &opts).expect("interpolates");
        let cash = booked
            .transaction
            .postings
            .last()
            .unwrap()
            .amount()
            .unwrap()
            .number;
        (tolerance, cash)
    }

    /// #2582 review: a floored tolerance still quantizes on the grid of the
    /// nearest one. `0.005 x 0.99…9` (28 nines) floors to `0.0049999…9`,
    /// which alone quantizes nothing; the auto-posting books `-1.00`, as main
    /// and beancount book it.
    #[test]
    fn a_floored_tolerance_quantizes_on_the_nearest_grid() {
        let (tolerance, cash) =
            floored_tolerance_case(dec!(0.5), dec!(0.9999999999999999999999999999), None);
        assert_eq!(tolerance.to_string(), "0.0049999999999999999999999999");
        assert_eq!(cash, dec!(-1.00));
    }

    /// #2582 review, second round: on that grid the quantized amount can miss
    /// the floored tolerance by a unit. Under multiplier 0.25 the cash solves
    /// to `-2.0050000000000000000000000000`; cents give `-2.00`, a residual of
    /// exactly `0.005` against a tolerance of `0.0049999…9`, which the
    /// validator refuses (E3001) though no number in it was written by the
    /// author. It is left unquantized instead, and balances.
    #[test]
    fn a_quantized_amount_never_misses_the_floored_tolerance() {
        let (tolerance, cash) = floored_tolerance_case(
            dec!(0.25),
            dec!(1.9999999999999999999999999999),
            Some(dec!(0.0050000000000000000000000001)),
        );
        assert_eq!(tolerance.to_string(), "0.0049999999999999999999999999");
        let residual =
            dec!(1.9999999999999999999999999999) + dec!(0.0050000000000000000000000001) + cash;
        assert!(
            residual.abs() <= tolerance,
            "residual {residual} past {tolerance}"
        );
    }

    /// #2582 review, third round: a tolerance exact at 28 places is not
    /// floored, and quantizes nothing, as on main and in beancount.
    /// `0.01 x 3 x 0.33…3` (26 threes) is exactly `0.0099999999999999999999999999`.
    #[test]
    fn an_exact_28_place_tolerance_quantizes_nothing() {
        let (tolerance, cash) =
            floored_tolerance_case(dec!(3), dec!(0.33333333333333333333333333), None);
        assert_eq!(tolerance.to_string(), "0.0099999999999999999999999999");
        assert_eq!(cash.to_string(), "-0.3333333333333333333333333300");
    }

    /// Book `postings` (each `(account, units, commodity, price or None)`)
    /// plus an auto-posting to `Assets:Cash`, with `infer_tolerance_from_cost`
    /// at the default multiplier. Returns the balance check's USD tolerance,
    /// the cash amount booked, and the residual it leaves.
    fn book_with_cash(
        postings: &[(&str, Decimal, &str, Option<Decimal>)],
    ) -> (Decimal, Decimal, Decimal) {
        let defaults = FxHashMap::default();
        let opts = ToleranceOptions {
            multiplier: dec!(0.5),
            infer_from_cost: true,
            defaults: &defaults,
        };
        let mut txn = Transaction::new(NaiveDate::default(), "t");
        let mut weight = Decimal::ZERO;
        for &(account, units, commodity, price) in postings {
            let mut posting = Posting::new(account, Amount::new(units, commodity));
            if let Some(p) = price {
                posting = posting.with_price(PriceAnnotation::unit(Amount::new(p, "USD")));
                weight += units * p;
            } else {
                weight += units;
            }
            txn = txn.with_synthesized_posting(posting);
        }
        txn = txn.with_synthesized_posting(Posting::auto("Assets:Cash"));
        let tolerance = transaction_tolerances(&txn, &opts)[&Currency::from("USD")];
        let booked = crate::interpolate_with_tolerances(&txn, &opts).expect("interpolates");
        let cash = booked
            .transaction
            .postings
            .last()
            .unwrap()
            .amount()
            .unwrap()
            .number;
        (tolerance, cash, weight + cash)
    }

    /// #2582 review, round 4: the bound is the balance check's tolerance
    /// itself, not one guessed from the grid's scale. Here the nearest
    /// tolerance is `50` at scale 27 (the parser re-rounds past the
    /// mantissa), a whole unit at that scale above the floor; quantizing the
    /// cash to hundreds missed the floor by that unit, an E3001.
    #[test]
    fn the_bound_is_the_floored_tolerance_whatever_its_scale() {
        let (tolerance, _, residual) = book_with_cash(&[
            (
                "Assets:Stock",
                dec!(1.00),
                "CORP",
                Some(dec!(9999.999999999999999999999999)),
            ),
            (
                "Assets:Stock",
                dec!(1.00),
                "XYZ",
                Some(dec!(0.0000000000000000000000009995)),
            ),
            ("Assets:Other", dec!(50), "USD", None),
        ]);
        assert!(
            residual.abs() <= tolerance,
            "residual {residual} past {tolerance}"
        );
    }

    /// #2582 review, round 4: a tolerance exact at 28 places quantizes as on
    /// main and in beancount, half-grid residual included: `0.1 x 0.5 x 0.1`
    /// is exactly `0.005` at scale 28, and the cash books `-0.10`.
    #[test]
    fn an_exact_28_place_tolerance_quantizes_as_before() {
        let (_, cash, _) = book_with_cash(&[
            (
                "Assets:Stock",
                dec!(1.0),
                "CORP",
                Some(dec!(0.1000000000000000000000000000)),
            ),
            ("Assets:Other", dec!(0.005), "USD", None),
        ]);
        assert_eq!(cash, dec!(-0.10));
    }

    /// The units tolerance `quantum x tolerance_multiplier` rounds down too:
    /// with a multiplier written to 28 places, `0.01 x` it needs 30, and a
    /// bare `*` rounded `...5` up (#2582).
    #[test]
    fn a_units_tolerance_needing_more_digits_rounds_down() {
        let defaults = FxHashMap::default();
        let opts = ToleranceOptions {
            multiplier: dec!(0.5555555555555555555555555555),
            infer_from_cost: false,
            defaults: &defaults,
        };
        let txn = Transaction::new(NaiveDate::default(), "t")
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(1.00), "USD")))
            .with_synthesized_posting(Posting::auto("Equity:Opening"));
        let tolerance = transaction_tolerances(&txn, &opts)[&Currency::from("USD")];
        // Exact: 0.005555555555555555555555555555.
        assert_eq!(tolerance.to_string(), "0.0055555555555555555555555555");
    }

    /// Each cost shape contributes what beancount's `infer_tolerances` gives
    /// its `Cost` or `CostSpec`, capped at `MAXIMUM_TOLERANCE` (#2717).
    #[test]
    fn a_cost_contribution_is_beancounts_capped_minimum() {
        use rustledger_core::{BookedCost, CostNumber};
        // Units written to tenths: 0.1 x 0.5 = 0.05.
        let contribution = |number: Option<CostNumber>| {
            cost_contribution(dec!(0.1), dec!(0.5), number.as_ref()).value(ToleranceRounding::Down)
        };
        let per_unit = |value| Some(CostNumber::PerUnit { value });
        assert_eq!(contribution(per_unit(dec!(2))), dec!(0.1));
        assert_eq!(contribution(per_unit(dec!(100000))), dec!(0.5));
        // Past `Decimal`'s range, and still the cap, exactly.
        let huge = cost_contribution(dec!(0.1), dec!(0.5), per_unit(Decimal::MAX).as_ref());
        assert!(
            matches!(huge, ToleranceSum::Fast(v) if v == dec!(0.5)),
            "{huge:?}"
        );
        // A booked total cost: its per-unit number, a `Cost`'s.
        let booked = BookedCost::new(dec!(200), dec!(300), dec!(1.5));
        assert_eq!(
            contribution(Some(CostNumber::PerUnitFromTotal(booked))),
            dec!(0.5)
        );
        // `{{T}}` as written is beancount's `number_per = 0`, `number_total = T`.
        assert_eq!(
            contribution(Some(CostNumber::Total { value: dec!(300) })),
            dec!(0)
        );
        // `{a # b}`: the minimum; an omitted side (parsed as zero) is skipped.
        let compound = |per_unit, total| Some(CostNumber::Compound { per_unit, total });
        assert_eq!(contribution(compound(dec!(2), dec!(3))), dec!(0.1));
        assert_eq!(contribution(compound(dec!(0), dec!(3))), dec!(0.15));
        assert_eq!(contribution(compound(dec!(3), dec!(0))), dec!(0.15));
        // `{0 # 0}`: both sides count as omitted, so this is the `{USD}`
        // case — the cap, where beancount gives 0 (the deliberate
        // divergence above, taken twice).
        assert_eq!(contribution(compound(dec!(0), dec!(0))), dec!(0.5));
        // `{USD}`: no number at all, so the cap itself.
        assert_eq!(contribution(None), dec!(0.5));
        // A negative cost is not raised to anything (beancount's `min`).
        assert_eq!(contribution(per_unit(dec!(-100))), dec!(-5));
    }

    /// A price contributes its per-unit price, capped; `@@` is divided by the
    /// units first, as beancount's parser divides it.
    #[test]
    fn a_price_contribution_is_per_unit_and_capped() {
        use rustledger_core::PriceKind;
        let contribution = |kind, number, units| {
            price_contribution(dec!(0.1), dec!(0.5), kind, number, units)
                .value(ToleranceRounding::Down)
        };
        assert_eq!(contribution(PriceKind::Unit, dec!(2), dec!(1.5)), dec!(0.1));
        assert_eq!(
            contribution(PriceKind::Unit, dec!(20), dec!(1.5)),
            dec!(0.5)
        );
        assert_eq!(
            contribution(PriceKind::Total, dec!(3), dec!(-1.5)),
            dec!(0.1)
        );
        assert_eq!(
            contribution(PriceKind::Total, dec!(300), dec!(1.5)),
            dec!(0.5)
        );
        assert_eq!(contribution(PriceKind::Total, dec!(3), dec!(0.0)), dec!(0));
        // A quotient with no `Decimal` (too small), divided exactly instead.
        let tiny = contribution(
            PriceKind::Total,
            dec!(0.0000000000000000000000000001),
            dec!(1000.0),
        );
        assert_eq!(tiny, Decimal::ZERO);
        // Too large: the cap.
        assert_eq!(
            contribution(PriceKind::Total, Decimal::MAX, dec!(0.0000000001)),
            dec!(0.5)
        );
    }

    /// The cap is on each contribution, not on the currency's sum.
    #[test]
    fn capped_contributions_sum_per_currency() {
        let defaults = FxHashMap::default();
        let opts = ToleranceOptions {
            multiplier: dec!(0.5),
            infer_from_cost: true,
            defaults: &defaults,
        };
        let at_cost = |account: &str, currency: &str| {
            Posting::new(account, Amount::new(dec!(1.0), currency)).with_cost(
                CostSpec::empty()
                    .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(100) })
                    .with_currency("USD"),
            )
        };
        let txn = Transaction::new(NaiveDate::default(), "t")
            .with_synthesized_posting(at_cost("Assets:A", "X"))
            .with_synthesized_posting(at_cost("Assets:B", "Y"))
            .with_synthesized_posting(
                Posting::new("Assets:C", Amount::new(dec!(1.0), "Z"))
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(100), "USD"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-300), "USD")));
        assert_eq!(
            transaction_tolerances(&txn, &opts)[&Currency::from("USD")],
            dec!(1.5)
        );
    }

    /// A sum that leaves the range and comes back is exact, not clamped:
    /// `MAX + MAX - MAX` is `MAX`, and `MAX + MAX - MAX - 1` is `MAX - 1`.
    #[test]
    fn tolerance_sum_recovers_an_in_range_total_exactly() {
        let mut sum = ToleranceSum::default();
        sum.add_product(Decimal::MAX, Decimal::ONE, Decimal::ONE);
        sum.add_product(Decimal::MAX, Decimal::ONE, Decimal::ONE);
        sum.add_product(Decimal::MAX, Decimal::ONE, Decimal::NEGATIVE_ONE);
        sum.add_product(Decimal::ONE, Decimal::ONE, Decimal::NEGATIVE_ONE);
        assert_eq!(
            sum.value(ToleranceRounding::Down),
            Decimal::MAX - Decimal::ONE
        );

        let mut negative = ToleranceSum::default();
        negative.add_product(Decimal::MAX, Decimal::ONE, Decimal::NEGATIVE_ONE);
        negative.add_product(Decimal::MAX, Decimal::ONE, Decimal::NEGATIVE_ONE);
        assert_eq!(negative.value(ToleranceRounding::Down), -Decimal::MAX);
    }

    /// The tolerance a `ToleranceSum` hands out is never LOOSER than the exact
    /// sum it stands for (#2554, robcohen's decision on the cap). The balance
    /// check is `|residual| <= tolerance`, so a value at or below the exact
    /// sum can only turn a pass into a failure, never a failure into a pass --
    /// against booking's `Decimal` residuals and the validator's exact
    /// `BigDecimal` one alike.
    ///
    /// Two ways out of the exact sum: the cap at `±MAX`, and parsing an
    /// in-range sum back into a `Decimal`, which ROUNDS to nearest. The second
    /// rounded `MAX - 0.4` up to `MAX`, a tolerance 0.4 wider than the true
    /// one (independent review of #2554).
    #[test]
    fn a_tolerance_is_never_looser_than_its_exact_sum() {
        let big = |d: Decimal| rustledger_core::to_bigdecimal(d);
        let max = Decimal::MAX;
        let tenth = dec!(0.1);
        // (tolerance, rate) contributions, each run through the sum.
        let cases: Vec<Vec<(Decimal, Decimal)>> = vec![
            // Past the range: capped at MAX.
            vec![(max, Decimal::ONE), (max, Decimal::ONE)],
            vec![(tenth, max); 11],
            // Past the range and back in, landing on a sum with more digits
            // than a `Decimal` holds, rounding UP and rounding down.
            vec![
                (max, Decimal::ONE),
                (max, Decimal::ONE),
                (max, Decimal::NEGATIVE_ONE),
                (dec!(0.4), Decimal::NEGATIVE_ONE),
            ],
            vec![
                (max, Decimal::ONE),
                (max, Decimal::ONE),
                (max, Decimal::NEGATIVE_ONE),
                (dec!(0.6), Decimal::NEGATIVE_ONE),
            ],
            // Back in range with a long fraction.
            vec![
                (max, Decimal::ONE),
                (max, Decimal::ONE),
                (max, Decimal::NEGATIVE_ONE),
                (max, Decimal::NEGATIVE_ONE),
                (dec!(1.0000000000000000000000000001), dec!(0.7)),
                (dec!(0.0000000000000000000000000001), dec!(0.5)),
            ],
            // A negative sum: no residual passes it, capped or not.
            vec![(max, Decimal::NEGATIVE_ONE), (max, Decimal::NEGATIVE_ONE)],
            vec![
                (max, Decimal::ONE),
                (max, Decimal::NEGATIVE_ONE),
                (max, Decimal::NEGATIVE_ONE),
                (dec!(0.4), Decimal::ONE),
            ],
            // Ordinary sums stay exact.
            vec![(dec!(0.005), dec!(101.25)), (dec!(0.05), dec!(3))],
            // In range, but the product needs a 29th digit: `checked_mul`
            // rounded it UP, a unit in the 28th place past the exact
            // `0.00617283945061728394506172835` (#2582).
            vec![(dec!(0.005), dec!(1.23456789012345678901234567))],
            // And the sum: two products exact alone, their sum rounded up.
            vec![
                (dec!(1), dec!(4.0000000000000000000000000007)),
                (dec!(1), dec!(4)),
            ],
        ];
        for contributions in cases {
            let mut sum = ToleranceSum::default();
            let mut exact = BigDecimal::from(0);
            for &(tolerance, rate) in &contributions {
                sum.add_product(tolerance, Decimal::ONE, rate);
                exact += big(tolerance) * big(rate);
            }
            let value = sum.value(ToleranceRounding::Down);
            // A negative sum is capped at `-MAX`, above it, but every negative
            // tolerance fails every residual alike: it only has to stay
            // negative.
            assert!(
                big(value) <= exact
                    || (exact.sign() == bigdecimal::num_bigint::Sign::Minus
                        && value < Decimal::ZERO),
                "{contributions:?}: tolerance {value} is looser than the exact {exact}"
            );
            // The balance check never passes where the exact tolerance fails:
            // probe residuals at, around and past both bounds.
            let ulp = BigDecimal::new(1.into(), 40);
            for residual in [
                BigDecimal::from(0),
                big(value),
                big(value) + &ulp,
                exact.clone(),
                exact.clone() + &ulp,
                big(max),
                big(max) + &ulp,
                big(max) * BigDecimal::from(2),
            ] {
                if residual.abs() <= big(value) {
                    assert!(
                        residual.abs() <= exact,
                        "{contributions:?}: residual {residual} passes {value} but not {exact}"
                    );
                }
            }
            // Against any `Decimal` residual (all a booked residual can be),
            // a positive tolerance at or past `MAX` answers as the true one.
            if exact >= big(max) {
                assert_eq!(value, max, "{contributions:?}");
            }
        }
    }
}
