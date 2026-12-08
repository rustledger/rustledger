//! Booking method implementations for Inventory.
//!
//! This module contains the implementation of all booking methods (STRICT,
//! `STRICT_WITH_SIZE`, FIFO, LIFO, HIFO, AVERAGE, NONE) used to reduce positions
//! from an inventory.

use jiff::civil::Date as NaiveDate;
use rust_decimal::Decimal;
use rust_decimal::prelude::Signed;

use smallvec::{SmallVec, smallvec};

use super::{
    BookingError, BookingMethod, BookingResult, Inventory, LotOrder, MatchedLots, OverflowError,
    check_average_spec_date_or_label,
};
use crate::fast_paths::FastPath;
use crate::{Amount, Cost, CostSpec, Currency, Position};

/// Which lots ordered selection may draw from.
///
/// A reduction written with a cost spec, even `{}`, sells only lots held at
/// cost: a cost-less position has no basis to sell it at (#2396). NONE booking
/// is the exception. It performs no lot matching at all and drains whatever
/// the account holds, cost-less positions included, so it asks for `Any`
/// rather than reaching them through `{}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LotScope {
    /// Only lots held at cost, matched by the spec: every booking method.
    CostHeld,
    /// Cost-less positions too: NONE's drain.
    Any,
}

/// How a reduction is narrowed beyond what its spec matches.
///
/// [`Among::ALL`] for every ordinary reduction, [`Among::costs`] for a
/// total-only one under `use_total_cost_lot_matching`
/// ([`Inventory::reduce_among`]), and [`Among::BOOKED`] for the realization of
/// a posting booking has already resolved ([`Inventory::reduce_booked`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Among<'a> {
    /// The per-unit costs the lots must be at, when narrowed.
    costs: Option<&'a [Decimal]>,
    /// The reduction realizes a booked posting, whose cost names the lot it
    /// was booked from ([`Self::narrowed_to_unlabeled`]).
    booked: bool,
    /// Only lots without a label.
    unlabeled: bool,
}

impl<'a> Among<'a> {
    /// Not narrowed: every lot the spec matches.
    pub(super) const ALL: Self = Self {
        costs: None,
        booked: false,
        unlabeled: false,
    };

    /// The realization of a booked posting; see [`Inventory::reduce_booked`].
    pub(super) const BOOKED: Self = Self {
        costs: None,
        booked: true,
        unlabeled: false,
    };

    /// Narrowed to the lots at one of `costs` per unit.
    pub(super) const fn costs(costs: &'a [Decimal]) -> Self {
        Self {
            costs: Some(costs),
            booked: false,
            unlabeled: false,
        }
    }

    /// For a booked reduction the STRICT methods would refuse as ambiguous:
    /// the narrowing to the lot its spec was booked from.
    ///
    /// Booking writes a reduction's cost from the lot it drew on, label
    /// included, so a booked spec without a label was booked from an
    /// UNLABELED lot. But a spec's missing label matches any label, so
    /// replayed, it matched a labelled lot at the same cost and date as well,
    /// and STRICT refused the very lots booking had just drained under the
    /// total-match exception. Beancount keys a position by its whole cost,
    /// label included, so each of its booked postings names exactly one
    /// position.
    ///
    /// `None` when there is nothing to narrow: not a booked reduction, a spec
    /// with a label (which already says which lots it means), or `matching`
    /// holding no unlabeled lot, or nothing else.
    fn narrowed_to_unlabeled(
        self,
        inv: &Inventory,
        spec: &CostSpec,
        matching: &[usize],
    ) -> Option<Self> {
        if !self.booked || spec.label.is_some() {
            return None;
        }
        let unlabeled = matching
            .iter()
            .filter(|&&i| {
                inv.positions[i]
                    .cost
                    .as_ref()
                    .is_some_and(|c| c.label.is_none())
            })
            .count();
        (unlabeled > 0 && unlabeled < matching.len()).then_some(Self {
            costs: self.costs,
            booked: false,
            unlabeled: true,
        })
    }
}

/// Whether lot `p` is among the lots a reduction is narrowed to; always, when
/// it is not narrowed.
fn cost_among(p: &Position, among: Among<'_>) -> bool {
    among.costs.is_none_or(|costs| {
        p.cost
            .as_ref()
            .is_some_and(|cost| costs.contains(&cost.number))
    }) && (!among.unlabeled || p.cost.as_ref().is_some_and(|c| c.label.is_none()))
}

/// Sum a pool's units, and say whether `checked_add` had to round to do it.
///
/// Every AVERAGE caller needs the pool total, and `weighted_average_cost` also
/// needs to know whether that total is exact: dividing by a total that has
/// already rounded is one rounding too many (#2363). An exact addition keeps the
/// wider of its two scales, so a narrower result means the sum was reduced to
/// fit. Measured here, in the one fold, so no caller walks the pool twice and
/// all three callers agree on what "the total" is -- they used to compute it
/// two different ways, one of them with `Decimal`'s panicking `Sum`.
///
/// `None` means the sum left `Decimal`'s range.
fn pool_units<'a>(positions: impl IntoIterator<Item = &'a Position>) -> Option<(Decimal, bool)> {
    fold_noting_rounding(positions.into_iter().map(|p| p.units.number))
}

/// Sum `values` with `checked_add`, and say whether any step had to round.
///
/// The fold behind [`pool_units`]: `None` past `Decimal`'s range, else the sum
/// and `true` when every step kept the wider of its two scales. `false` is
/// conservative -- `rust_decimal`'s zero shortcut narrows the scale on an
/// exact step too -- so a caller treats it as "confirm exactly", not "wrong".
fn fold_noting_rounding(values: impl IntoIterator<Item = Decimal>) -> Option<(Decimal, bool)> {
    values
        .into_iter()
        .try_fold((Decimal::ZERO, true), |(acc, exact), v| {
            let widest = acc.scale().max(v.scale());
            let next = acc.checked_add(v)?;
            Some((next, exact && next.scale() == widest))
        })
}

/// Whether `values` sum to `target` EXACTLY, however many digits the sum needs.
///
/// STRICT's total-match exception compares "the units every matching lot
/// holds" against "the units sold". `Decimal`'s `Sum` PANICS past the range,
/// and short of it a sum needing more than the mantissa ROUNDS: lots of `0.48`
/// and `Decimal::MAX` summed to exactly `MAX`, so selling `MAX` read as a total
/// match and drained both lots -- `0.48` more than the posting sold -- where
/// the honest answer is an ambiguous match (#2554). The fold settles ordinary
/// sums; anything it could not prove exact is recounted in `BigDecimal`.
fn sums_exactly_to<I>(values: I, target: Decimal) -> bool
where
    I: Iterator<Item = Decimal> + Clone,
{
    match fold_noting_rounding(values.clone()) {
        Some((sum, true)) => sum == target,
        _ => {
            values
                .map(crate::to_bigdecimal)
                .sum::<bigdecimal::BigDecimal>()
                == crate::to_bigdecimal(target)
        }
    }
}

/// Weighted-average cost of `positions` over `total_units`:
/// `Σ units × cost / total_units`, taken over the positions that carry a cost.
///
/// Returns `(avg_cost_per_unit, cost_currency)`, `None` if no position has a
/// cost, or `Err(CurrencyMismatch)` if their costs are in different currencies.
///
/// Correctly rounded, through two tiers — the shape the balance validator uses
/// for an over-precise residual (#1240):
///
/// 1. **Fast**: the sum of products, divided. Taken only while every product is
///    EXACT, which an exact product tells by keeping the sum of its factors'
///    scales (`rust_decimal` does not normalize). That is every ordinary pool,
///    and its result is unchanged to the last digit.
/// 2. **Exact**: the same expression in `BigDecimal`, rounded once into a
///    `Decimal`.
///
/// # Why the escalation, and why not a cheaper trick
///
/// `checked_mul` does not FAIL when a product needs more than 28 decimal places
/// — it rounds, and a small enough product rounds to ZERO. Two lots of `1e-11`
/// units at `1e-18` and `3e-18` summed to `0`, so the pool booked at a zero
/// average cost where it is `2e-18`: a zero cost basis on a real holding, every
/// later sale of it reading as pure gain (#2351). Short of zero, a sum that
/// keeps one or two digits is wrong in proportion (#2353).
///
/// Three `Decimal`-only alternatives were measured against an exact reference
/// over ~257k pools spanning the whole range and ~300k pools of comparable
/// small lots, counting results more than 100 units in the last place from
/// correct:
///
/// | | comparable small lots | whole range |
/// |---|---|---|
/// | products, divided (what this replaces) | 28,146 | 8,894 |
/// | ratio form when a product vanished, if the ratios are well-conditioned | 215 | 8,348 |
/// | incremental weighted mean (`avg += (c - avg) * u/Σu`) | 0 | 123,365 |
/// | this: exact escalation | 0 | 0 |
///
/// Every `Decimal`-only form wins one population and loses the other, because
/// `rust_decimal` keeps 28 decimal PLACES, not 28 significant digits: a small
/// product loses digits to the floor, and a small ratio loses them just the
/// same. Only exact arithmetic is right on both, which is why this takes the
/// dependency `rustledger-core` had avoided. Nothing new enters the workspace —
/// `bigdecimal` is already here for #1240 — and the cost lands on a
/// `rustledger-parser`-only consumer, which gains four crates on 65.
fn weighted_average_cost(
    positions: &[&Position],
    total_units: Decimal,
    total_units_exact: bool,
) -> Result<Option<(Decimal, Currency)>, BookingError> {
    if crate::fast_paths::plain(FastPath::Average) {
        return weighted_average_cost_with(positions, total_units, total_units_exact, true);
    }
    weighted_average_cost_switched(positions, total_units, total_units_exact)
}

/// [`weighted_average_cost`] with the AVERAGE fast paths off
/// ([`FastPath::Average`]): the `Decimal` tier always runs. Under verify mode,
/// both, held to the same answer.
#[cold]
#[inline(never)]
fn weighted_average_cost_switched(
    positions: &[&Position],
    total_units: Decimal,
    total_units_exact: bool,
) -> Result<Option<(Decimal, Currency)>, BookingError> {
    let canonical = weighted_average_cost_with(positions, total_units, total_units_exact, false);
    if !crate::fast_paths::on(FastPath::Average) {
        return canonical;
    }
    let fast = weighted_average_cost_with(positions, total_units, total_units_exact, true);
    crate::verify_assert_eq!(
        FastPath::Average,
        format!("{fast:?}"),
        format!("{canonical:?}"),
        "the weighted average cost with the Decimal tier skipped (provably_escalates) \
         differs from the tier run, for a pool of {} lots",
        positions.len()
    );
    fast
}

/// [`weighted_average_cost`], with the `Decimal` tier's skip
/// ([`provably_escalates`]) on or off: off only in the test holding the two
/// together.
fn weighted_average_cost_with(
    positions: &[&Position],
    total_units: Decimal,
    total_units_exact: bool,
    allow_skip: bool,
) -> Result<Option<(Decimal, Currency)>, BookingError> {
    let mut currency: Option<Currency> = None;
    let mut sum = Decimal::ZERO;
    // The DENOMINATOR can round as well: the caller builds `total_units` with
    // `checked_add`, which reduces the scale to fit rather than failing, so a
    // pool mixing 7.65e-13 with 7.9e13 hands us a total that is already off.
    // The fast path's precondition is that the division is the only rounding,
    // and a rounded divisor breaks it. The caller measures that while it sums,
    // so the pool is not walked a second time for it (#2363).
    //
    // Honest about its reach: no pool has been found where THIS check alone
    // changes the answer. Of 300,000 random pools, 1,857 would reach the fast
    // path with an inexact denominator, and the two whose answer moved under an
    // exact-rational model turned out to hold an inexact product in `Decimal`
    // as well, so they escalate either way -- a tiny unit is what makes the
    // total round, and a tiny unit times a cost tends to underflow. It stays
    // because the precondition is either checked or it is not.
    let mut all_exact = total_units_exact;
    // When the loop below can only end in escalation, skip it: see
    // `provably_escalates`. Its result, or its error, is what the loop's
    // would have been.
    let skipped = match provably_escalates(positions).filter(|_| allow_skip) {
        Some(Ok(first)) => {
            currency = Some(first);
            all_exact = false;
            true
        }
        Some(Err(mismatch)) => return Err(mismatch),
        None => false,
    };
    for pos in positions.iter().filter(|_| !skipped) {
        let Some(cost) = &pos.cost else { continue };
        match &currency {
            Some(cc) if *cc != cost.currency => {
                return Err(BookingError::CurrencyMismatch {
                    expected: cc.clone(),
                    got: cost.currency.clone(),
                });
            }
            Some(_) => {}
            None => currency = Some(cost.currency.clone()),
        }
        let overflow = || {
            BookingError::Overflow(OverflowError {
                currency: cost.currency.clone(),
            })
        };
        // Checked: the product needs the sum of its operands' digits, so it can
        // leave range well below the ceiling (#1863).
        let product = pos
            .units
            .number
            .checked_mul(cost.number)
            .ok_or_else(overflow)?;
        all_exact &= product.scale() == pos.units.number.scale() + cost.number.scale();
        // The SUM can round too, even when every product is exact: adding
        // products of large magnitude overflows the 96-bit mantissa and
        // `checked_add` reduces the scale to fit rather than failing. An exact
        // addition keeps the larger of the two scales, so a smaller one is the
        // tell — the same shape as the product check above. Missing this left
        // the fast path on an inexact sum, two units in the last place from
        // correct.
        let widest = sum.scale().max(product.scale());
        sum = sum.checked_add(product).ok_or_else(overflow)?;
        all_exact &= sum.scale() == widest;
    }
    let Some(currency) = currency else {
        return Ok(None);
    };
    let overflow = || {
        BookingError::Overflow(OverflowError {
            currency: currency.clone(),
        })
    };
    // Zero units leave the average undefined, and `BigDecimal` division by zero
    // PANICS where `checked_div` reports, so this stays on the checked path.
    if total_units.is_zero() {
        return Err(overflow());
    }
    if all_exact {
        // Every product exact, so the division is the only rounding.
        return Ok(Some((
            sum.checked_div(total_units).ok_or_else(overflow)?,
            currency,
        )));
    }
    // Divide by the denominator summed EXACTLY, not by the `total_units` the
    // caller already rounded. Dividing an exact numerator by a rounded
    // denominator is still one rounding too many: on the #2363 pool it lands 2
    // units in the last place below the correctly-rounded average, and the
    // exact total is not representable at all (39 significant digits), so it
    // cannot be recovered from the argument.
    // When the caller's total was exact it IS the exact denominator, and one
    // conversion suffices; re-summing every position in `BigDecimal` cost 1.5%
    // of `check` on an AVERAGE-heavy 18-decimal ledger, where every reduction
    // escalates, to learn nothing new. Only a total that rounded is rebuilt.
    let exact_total = if total_units_exact {
        crate::to_bigdecimal(total_units)
    } else {
        positions
            .iter()
            .map(|p| crate::to_bigdecimal(p.units.number))
            .sum::<bigdecimal::BigDecimal>()
    };
    // `BigDecimal` division by zero panics where `checked_div` reports. The
    // argument being non-zero does not settle this: it is the ROUNDED sum, so
    // the exact one is checked on its own.
    if bigdecimal::num_traits::Zero::is_zero(&exact_total) {
        return Err(overflow());
    }
    let terms = || {
        positions
            .iter()
            .filter_map(|p| p.cost.as_ref().map(|c| (p.units.number, c.number)))
    };
    let in_big = || {
        terms()
            .map(|(units, cost)| crate::to_bigdecimal(units) * crate::to_bigdecimal(cost))
            .sum::<bigdecimal::BigDecimal>()
    };
    // The `i128` numerator is an AVERAGE fast path (`FastPath::Average`):
    // off, the `BigDecimal` sum; under verify mode, both, the same digits at
    // the same scale.
    let numerator = if crate::fast_paths::plain(FastPath::Average) {
        average_numerator_i128(terms()).unwrap_or_else(in_big)
    } else if !crate::fast_paths::on(FastPath::Average) {
        in_big()
    } else {
        let canonical = in_big();
        if let Some(fast) = average_numerator_i128(terms()) {
            crate::verify_assert_eq!(
                FastPath::Average,
                fast.as_bigint_and_scale(),
                canonical.as_bigint_and_scale(),
                "the average's numerator built in i128 differs from the BigDecimal sum"
            );
        }
        canonical
    };
    // `numerator / exact_total` rounded into a `Decimal` through its plain
    // string, as before, without the 100-digit division (see
    // `quotient_to_decimal`). The parse rounds to what a `Decimal` can hold
    // and fails when the magnitude cannot fit at all, which is the overflow
    // the checked path would have reported.
    let rounded =
        crate::decimal::quotient_to_decimal(&numerator, &exact_total).ok_or_else(overflow)?;
    Ok(Some((rounded, currency)))
}

/// Whether `weighted_average_cost`'s `Decimal` tier is certain to escalate, in
/// which case it is skipped: `Some(Ok(cost currency))`, or `Some(Err(..))`
/// with the currency mismatch the tier would have reported first. `None`
/// when that cannot be shown cheaply, and the tier runs as written.
///
/// The tier multiplies and sums in `Decimal`, checked, and escalates unless
/// every product kept the sum of its factors' scales. A product can keep that
/// scale only if `units.mantissa × cost.mantissa` fits a `Decimal`'s 96 bits
/// at a scale of at most 28; one that does not shows the tier will escalate.
/// The tier can also fail, on an overflowing product or partial sum, so the
/// skip also needs a bound showing it cannot: the integer parts of the
/// products, each rounded up, summed, under 2^95 (half of `Decimal::MAX`).
/// With both shown, the tier's only possible outcomes are escalation and the
/// first currency mismatch, which are this function's two answers.
///
/// Worth it because it is the common case on an AVERAGE account: past the
/// first sale the pool's remainder carries a 28-place average cost, and
/// `rust_decimal`'s products of those take its slow rescaling path, only for
/// the result to be discarded by the escalation.
fn provably_escalates(positions: &[&Position]) -> Option<Result<Currency, BookingError>> {
    const HALF_DECIMAL_MAX: u128 = 1 << 95;
    let mut currency: Option<&Currency> = None;
    let mut mismatch: Option<&Currency> = None;
    let mut inexact = false;
    let mut bound: u128 = 0;
    for pos in positions {
        let Some(cost) = &pos.cost else { continue };
        match currency {
            Some(cc) if *cc != cost.currency => {
                mismatch = mismatch.or(Some(&cost.currency));
            }
            Some(_) => {}
            None => currency = Some(&cost.currency),
        }
        let scale = pos.units.number.scale() + cost.number.scale();
        let magnitude = pos
            .units
            .number
            .mantissa()
            .checked_mul(cost.number.mantissa())?
            .unsigned_abs();
        inexact |= scale > 28 || magnitude >= 1 << 96;
        let integer_part = 10u128.checked_pow(scale).map_or(0, |unit| magnitude / unit);
        bound = bound.checked_add(integer_part + 1)?;
    }
    if !inexact || bound >= HALF_DECIMAL_MAX {
        return None;
    }
    let currency = currency?;
    Some(match mismatch {
        Some(got) => Err(BookingError::CurrencyMismatch {
            expected: currency.clone(),
            got: got.clone(),
        }),
        None => Ok(currency.clone()),
    })
}

/// `Σ units × cost` over `terms` as `BigDecimal`'s `*` and `Sum` build it
/// (the same digits and the same scale), in `i128`; `None` when that cannot
/// be done exactly, and the caller builds it in `BigDecimal` instead.
///
/// `BigDecimal`'s product is `units.mantissa × cost.mantissa` at the sum of
/// the scales, and its sum aligns every term to the largest scale (zeros
/// included) without trimming. So this is that, checked. Two exceptions hand
/// back `None`: an overflow of `i128`, and a factor whose value is exactly 1,
/// because `*` returns the OTHER factor unchanged then, skipping the scale
/// addition (`1.00 × 2.5` is `2.5`, not `2.500`).
///
/// It matters because the average escalates on every sale from a pool whose
/// remainder carries a long average cost, and building this in `BigDecimal`
/// (two conversions, a product and an aligned add per lot, each allocating)
/// was most of what the escalation cost once the division stopped dominating.
/// `average_numerator_i128_matches_bigdecimal` holds the two together.
fn average_numerator_i128(
    terms: impl Iterator<Item = (Decimal, Decimal)>,
) -> Option<bigdecimal::BigDecimal> {
    let is_one = |d: Decimal| u128::try_from(d.mantissa()).ok() == 10u128.checked_pow(d.scale());
    let mut products: SmallVec<[(i128, u32); 4]> = SmallVec::new();
    let mut scale = 0u32;
    for (units, cost) in terms {
        if is_one(units) || is_one(cost) {
            return None;
        }
        let product = units.mantissa().checked_mul(cost.mantissa())?;
        let product_scale = units.scale() + cost.scale();
        scale = scale.max(product_scale);
        products.push((product, product_scale));
    }
    let mut sum: i128 = 0;
    for (product, product_scale) in products {
        let aligned = product.checked_mul(10i128.checked_pow(scale - product_scale)?)?;
        sum = sum.checked_add(aligned)?;
    }
    Some(bigdecimal::BigDecimal::new(
        bigdecimal::num_bigint::BigInt::from(sum),
        i64::from(scale),
    ))
}

/// A reduction computed from `&Inventory` but not yet applied.
///
/// The two variants mirror the two commit shapes the booking methods already
/// had: the single-lot path maintains its caches incrementally, the multi-lot
/// path rewrites lots and then rebuilds. Keeping them distinct means
/// splitting preview from commit costs the commit path nothing.
pub(super) enum ReductionPlan {
    /// One lot reduced to `new_units`.
    FromLot {
        /// Index of the lot in `positions`.
        idx: usize,
        /// What that lot's units number becomes.
        new_units: Decimal,
    },
    /// `(index, new units number)` pairs, applied in order.
    Updates(SmallVec<[(usize, Decimal); 1]>),
}

/// Whether `p` is in the pool an AVERAGE reduction of `units` draws from.
///
/// The pool is the SIDE being reduced: the lots whose sign is opposite the
/// reduction's, as every other method matches (`plan_merge` says so for
/// `{*}`). It used to be every lot of the currency, so on an account holding
/// both a long and a short, a sale from the long side averaged the short into
/// its basis, and the short vanished into the merged remainder (#2393). The
/// other side is not touched.
///
/// And only lots held at cost (#2396). A cost-less position has no basis:
/// counted into `total_units` but not the numerator, it pulled the average
/// down as if it cost nothing (10 at 100 plus 10 cost-less units booked a sale
/// at 50), and the pooled remainder then gave those units a cost they never
/// had. They stay out, untouched.
fn on_average_reduced_side(p: &Position, units: &Amount) -> bool {
    p.units.currency == units.currency
        && p.cost.is_some()
        && !p.is_empty()
        && p.units.number.is_sign_positive() != units.number.is_sign_positive()
}

/// What an AVERAGE reduction does to the inventory, computed without doing it
/// ([`Inventory::plan_average`]): the pool's lots go, and this comes back.
pub(super) struct AveragePlan {
    /// The pool's remainder, one lot at the average cost, with the exact total
    /// it keeps; `None` when the sale empties the pool.
    remainder: Option<(Position, Option<Decimal>)>,
}

/// What a `{*}` merge would do, computed without doing it.
///
/// The plan half of [`Inventory::reduce_merge`]; see [`Inventory::plan_merge`].
struct MergePlan {
    /// Slots that merge into the pool.
    matching_indices: std::collections::HashSet<usize>,
    /// Units held across those slots.
    total_units: Decimal,
    /// Whether `total_units` is exact (see [`pool_units`]).
    total_units_exact: bool,
    /// The pool's per-unit cost, or `None` when the lots carry no cost.
    pool: Option<Amount>,
    /// What the pool's lots cost in total, for a sale that takes all of it
    /// (see [`Inventory::pool_total`]).
    total_cost: Option<Decimal>,
}

/// `basis` rounded so that `total` less it, and less any further such
/// basis, stays exactly representable (#2425).
///
/// A partial sale of a lot or pool with an exact total is booked at
/// `take × per-unit`, which `Decimal` gives to 28 significant digits: 25 or
/// more decimals for a per-unit cost of a few dollars. Subtracted from a
/// total with integer digits of its own, the remainder needs more digits than
/// `Decimal` holds, rounds, and the sale that empties the lot inherits the
/// error, so a sell-down misses its total by up to ~1E-23 (79 of 600
/// generated sell-downs did). Rounding the basis to `28 − (the total's
/// integer digits)` decimals keeps every remainder exact, at a cost below a
/// unit in the 25th decimal place of each partial basis.
fn fit_to_total(total: Decimal, basis: Decimal) -> Decimal {
    let integer_digits = total
        .abs()
        .trunc()
        .mantissa()
        .unsigned_abs()
        .checked_ilog10()
        .map_or(1, |l| l + 1);
    basis.round_dp(28_u32.saturating_sub(integer_digits))
}

impl Inventory {
    /// What taking `take` units from the lot in slot `idx` costs (#2425).
    ///
    /// A take that empties the lot takes what the lot cost in total
    /// ([`Self::lot_total`]), exact when the inventory keeps that total; any
    /// other take is `take × per-unit`, and the lot keeps the rest of its
    /// total (see [`Self::retotal_after_take`]). So a lot's sales add up to
    /// exactly its cost, however it is sold down. `None` for a cost-less lot
    /// or on overflow.
    fn take_basis(&self, idx: usize, take: Decimal) -> Option<Decimal> {
        let lot = &self.positions[idx];
        let cost = lot.cost.as_ref()?;
        if take == lot.units.number.abs() {
            // `lot_total` is signed like the lot's units; a basis is signed
            // like the per-unit cost, as `take × per-unit` is. Not `abs`: a
            // negative cost (E4005, still booked) would flip its gain.
            self.lot_total(idx).map(|t| t * lot.units.number.signum())
        } else {
            let basis = take.checked_mul(cost.number)?;
            // Only a lot with an exact total has a remainder to keep exact;
            // every other partial take is booked as it always was.
            Some(
                self.positions
                    .total(idx)
                    .map_or(basis, |total| fit_to_total(total, basis)),
            )
        }
    }

    /// Whether the running total of `units.currency` stays within `Decimal`'s
    /// range once `units` is booked against it.
    ///
    /// A reduction moves its lots by exactly `units`, so this is the total the
    /// commit writes. The plans check it so the commit cannot fail: it used to
    /// add with a bare operator, which panicked out of range (#2554).
    ///
    /// Range only, not exactness. The running total is allowed to round --
    /// `add` keeps it with `checked_add`, and AVERAGE pools whose exact total
    /// needs 40 digits are booked on purpose, recounting the total exactly
    /// where it matters (#2363) -- so demanding an exact total here would
    /// refuse reductions from inventories `add` accepted.
    ///
    /// The ordinary case is answered from the signs alone: a reduction against
    /// a total of the other sign (selling a long the account is net long in)
    /// only shrinks it, exact and cached alike. Otherwise the cached sum is
    /// checked, and near the ceiling the lots' exact total
    /// ([`Self::exact_total_in_range_near_ceiling`]), which the cached total
    /// may understate.
    fn net_stays_in_range(&self, units: &Amount) -> bool {
        let total = self.units(&units.currency);
        if total.is_zero() || total.is_sign_negative() != units.number.is_sign_negative() {
            return true;
        }
        crate::decimal::checked_add_python_scale(total, units.number).is_some_and(|after| {
            self.exact_total_in_range_near_ceiling(&units.currency, after, || {
                crate::to_bigdecimal(units.number)
            })
        })
    }

    /// Whether the EXACT total of `currency` is within `Decimal`'s range once
    /// the pool (the slots `in_pool` names) is replaced by one lot of
    /// `remainder` units.
    ///
    /// For AVERAGE and the `{*}` merge, which rebuild the caches from the
    /// lots afterwards: the rebuild totals the lots exactly, so the cached
    /// (possibly rounded, #2363) total that [`Self::net_stays_in_range`] reads can pass
    /// a reduction whose exact total the rebuild then cannot hold -- a
    /// `rebuild_index` assertion in debug, a wrong cached total in release
    /// (#2554 review). The remainder is taken as it will be STORED: the pool
    /// total it comes from may itself have rounded (`...333.5` up to
    /// `...334`), so "the lots plus the sale" is not what the rebuild sees.
    /// Both paths are O(lots) already, and `in_pool` must be O(1) to keep
    /// this one so: a `Vec::contains` there made a sale from a pool of 80k
    /// lots four times slower than `main` (independent review of #2554).
    fn exact_total_after_in_range(
        &self,
        currency: &crate::Currency,
        in_pool: impl Fn(usize, &Position) -> bool,
        remainder: Decimal,
    ) -> bool {
        let exact: bigdecimal::BigDecimal = self
            .positions
            .iter_slots()
            .filter(|(i, p)| p.units.currency == *currency && !in_pool(*i, p))
            .map(|(_, p)| crate::to_bigdecimal(p.units.number))
            .sum::<bigdecimal::BigDecimal>()
            + crate::to_bigdecimal(remainder);
        exact.abs() <= crate::to_bigdecimal(Decimal::MAX)
    }

    /// Carry an exact-total lot's remaining total across a partial take:
    /// what it cost, less what the take was booked at, `taken × per-unit`
    /// (#2425). Call BEFORE its units change. A no-op for a lot without an
    /// exact total, and for a take that drains it (the slot goes).
    ///
    /// Exact, because `take_basis` fits a partial basis to the lot's total
    /// (`fit_to_total`), so the subtraction never needs more digits than
    /// `Decimal` holds.
    fn retotal_after_take(&mut self, idx: usize, new_units: Decimal) {
        let Some(total) = self.positions.total(idx) else {
            return;
        };
        let old_units = self.positions[idx].units.number;
        // The SAME basis the take was booked at (`take_basis`), so the
        // remainder is what the lot cost less exactly what was taken. Signed
        // like the lot, as `total` is: a short's remainder moves toward zero
        // from below.
        // Checked: ledger units reach `Decimal`'s range, and a bare `-`
        // there panics (fuzz_booking found it). Out of range, the lot simply
        // drops its exact total and is priced at `units × per-unit`, as any
        // lot is.
        let rest = old_units
            .checked_sub(new_units)
            .and_then(|taken| self.take_basis(idx, taken.abs()))
            .and_then(|basis| total.checked_sub(basis * old_units.signum()));
        self.positions.set_total(idx, rest);
    }

    /// What the lots in `slots` cost in total, each at [`Self::lot_total`]
    /// and signed like their units: the basis (as a magnitude) a sale of the
    /// WHOLE pool takes (#2417, #2425).
    ///
    /// A sale of part of a pool is priced at the average, a quotient rounded
    /// to `Decimal`'s digits. All of it need not be: the lots' costs add up to
    /// the basis exactly (1 at 100 and 2 at 200 cost 500, where `3 ×
    /// 166.66…67` is 500.00…01). `None` on overflow or for a cost-less lot.
    fn pool_total(&self, slots: impl IntoIterator<Item = usize>) -> Option<Decimal> {
        slots
            .into_iter()
            .try_fold(Decimal::ZERO, |acc, i| acc.checked_add(self.lot_total(i)?))
    }

    /// Try reducing positions without modifying the inventory.
    ///
    /// The read-only preview of [`Self::reduce`]: returns exactly what
    /// `reduce` would return — the same matched lots and cost basis on
    /// success, the same error otherwise — without mutating `self`.
    ///
    /// Implemented as `reduce` on a clone, so it is equivalent BY
    /// CONSTRUCTION. It previously re-implemented every booking method's
    /// selection logic in a parallel `try_*` tree, which drifted from the
    /// mutating path in three places (STRICT ambiguity, NONE shorting, `{*}`
    /// merge dispatch) — the recurring one-logic-two-paths class (#1648,
    /// #1663, #1686). The clone is cheap: `positions` is an
    /// `imbl::Vector`, so cloning is O(1) structural sharing and `reduce`'s
    /// copy-on-write rebuild touches only the clone. The
    /// `try_reduce_predicts_reduce` property test pins the equivalence.
    ///
    /// # Arguments
    ///
    /// * `units` - The units to reduce (negative for selling)
    /// * `cost_spec` - Optional cost specification for matching lots
    /// * `method` - The booking method to use
    ///
    /// # Errors
    ///
    /// Exactly the errors [`Self::reduce`] would return for the same input.
    pub fn try_reduce(
        &self,
        units: &Amount,
        cost_spec: Option<&CostSpec>,
        method: BookingMethod,
    ) -> Result<BookingResult, BookingError> {
        self.try_reduce_in(units, cost_spec, method, Among::ALL)
    }

    /// [`Self::try_reduce`] narrowed to the lots at `costs`; see
    /// [`Self::reduce_among`].
    ///
    /// # Errors
    ///
    /// Exactly the errors [`Self::reduce_among`] would return for the same
    /// input.
    pub fn try_reduce_among(
        &self,
        units: &Amount,
        cost_spec: Option<&CostSpec>,
        method: BookingMethod,
        costs: &[Decimal],
    ) -> Result<BookingResult, BookingError> {
        self.try_reduce_in(units, cost_spec, method, Among::costs(costs))
    }

    /// The per-unit costs a total-only reduction may draw from under the
    /// experimental `use_total_cost_lot_matching` option (beancount#1055).
    ///
    /// `units` is the reduction, signed as written, and `total` the total its
    /// `{{total}}` states. A lot is a candidate when it could take the
    /// reduction (same commodity, opposite sign, held at cost), `spec` matches
    /// it on everything but the number (currency, date, label: `spec`'s number
    /// is ignored), and its per-unit cost times `|units|` comes to `total`
    /// within one unit in the total's last place ([`crate::matches_stated_total`]).
    ///
    /// A rounded total can admit several nearby lots, so only those whose
    /// per-unit cost is closest to the per-unit value the total implies are
    /// kept: `total / |units|`, divided as beancount divides it. One cost
    /// usually survives. Two survive only when they sit equally far on either
    /// side, and then the booking method chooses among their lots as it would
    /// among any other matches ([`Self::reduce_among`]): STRICT reports the
    /// ambiguity, FIFO takes the oldest.
    ///
    /// Empty when no lot matches, when `units` is zero, or when the implied
    /// per-unit has no `Decimal`.
    #[must_use]
    pub fn stated_total_lot_costs(
        &self,
        units: &Amount,
        spec: &CostSpec,
        total: Decimal,
    ) -> SmallVec<[Decimal; 2]> {
        let mut costs: SmallVec<[Decimal; 2]> = SmallVec::new();
        if units.number.is_zero() {
            return costs;
        }
        let Some(target) = crate::py_div(total, units.number.abs()) else {
            return costs;
        };
        let target = crate::to_bigdecimal(target);
        let others = CostSpec {
            number: None,
            ..spec.clone()
        };
        let mut nearest: Option<bigdecimal::BigDecimal> = None;
        for (_, p) in self.positions.iter_slots() {
            let Some(cost) = p.cost.as_ref() else {
                continue;
            };
            if p.units.currency != units.currency
                || p.is_empty()
                || !p.can_reduce(units)
                || !others.matches(cost)
                || !crate::matches_stated_total(cost.number, units.number, total)
            {
                continue;
            }
            // Exact, so two lots equally far from the target tie exactly.
            let distance = (crate::to_bigdecimal(cost.number) - &target).abs();
            match &nearest {
                Some(best) if distance > *best => continue,
                Some(best) if distance == *best => {}
                _ => {
                    nearest = Some(distance);
                    costs.clear();
                }
            }
            if !costs.contains(&cost.number) {
                costs.push(cost.number);
            }
        }
        costs
    }

    fn try_reduce_in(
        &self,
        units: &Amount,
        cost_spec: Option<&CostSpec>,
        method: BookingMethod,
        costs: Among<'_>,
    ) -> Result<BookingResult, BookingError> {
        let spec = cost_spec.cloned().unwrap_or_default();

        // Planned methods answer from `&self`. The rest still preview by
        // cloning — correct, just O(lots). Converting them is mechanical and
        // follows the same shape; these are simply not the ones the profiling
        // shapes exercise.
        if spec.merge {
            return self.clone().reduce(units, cost_spec, method);
        }
        match method {
            BookingMethod::Strict => self.plan_strict(units, &spec, costs).map(|(r, _)| r),
            BookingMethod::Fifo => self
                .plan_ordered(units, &spec, LotOrder::Date, costs)
                .map(|(r, _)| r),
            BookingMethod::Lifo => self
                .plan_ordered(units, &spec, LotOrder::DateDescending, costs)
                .map(|(r, _)| r),
            BookingMethod::Hifo => self.plan_hifo(units, &spec, costs).map(|(r, _)| r),
            BookingMethod::StrictWithSize => self
                .plan_strict_with_size(units, &spec, costs)
                .map(|(r, _)| r),
            // The spec check `reduce` makes for AVERAGE first, then the plan.
            // Planned (`FastPath::Average`); off, a copy reduced as before
            // #3227, and under verify mode both, held to the same result.
            BookingMethod::Average if crate::fast_paths::plain(FastPath::Average) => {
                check_average_spec_date_or_label(&spec, units)?;
                self.plan_average(units).map(|(r, _)| r)
            }
            BookingMethod::Average => {
                let canonical = self.clone().reduce(units, cost_spec, method);
                if crate::fast_paths::on(FastPath::Average) {
                    let planned = check_average_spec_date_or_label(&spec, units)
                        .and_then(|()| self.plan_average(units).map(|(r, _)| r));
                    crate::verify_assert_eq!(
                        FastPath::Average,
                        format!("{planned:?}"),
                        format!("{canonical:?}"),
                        "plan_average's preview of a sale of {units} differs from the \
                         reduction of a copy"
                    );
                }
                canonical
            }
            BookingMethod::None => self.clone().reduce(units, cost_spec, method),
        }
    }

    /// Apply a [`ReductionPlan`] produced by one of the `plan_*` methods.
    fn commit_plan(&mut self, plan: &ReductionPlan, units: &Amount) {
        match plan {
            ReductionPlan::FromLot { idx, new_units } => {
                self.commit_from_lot(*idx, units, *new_units);
            }
            ReductionPlan::Updates(updates) => self.commit_updates(updates, units),
        }
    }

    /// STRICT booking: require exactly one matching lot, unless either:
    ///
    /// - all matching lots are identical in cost, in which case the choice
    ///   between them is irrelevant and we fall back to the same ordering as
    ///   FIFO (oldest `cost.date` first — see [`Self::reduce_ordered`]), or
    /// - the reduction exactly matches the total units available across the
    ///   matching lots (full liquidation), in which case all of them may be
    ///   drained together without ambiguity.
    ///
    /// If multiple lots with *different* costs match and the reduction does
    /// not qualify for the full-liquidation exception — for example a
    /// wildcard reduction `-5 AAPL {}` against an inventory holding both
    /// `{150 USD}` and `{160 USD}` — the reduction is genuinely ambiguous and
    /// we return `AmbiguousMatch`, matching Python beancount's
    /// `AmbiguousMatchError` and the formal `STRICTCorrect.tla` specification.
    ///
    /// # The "interchangeable lots" heuristic
    ///
    /// We treat two matched lots as interchangeable when their `(cost.number,
    /// cost.currency)` agree — the user-visible monetary identity. We
    /// deliberately ignore `cost.date` and `cost.label`: the user's cost spec
    /// could not have constrained those fields without naming them, so two
    /// lots that differ only on date/label could not have been distinguished
    /// by the spec the user wrote, and the date-ordered fallback is
    /// unambiguous within that equivalence class.
    ///
    /// A stricter spec-derived check would compare each pair of matched lots
    /// on every cost field the spec did *not* constrain. The simpler
    /// number+currency check matches Python beancount's behavior for the
    /// real-world cases we know about (see
    /// `test_reduce_strict_multiple_match_with_identical_costs_uses_fifo` and
    /// the `test_validate_multiple_lot_match_uses_fifo` integration test for
    /// the same-cost-different-date case).
    pub(super) fn reduce_strict(
        &mut self,
        units: &Amount,
        spec: &CostSpec,
        costs: Among<'_>,
    ) -> Result<BookingResult, BookingError> {
        let (result, plan) = self.plan_strict(units, spec, costs)?;
        self.commit_plan(&plan, units);
        Ok(result)
    }

    /// The read-only half of [`Self::reduce_strict`].
    ///
    /// STRICT is a dispatcher: one match delegates to the single-lot path,
    /// financially-interchangeable or wholly-consumed multi-matches fall back
    /// to FIFO ordering, and anything else is ambiguous and mutates nothing.
    /// This mirrors that dispatch by delegating to the same two planners the
    /// mutating path uses. See [`Self::plan_from_lot`] for why the selection
    /// logic must not be duplicated into `try_reduce`.
    pub(super) fn plan_strict(
        &self,
        units: &Amount,
        spec: &CostSpec,
        costs: Among<'_>,
    ) -> Result<(BookingResult, ReductionPlan), BookingError> {
        // Candidates from the cost index when the spec names a per-unit cost,
        // otherwise every lot — a spec without one can match anything. Both
        // arms apply the SAME predicate, so the index never decides a match;
        // it only narrows what the predicate is run on.
        //
        // That asymmetry is the whole safety argument, and it only runs one
        // way. A STALE entry is harmless: it names a tombstone or a lot that
        // no longer matches, and the predicate discards it. A MISSING entry is
        // NOT: the lot is never offered to the predicate at all, so a
        // reduction that should have matched it reports no matching lot or
        // books as an augmentation and duplicates the position. Index
        // maintenance is therefore a correctness obligation, not an
        // optimization — `draining_a_lot_removes_it_from_the_cost_index` and
        // the `add`/rebuild mutations are what hold it.
        let matching_indices: Vec<usize> = match self.cost_candidates(units, spec) {
            Some(slots) => slots
                .into_iter()
                .filter(|i| {
                    // `get`, not `[]`: indexing a tombstone panics, and a
                    // stale entry must not be able to crash on user data. With
                    // `get` it is merely a wasted candidate, which the
                    // predicate discards anyway.
                    self.positions.get(*i).is_some_and(|p| {
                        p.units.currency == units.currency
                            && !p.is_empty()
                            && p.can_reduce(units)
                            && p.matches_cost_spec(spec)
                            && cost_among(p, costs)
                    })
                })
                .collect(),
            None => self
                .positions
                .iter_slots()
                .filter(|(_, p)| {
                    p.units.currency == units.currency
                        && !p.is_empty()
                        && p.can_reduce(units)
                        && p.matches_cost_spec(spec)
                        && cost_among(p, costs)
                })
                .map(|(i, _)| i)
                .collect(),
        };

        match matching_indices.len() {
            0 => Err(BookingError::NoMatchingLot {
                currency: units.currency.clone(),
                cost_spec: spec.clone(),
            }),
            1 => {
                let idx = matching_indices[0];
                let (result, new_units) = self.plan_from_lot(idx, units)?;
                Ok((result, ReductionPlan::FromLot { idx, new_units }))
            }
            n => {
                // Two or more lots match, so the spec the user wrote does not
                // name one. STRICT's contract is to refuse to guess, and this
                // arm is deliberately the whole of it — the only escape is the
                // total-match exception below.
                //
                // The one escape besides that is lots which are identical in
                // EVERY cost field — number, currency, date and label. Those
                // are indistinguishable by construction, so draining them in
                // date order cannot be observed.
                //
                // This used to compare the number and currency ALONE, on the
                // stated grounds that "the user could not have observed a
                // different outcome" and that "beancount falls back to FIFO in
                // that case". Both were wrong (#2097). Beancount's
                // `booking_method_STRICT` has no fallback at all: more than one
                // match is the total-match exception or an
                // `AmbiguousMatchError`. And ignoring the date made the outcome
                // very much observable — selling 16 of
                // `4 GLOB {74.09, 2022-05-10}` + `16 GLOB {74.09, 2024-02-09}`
                // leaves 4 GLOB dated 2024 under FIFO and 4 GLOB dated 2022
                // under any other choice. Same cost basis, which is what made
                // it quiet, but a different HOLDING PERIOD — and this codebase
                // acts on holding periods, in `report capgains`'s short/long
                // split and in the per-lot IRR eligibility predicate. That is a
                // tax-visible decision, made silently, under the one booking
                // method whose entire purpose is to make the user state it.
                //
                // Why keep the narrowed form rather than delete it outright:
                // beancount's `Inventory` is keyed by `(currency, cost)`, so
                // two buys of the same commodity at the same price on the same
                // day are ONE position there and can never be ambiguous. Ours
                // stays two lots, so deleting this arm would reject a ledger
                // beancount accepts — a very ordinary one. Comparing the full
                // cost reproduces beancount's observable behavior without
                // changing how positions are stored; merging them at `add`
                // would be the more faithful model and a much larger change
                // (`Inventory::len` counts lots, and `currency_accounts`
                // branches on it).
                //
                // The user disambiguates by naming the lot: `{74.09 USD,
                // 2022-05-10}`, a label, or an account booked FIFO/HIFO if
                // they genuinely do not care which goes.
                let first_cost = self.positions[matching_indices[0]].cost.as_ref();
                let all_indistinguishable = matching_indices
                    .iter()
                    .skip(1)
                    .all(|&i| self.positions[i].cost.as_ref() == first_cost);

                if all_indistinguishable {
                    let (result, updates) =
                        self.plan_ordered(units, spec, LotOrder::Date, costs)?;
                    return Ok((result, ReductionPlan::Updates(updates)));
                }

                // Total match exception: if the reduction equals the sum of all
                // matching lots, every matched lot is consumed, so no lot
                // survives to carry a date and the choice cannot be observed.
                // Beancount has this same exception, and for the same reason.
                // Exact, never `Sum`: see `sums_exactly_to` (#2554).
                //
                // The lots are listed in the order they were added, as
                // beancount lists them (its inventory is an insertion-ordered
                // map), so the booked postings come out in its order: by date
                // they put a later-added, earlier-dated lot first.
                if sums_exactly_to(
                    matching_indices
                        .iter()
                        .map(|&i| self.positions[i].units.number.abs()),
                    units.number.abs(),
                ) {
                    let (result, updates) =
                        self.plan_ordered(units, spec, LotOrder::Slot, costs)?;
                    return Ok((result, ReductionPlan::Updates(updates)));
                }

                // A BOOKED posting is not ambiguous: its cost was written from
                // the one lot booking drew it from. Only its missing label can
                // make it match more, and that names an unlabeled lot (see
                // `Among::narrowed_to_unlabeled`). Last, so a booked spec that
                // would book on its own still books exactly as written.
                if let Some(narrowed) = costs.narrowed_to_unlabeled(self, spec, &matching_indices) {
                    return self.plan_strict(units, spec, narrowed);
                }

                Err(BookingError::AmbiguousMatch {
                    num_matches: n,
                    currency: units.currency.clone(),
                })
            }
        }
    }

    /// `STRICT_WITH_SIZE` booking: like STRICT, but exact-size matches accept oldest lot.
    /// `STRICT_WITH_SIZE`: an explicit cost, disambiguated by lot size.
    ///
    /// Planned from `&self` so `try_reduce` can preview it without copying the
    /// inventory. It used to be reachable only through `self.clone().reduce()`
    /// — an O(lots) copy per reducing posting, which is quadratic across a
    /// ledger and was most of this method's cost (#2091). The conversion is the
    /// one #2061 left as "mechanical" when it split STRICT, FIFO and LIFO.
    pub(super) fn plan_strict_with_size(
        &self,
        units: &Amount,
        spec: &CostSpec,
        costs: Among<'_>,
    ) -> Result<(BookingResult, ReductionPlan), BookingError> {
        // Narrow through the cost index before filtering, the way `plan_strict`
        // does. This walked every slot in the account on every reduction. A
        // spec naming a cost has a handful of candidates; one that names none
        // still scans, because it can match anything.
        let candidates: Vec<usize> = self.cost_candidates(units, spec).unwrap_or_else(|| {
            self.positions
                .iter_slots()
                .filter(|(_, p)| p.units.currency == units.currency)
                .map(|(i, _)| i)
                .collect()
        });
        let matching_indices: Vec<usize> = candidates
            .into_iter()
            .filter(|&i| {
                self.positions.get(i).is_some_and(|p| {
                    p.units.currency == units.currency
                        && !p.is_empty()
                        && p.can_reduce(units)
                        && p.matches_cost_spec(spec)
                        && cost_among(p, costs)
                })
            })
            .collect();

        let from_lot = |idx: usize| {
            self.plan_from_lot(idx, units)
                .map(|(result, new_units)| (result, ReductionPlan::FromLot { idx, new_units }))
        };

        match matching_indices.len() {
            0 => Err(BookingError::NoMatchingLot {
                currency: units.currency.clone(),
                cost_spec: spec.clone(),
            }),
            1 => from_lot(matching_indices[0]),
            n => {
                // A lot of exactly the reduction's size disambiguates. When
                // SEVERAL do, the OLDEST wins — beancount sorts the size
                // matches by `cost.date` and takes the first, and the choice
                // is observable in both the basis realized and the holding
                // period of whatever survives.
                //
                // This used to take the first candidate in slot order, which
                // is insertion order. That is usually date order and so
                // usually agreed by accident, but a lot carrying an explicit
                // cost date (`{100.00 USD, 2030-01-01}`) is inserted when its
                // transaction is booked and dated whenever the user said. Buy
                // 10 X {100.00, 2030-01-01} then 10 X {200.00, 2020-01-01} and
                // sell 10 X {}: beancount sells the 2020 lot and leaves 1000
                // USD of basis, slot order sells the 2030 lot and leaves 2000.
                // Neither reports anything.
                //
                // Ties break on slot index so the result stays deterministic
                // when two size matches share a date; `None` dates sort last,
                // since a booked lot always has one and an unbooked lot is not
                // the one the user meant.
                let exact = matching_indices
                    .iter()
                    .copied()
                    .filter(|&i| self.positions[i].units.number.abs() == units.number.abs())
                    .min_by_key(|&i| {
                        (
                            self.positions[i]
                                .cost
                                .as_ref()
                                .and_then(|c| c.date)
                                .map_or((1, NaiveDate::MAX), |d| (0, d)),
                            i,
                        )
                    });
                if let Some(idx) = exact {
                    return from_lot(idx);
                }
                // Total match exception: selling the whole matched inventory
                // makes the choice of lot irrelevant. Listed in the order the
                // lots were added, as STRICT lists them (see there).
                // Exact, never `Sum`: see `sums_exactly_to` (#2554).
                if sums_exactly_to(
                    matching_indices
                        .iter()
                        .map(|&i| self.positions[i].units.number.abs()),
                    units.number.abs(),
                ) {
                    let (result, updates) =
                        self.plan_ordered(units, spec, LotOrder::Slot, costs)?;
                    return Ok((result, ReductionPlan::Updates(updates)));
                }
                // A booked posting names its lot; see STRICT.
                if let Some(narrowed) = costs.narrowed_to_unlabeled(self, spec, &matching_indices) {
                    return self.plan_strict_with_size(units, spec, narrowed);
                }
                Err(BookingError::AmbiguousMatch {
                    num_matches: n,
                    currency: units.currency.clone(),
                })
            }
        }
    }

    pub(super) fn reduce_strict_with_size(
        &mut self,
        units: &Amount,
        spec: &CostSpec,
        costs: Among<'_>,
    ) -> Result<BookingResult, BookingError> {
        let (result, plan) = self.plan_strict_with_size(units, spec, costs)?;
        self.commit_plan(&plan, units);
        Ok(result)
    }

    pub(super) fn reduce_fifo(
        &mut self,
        units: &Amount,
        spec: &CostSpec,
        costs: Among<'_>,
    ) -> Result<BookingResult, BookingError> {
        self.reduce_ordered(units, spec, LotOrder::Date, costs)
    }

    /// LIFO booking: reduce from newest lots first.
    pub(super) fn reduce_lifo(
        &mut self,
        units: &Amount,
        spec: &CostSpec,
        costs: Among<'_>,
    ) -> Result<BookingResult, BookingError> {
        self.reduce_ordered(units, spec, LotOrder::DateDescending, costs)
    }

    /// HIFO booking: reduce from highest-cost lots first.
    /// HIFO booking: take from the most expensive lots first.
    ///
    /// The plan half of the ordered walk with a cost key, which is all HIFO
    /// ever was. It used to carry its own copy of that walk — scan every slot,
    /// sort the survivors by cost, sum them for sufficiency, then take — which
    /// is O(lots) per reduction and was 18s on a 20,000-transaction ledger
    /// against FIFO's 0.27s (#2091). Sharing `plan_ordered` gives it the
    /// maintained index, the early stop, and a plan half so `try_reduce` can
    /// preview without cloning the inventory.
    pub(super) fn plan_hifo(
        &self,
        units: &Amount,
        spec: &CostSpec,
        costs: Among<'_>,
    ) -> Result<(BookingResult, SmallVec<[(usize, Decimal); 1]>), BookingError> {
        self.plan_ordered(units, spec, LotOrder::CostDescending, costs)
    }

    pub(super) fn reduce_hifo(
        &mut self,
        units: &Amount,
        spec: &CostSpec,
        costs: Among<'_>,
    ) -> Result<BookingResult, BookingError> {
        let (result, updates) = self.plan_hifo(units, spec, costs)?;
        self.commit_updates(&updates, units);
        Ok(result)
    }

    pub(super) fn reduce_ordered(
        &mut self,
        units: &Amount,
        spec: &CostSpec,
        order: LotOrder,
        costs: Among<'_>,
    ) -> Result<BookingResult, BookingError> {
        self.reduce_ordered_in(units, spec, order, LotScope::CostHeld, costs)
    }

    /// [`Self::reduce_ordered`] over a chosen set of lots; see [`LotScope`].
    fn reduce_ordered_in(
        &mut self,
        units: &Amount,
        spec: &CostSpec,
        order: LotOrder,
        scope: LotScope,
        costs: Among<'_>,
    ) -> Result<BookingResult, BookingError> {
        let (result, updates) = self.plan_ordered_in(units, spec, order, scope, costs)?;
        self.commit_updates(&updates, units);
        Ok(result)
    }

    /// The read-only half of [`Self::reduce_ordered`]: pick the lots, check
    /// sufficiency, and compute what would be matched — without touching a
    /// single position.
    ///
    /// Returns the result alongside `(index, new units number)` pairs for the
    /// caller to apply. See [`Self::plan_from_lot`] for why the split exists
    /// and why the selection logic must not be duplicated into `try_reduce`.
    pub(super) fn plan_ordered(
        &self,
        units: &Amount,
        spec: &CostSpec,
        order: LotOrder,
        costs: Among<'_>,
    ) -> Result<(BookingResult, SmallVec<[(usize, Decimal); 1]>), BookingError> {
        self.plan_ordered_in(units, spec, order, LotScope::CostHeld, costs)
    }

    /// [`Self::plan_ordered`] over a chosen set of lots; see [`LotScope`].
    fn plan_ordered_in(
        &self,
        units: &Amount,
        spec: &CostSpec,
        order: LotOrder,
        scope: LotScope,
        costs: Among<'_>,
    ) -> Result<(BookingResult, SmallVec<[(usize, Decimal); 1]>), BookingError> {
        // The units still to find. EXACT, which `remaining -= take` was not:
        // past the mantissa a `Decimal` subtraction rounds, `MAX - 0.48` is
        // `MAX`, and a walk that cannot shrink its target takes more than it was
        // asked for -- every lot it visits, `0.48 + MAX` units for a posting of
        // `MAX` (#2554). A difference no `Decimal` holds is carried in
        // `remaining_exact` until a later lot brings it back into range.
        let mut remaining = units.number.abs();
        let mut remaining_exact: Option<bigdecimal::BigDecimal> = None;
        let mut covered = false;
        let mut matched: MatchedLots = SmallVec::new();
        let mut matched_basis: SmallVec<[Option<Decimal>; 1]> = SmallVec::new();
        let mut cost_basis = Decimal::ZERO;
        let mut cost_currency = None;

        // Candidates in FIFO order.
        //
        // `ordered_index` already holds this currency's lots — every one of
        // them, cost-less included, since an empty spec matches those too — in
        // (date, slot) order, so the common path neither scans every slot nor
        // sorts per call. It did both, once per reduction, and `{}` is how
        // FIFO sells are written — so that was the normal case (#2083).
        //
        // The predicate still runs per candidate: the index knows nothing
        // about sign, emptiness or what this spec matches, and a stale entry
        // for a drained lot is expected, since removal is best-effort.
        let scanned: Option<Vec<usize>> =
            if self.ordered_candidates(&units.currency, order).is_some() {
                None
            } else {
                // No index — a shared snapshot, or one never rebuilt. Scanning is
                // the only correct answer, and it is what this always did.
                let mut all: Vec<usize> = self
                    .positions
                    .iter_slots()
                    .filter(|(_, p)| p.units.currency == units.currency)
                    .map(|(i, _)| i)
                    .collect();
                all.sort_by_key(|&i| (self.order_key(order, i), i));
                Some(all)
            };
        let (front, back): (&[usize], &[usize]) = match &scanned {
            Some(all) => (all, &[]),
            None => self
                .ordered_candidates(&units.currency, order)
                .expect("the branch above proved it is Some"),
        };

        let keeps = |i: usize| {
            self.positions.get(i).is_some_and(|p| {
                p.units.currency == units.currency
                    && !p.is_empty()
                    && p.units.number.signum() != units.number.signum()
                    && match scope {
                        LotScope::CostHeld => p.matches_cost_spec(spec),
                        LotScope::Any => p.cost.is_none() || p.matches_cost_spec(spec),
                    }
                    && cost_among(p, costs)
            })
        };

        // Sufficiency used to be checked up front, by summing every matching
        // lot before taking any. That was needed when this function mutated;
        // since the plan/commit split (#2061) it only computes and the caller
        // commits, so exhausting the walk reports the same shortfall with the
        // same total, having visited the same lots. The invariant it protected
        // — a failed reduction leaves the inventory untouched — is structural
        // now, and `booking_properties.rs` still pins it.
        let mut updates: SmallVec<[(usize, Decimal); 1]> = SmallVec::new();
        let mut seen_any = false;
        let mut overflow: Option<OverflowError> = None;

        // Always forward. The direction of a method lives in its `order_key`,
        // never here: reversing the WALK reverses the slot tiebreak along with
        // the sort key, which is how LIFO came to take the last of two
        // same-date lots while FIFO and HIFO take the first (#2115).
        for idx in front.iter().chain(back).copied() {
            if !keeps(idx) {
                continue;
            }
            seen_any = true;
            let pos = &self.positions[idx];
            let available = pos.units.number.abs();
            let take = match &remaining_exact {
                None => remaining.min(available),
                // Out of `Decimal`'s reach, so this lot cannot be the last: the
                // take that would finish the reduction IS that unrepresentable
                // number. The reduction is covered -- it is not short -- but it
                // cannot be written down, which is an overflow.
                Some(exact) if *exact <= crate::to_bigdecimal(available) => {
                    overflow.get_or_insert_with(|| OverflowError {
                        currency: units.currency.clone(),
                    });
                    covered = true;
                    break;
                }
                Some(_) => available,
            };

            // Calculate cost basis for this portion (checked — see the
            // matching site in the FIFO/LIFO ladder above).
            if let Some(cost) = &pos.cost {
                if cost_currency.is_none() {
                    cost_currency = Some(cost.currency.clone());
                }
                // Recorded, not returned. Sufficiency used to be settled before
                // any basis arithmetic ran, so a reduction that was BOTH short
                // of units and unrepresentable reported the shortfall — the
                // actionable half. Returning here would report the overflow
                // instead, which is a behavior change nothing asked for.
                let lot_basis = self.take_basis(idx, take);
                match lot_basis.and_then(|v| cost_basis.checked_add(v)) {
                    Some(v) => cost_basis = v,
                    None => {
                        overflow.get_or_insert_with(|| OverflowError {
                            currency: cost.currency.clone(),
                        });
                    }
                }
                matched_basis.push(lot_basis);
            } else {
                matched_basis.push(None);
            }

            // Record what we matched
            let (taken, _) = pos.split(take * pos.units.number.signum());
            matched.push(taken);

            // What the lot WOULD become. Recorded rather than applied so the
            // preview path can run this same loop against `&self`.
            let reduction = if units.number.is_sign_negative() {
                -take
            } else {
                take
            };
            //
            // Exact, like `remaining`: a lot of `MAX` sold down by `0.48` would
            // round straight back to `MAX` and keep the units it sold (#2554).
            match crate::decimal::checked_add_exact(pos.units.number, reduction) {
                Some(new_units) => updates.push((idx, new_units)),
                None => {
                    overflow.get_or_insert_with(|| OverflowError {
                        currency: units.currency.clone(),
                    });
                }
            }

            match remaining_exact.take() {
                None => match crate::decimal::checked_sub_exact(remaining, take) {
                    Some(next) => remaining = next,
                    None => {
                        remaining_exact =
                            Some(crate::to_bigdecimal(remaining) - crate::to_bigdecimal(take));
                    }
                },
                Some(exact) => {
                    let next = exact - crate::to_bigdecimal(take);
                    match crate::decimal::decimal_from_big_exact(&next) {
                        Some(back_in_range) => remaining = back_in_range,
                        None => remaining_exact = Some(next),
                    }
                }
            }

            // Covered: stop here rather than walking the rest of the account.
            // The shortfall total is computed only when it is reported, below,
            // which is unreachable once the reduction is satisfied. Walking on
            // to complete a number nobody reads is what made this O(lots): the
            // spec is concrete by the time `apply` re-derives, so most later
            // lots fail the predicate and the loop ran the cost comparison
            // against every one of them.
            if remaining_exact.is_none() && remaining.is_zero() {
                covered = true;
                break;
            }
        }

        // No lot of this currency matched the spec at all.
        if !seen_any {
            return Err(BookingError::NoMatchingLot {
                currency: units.currency.clone(),
                cost_spec: spec.clone(),
            });
        }
        // Lots matched but did not cover the reduction. Reaching here means the
        // walk visited every matching lot and took each one whole, so what it
        // matched IS the total available. Summed exactly and rounded once: a
        // running `+=` here PANICKED past `Decimal::MAX`, on the last lot of a
        // reduction that was in fact covered (#2554), and short of the range
        // it rounded at every step.
        if !covered {
            return Err(BookingError::InsufficientUnits {
                currency: units.currency.clone(),
                requested: units.number.abs(),
                // Never `None`: every lot was taken whole and the total stayed
                // short of the requested units, which is itself a `Decimal`.
                available: crate::checked_exact_sum_python_scale(
                    matched.iter().map(|p| p.units.number.abs()),
                )
                .unwrap_or(Decimal::MAX),
            });
        }
        // The running total the commit will write. In range, or the
        // reduction cannot be applied: `commit_updates` adds `units` to it.
        if overflow.is_none() && !self.net_stays_in_range(units) {
            overflow = Some(OverflowError {
                currency: units.currency.clone(),
            });
        }
        // Only now: the reduction is satisfiable, so the arithmetic is what
        // failed.
        if let Some(error) = overflow {
            return Err(BookingError::Overflow(error));
        }

        Ok((
            BookingResult {
                matched,
                cost_basis: cost_currency.map(|c| Amount::new(cost_basis, c)),
                matched_basis,
            },
            updates,
        ))
    }

    /// Apply `(index, new units)` pairs from a plan, then restore the caches.
    ///
    /// `retain` + `rebuild_index` exactly as the fused `reduce_ordered` did —
    /// the multi-lot path always paid an O(lots) cache rebuild, and changing
    /// that is a separate question from removing the preview's clone.
    /// Apply a multi-lot plan, repairing the caches rather than rebuilding
    /// them.
    ///
    /// This used to `retain` away the drained lots and then `rebuild_index()`,
    /// which is two walks of every slot plus a rehash of every key — per
    /// reduction. In a FIFO ledger, where reductions are frequent and lots
    /// accumulate, that is the whole cost: 20k transactions took 8.9s, of
    /// which 7.1s was the rebuild (#2083).
    ///
    /// `updates` already names every slot that changed, so the repair is
    /// proportional to the lots the reduction touched rather than to the lots
    /// the account holds. Same treatment `commit_from_lot` got in #2063, for
    /// the same reason; this is the multi-lot half of that change.
    fn commit_updates(&mut self, updates: &[(usize, Decimal)], units: &Amount) {
        // Every update names a lot of the same currency, because every producer
        // of `ReductionPlan::Updates` filters on `units.currency` before
        // planning. This repair DEPENDS on that — it adjusts one currency's
        // running total — where the old `rebuild_index()` recomputed them all
        // and so could not notice the invariant being violated.
        //
        // Checked here rather than after the loop: by then the drained lots are
        // tombstones, and indexing one panics.
        debug_assert!(
            updates.windows(2).all(|pair| {
                self.positions[pair[0].0].units.currency == self.positions[pair[1].0].units.currency
            }),
            "commit_updates was given lots of more than one currency; the units \
             cache is adjusted per currency and would silently drift",
        );

        let mut currency = None;
        // The per-lot changes, summed. Kept rather than replaced by `units`:
        // the two are equal in VALUE, but a drained lot's change is `0 - prev`
        // at the lot's own scale (`rust_decimal`'s zero shortcut), so this
        // never widens the cached total to the scale written on the sale --
        // and that scale is rendered (`got 1 X` in an E2001, not `1.00 X`).
        // Checked, where it used to be a bare `+=` (#2554); see below for why
        // it cannot actually fail.
        let delta = updates
            .iter()
            .map(|&(idx, new_units)| new_units.checked_sub(self.positions[idx].units.number))
            .collect::<Option<SmallVec<[Decimal; 2]>>>()
            .and_then(fold_noting_rounding);

        for &(idx, new_units) in updates {
            if currency.is_none() {
                currency = Some(self.positions[idx].units.currency.clone());
            }

            // Drop the old classification before overwriting: a reduction can
            // take a lot through zero and flip its sign bucket.
            self.sign_index_bump(idx, -1);
            self.retotal_after_take(idx, new_units);
            self.positions[idx].units.number = new_units;
            self.sign_index_bump(idx, 1);

            if self.positions[idx].is_empty() {
                self.sign_index_bump(idx, -1);
                self.cost_index_remove(idx);
                self.positions.remove(idx);
                // Removal leaves a tombstone, so no surviving lot is
                // renumbered and only the entry naming this lot has to go.
                // NONE's drain (`LotScope::Any`) can empty a cost-less
                // position, so this map can name it.
                self.units_cache
                    .values_mut()
                    .filter(|stats| stats.simple_slot == Some(idx))
                    .for_each(|stats| stats.simple_slot = None);
            }
        }

        // One adjustment for the whole plan: see the assertion at the top.
        //
        // The lots moved by exactly `units` -- the plan's takes sum to it
        // exactly -- so `delta` equals `units.number` in value, and the plan
        // has proved `total + units` in range (`net_stays_in_range`): this addition
        // cannot panic. The per-lot sum is used when it is provably exact,
        // for its scale; `units.number` otherwise, for its value (#2554).
        let delta = match delta {
            Some((sum, true)) => sum,
            _ => units.number,
        };
        if let Some(currency) = currency
            && let Some(stats) = self.units_cache.get_mut(&currency)
        {
            stats.total = crate::decimal::add_python_scale(stats.total, delta);
        }
    }

    /// AVERAGE booking: merge all lots of the currency.
    ///
    /// Stricter than Python: beancount does NOT implement this method.
    /// `beancount.parser.booking_method.booking_method_AVERAGE` raises
    /// `AmbiguousMatchError("AVERAGE method is not supported")`, with the real
    /// implementation left commented out ("DISABLED - This is the code for
    /// AVERAGE, which is currently disabled"). `Booking.AVERAGE` exists in the
    /// enum and is accepted in an `open` directive, so a ledger declaring it
    /// parses and then books nothing.
    ///
    /// Two consequences worth knowing before changing anything here:
    ///
    /// * The compat oracle cannot referee this. There is no reference answer
    ///   to diff against, so correctness rests on the definition — the merged
    ///   lot's cost is the cost-weighted average of the lots it replaces — and
    ///   on the two rledger surfaces agreeing.
    /// * That is exactly why #1985 survived: BQL netted by lot key and produced
    ///   a dangling negative position where reports produced the merged lot,
    ///   and no differential test could see it. The internal parity guard
    ///   (`query_report_realization_parity_test`) is what caught it.
    pub(super) fn reduce_average(&mut self, units: &Amount) -> Result<BookingResult, BookingError> {
        let (result, plan) = self.plan_average(units)?;
        self.commit_average(units, plan);
        Ok(result)
    }

    /// The read-only half of [`Self::reduce_average`]: the pool, its average,
    /// the basis taken and what remains, without touching a position.
    ///
    /// Split out so `try_reduce` previews an AVERAGE sale from `&self`, as it
    /// does every planned method. It used to preview by `self.clone().reduce()`:
    /// a copy of the account, the whole mutating reduction on it (the
    /// `retain`, the remainder lot and a `rebuild_index` of every cache), then
    /// the copy dropped. Booking previews every AVERAGE sale before applying
    /// it, so that was paid on every sale, and was a quarter of `rledger
    /// check` on the booking benchmark's 10K AVERAGE ledger. See
    /// [`Self::plan_from_lot`] for why the selection must not be duplicated
    /// into `try_reduce` instead.
    pub(super) fn plan_average(
        &self,
        units: &Amount,
    ) -> Result<(BookingResult, AveragePlan), BookingError> {
        let on_reduced_side = |p: &Position| on_average_reduced_side(p, units);
        let matching_slots: Vec<usize> = self
            .positions
            .iter_slots()
            .filter(|(_, p)| on_reduced_side(p))
            .map(|(i, _)| i)
            .collect();
        let matching: Vec<&Position> = matching_slots.iter().map(|&i| &self.positions[i]).collect();

        let (total_units, total_units_exact) =
            pool_units(matching.iter().copied()).ok_or_else(|| {
                BookingError::Overflow(OverflowError {
                    currency: units.currency.clone(),
                })
            })?;

        if total_units.is_zero() {
            return Err(BookingError::InsufficientUnits {
                currency: units.currency.clone(),
                requested: units.number.abs(),
                available: Decimal::ZERO,
            });
        }

        let reduction = units.number.abs();
        if reduction > total_units.abs() {
            return Err(BookingError::InsufficientUnits {
                currency: units.currency.clone(),
                requested: reduction,
                available: total_units.abs(),
            });
        }

        let avg = weighted_average_cost(&matching, total_units, total_units_exact)?;
        // The whole pool: what its lots cost, not the rounded average times
        // the units (#2417).
        // What the pool's lots cost, each at its exact total where kept.
        let pool_cost = self.pool_total(matching_slots.iter().copied());
        // Signed like the average, as `reduction × average` is (see
        // `take_basis`).
        let whole_pool = pool_cost
            .filter(|_| reduction == total_units.abs())
            .map(|t| t * total_units.signum());
        let cost_basis = avg
            .as_ref()
            .map(|(avg_cost, currency)| {
                whole_pool
                    .or_else(|| {
                        // A partial sale, rounded so the pool's remainder stays
                        // exact (see `fit_to_total`).
                        let basis = reduction.checked_mul(*avg_cost)?;
                        Some(pool_cost.map_or(basis, |pool| fit_to_total(pool, basis)))
                    })
                    .map(|n| Amount::new(n, currency.clone()))
                    .ok_or_else(|| {
                        BookingError::Overflow(OverflowError {
                            currency: currency.clone(),
                        })
                    })
            })
            .transpose()?;

        // Build a position of `number` units of the reduced currency at the
        // average cost (or costless if the lots had no cost).
        let at_avg_cost = |number: Decimal| -> Position {
            let amount = Amount::new(number, units.currency.clone());
            match &avg {
                Some((avg_cost, currency)) => {
                    Position::with_cost(amount, Cost::new(*avg_cost, currency.clone()))
                }
                None => Position::simple(amount),
            }
        };

        // A reduction under AVERAGE matches a SINGLE synthetic lot of the
        // reduced quantity at the average cost, not every underlying lot.
        // Returning the full lot set made the consumer (book.rs) expand the
        // reduction into one posting per lot and remove the entire position
        // (and book a garbage gain). The taken units carry the *inventory* sign
        // (`total_units.signum()`), matching the FIFO/ordered convention — so
        // covering a short (negative pool) yields a negative matched lot.
        let matched: MatchedLots = smallvec![at_avg_cost(reduction * total_units.signum())];

        // Checked before anything is removed (#2554). Exact when the pool
        // total is: a lot sold down below its resolution (`10 - 1e-28`) kept
        // the units it sold. A pool total that already rounded is booked as
        // #2363 decided, so only the range is checked then. And the running
        // total must stay in range, or `rebuild_index` below meets a total
        // `add` would have refused.
        let overflow = || {
            BookingError::Overflow(OverflowError {
                currency: units.currency.clone(),
            })
        };
        let new_units = if total_units_exact {
            crate::decimal::checked_add_exact(total_units, units.number)
        } else {
            total_units.checked_add(units.number)
        }
        .ok_or_else(overflow)?;
        if !self.exact_total_after_in_range(
            &units.currency,
            // The predicate that chose `matching_slots`, in O(1).
            |_, p| on_reduced_side(p),
            new_units,
        ) {
            return Err(overflow());
        }

        // The remainder (if non-zero) at the average cost, so a later
        // reduction sees the correct basis instead of a costless position.
        let remainder = (!new_units.is_zero()).then(|| {
            // It keeps what the pool cost less what this sale took, so the
            // sale that empties it takes exactly the rest (#2425).
            let rest = pool_cost
                .zip(cost_basis.as_ref())
                .and_then(|(pool, taken)| pool.checked_sub(taken.number * total_units.signum()));
            (at_avg_cost(new_units), rest)
        });

        let matched_basis = smallvec![cost_basis.as_ref().map(|b| b.number)];
        Ok((
            BookingResult {
                matched,
                cost_basis,
                matched_basis,
            },
            AveragePlan { remainder },
        ))
    }

    /// Apply an [`AveragePlan`] from [`Self::plan_average`] for `units`.
    ///
    /// The pool's lots go and the remainder comes back, each kept in the cost
    /// index as it moves. This used to `rebuild_index()` instead, re-hashing
    /// every lot of every commodity in the account into a fresh cost index on
    /// every AVERAGE sale (a tenth of `rledger check` on the booking
    /// benchmark's 10K AVERAGE ledger). The
    /// running totals ARE recomputed, as the rebuild did, because the rebuild
    /// also gave every currency's total the scale of the lots now held, which
    /// a running total need not have; skipping that would change what a
    /// later balance check prints. An account with an ordered index (one an
    /// ordered method reduced) still rebuilds: AVERAGE never builds one.
    fn commit_average(&mut self, units: &Amount, plan: AveragePlan) {
        // The reduced side, and any emptied lot of this currency; the other
        // side stays as it was.
        let gone = |p: &Position| {
            on_average_reduced_side(p, units)
                || (p.units.currency == units.currency && p.is_empty())
        };
        // Keeping the index in step is an AVERAGE fast path
        // (`FastPath::Average`); off, every sale rebuilds it, as before #3227.
        if !crate::fast_paths::on(FastPath::Average)
            || self.ordered_index.is_some()
            || !self.positions.is_owned()
        {
            self.positions.retain(|p| !gone(p));
            if let Some((remainder, rest)) = plan.remainder {
                let slot = self.positions.push_slot(remainder);
                self.set_lot_total(slot, rest);
            }
            self.rebuild_index();
            return;
        }
        let slots: SmallVec<[usize; 8]> = self
            .positions
            .iter_slots()
            .filter(|(_, p)| gone(p))
            .map(|(i, _)| i)
            .collect();
        for slot in slots {
            self.cost_index_remove(slot);
            self.positions.remove(slot);
        }
        if let Some((remainder, rest)) = plan.remainder {
            let key = super::cost_key(&remainder);
            let slot = self.positions.push_slot(remainder);
            self.set_lot_total(slot, rest);
            if let Some(key) = key
                && !self.indexless
            {
                self.scratch_record_bucket(&key);
                self.cost_index.push(key, slot);
            }
        }
        self.recompute_units_cache();
    }

    /// Collapse the cost-bearing lots of each POOL into a single
    /// weighted-average-cost lot, undated, carrying the pool's exact total
    /// cost. A pool is a commodity, a cost currency and a side (long or
    /// short). Cost-less (cash) positions are left untouched.
    ///
    /// This presents the realized balance of an AVERAGE-booked account, where
    /// the lots of one pool share one running cost. The journal keeps the
    /// real per-lot costs; only this view merges them (matching hledger's
    /// pool model). It is THE presentation of an AVERAGE account, used by
    /// every surface that shows one (#2543): `BALANCES`, `sum(position)`, the
    /// running `balance` column and `report balances`, through
    /// `rustledger_booking::present_inventory`.
    ///
    /// The cost currency is part of the pool: X held at a USD cost never pools
    /// with X at a EUR cost, there being no one average to give them. Such
    /// lots used to be left unmerged altogether, so the USD lots did not pool
    /// with one another either (#2543).
    ///
    /// The input must be REALIZED, its sales already taken by booking: the
    /// query executor replays an account's postings through the booking
    /// engine first (#2394). A negative lot is then a short and nothing else,
    /// and pooling it with the long lots is the netting AVERAGE booking does
    /// not do (#2393). This used to pool both sides, which a sum of postings
    /// needed, because there a sale is a negative lot at the pool's cost. On
    /// an account holding a long and a short that fabricated one lot nobody
    /// held: `-2 X {101}` and `3 X {102}` came out as `1 X {104}`.
    ///
    /// # Errors
    ///
    /// [`OverflowError`] when a side's lots sum outside `rust_decimal`'s
    /// range. The merged view is a realized balance, so a clamped total would
    /// be rendered as an exact position (#1863).
    pub fn merge_average(&mut self) -> Result<(), OverflowError> {
        // Keyed on the commodity, the cost currency and the sign of the lot's
        // units (`true` for the short side). A zero lot holds nothing (#2385)
        // and, alone in its pool, sums to zero and is removed; beside
        // non-zero lots it adds nothing to the average.
        let pool = |p: &Position| {
            p.cost.as_ref().map(|cost| {
                (
                    p.units.currency.clone(),
                    cost.currency.clone(),
                    p.units.number.is_sign_negative(),
                )
            })
        };
        let pools: std::collections::BTreeSet<(Currency, Currency, bool)> =
            self.positions.iter().filter_map(pool).collect();

        for key in pools {
            let on_side = |p: &Position| pool(p).as_ref() == Some(&key);
            let slots: Vec<usize> = self
                .positions
                .iter_slots()
                .filter(|(_, p)| on_side(p))
                .map(|(i, _)| i)
                .collect();
            // Carried onto the merged lot, so it keeps exact totals (#2425).
            let pool_cost = self.pool_total(slots.iter().copied());
            let (total_units, avg) = {
                let matching: Vec<&Position> = slots.iter().map(|&i| &self.positions[i]).collect();
                let (total_units, total_units_exact) = pool_units(matching.iter().copied())
                    .ok_or_else(|| OverflowError {
                        currency: key.0.clone(),
                    })?;
                let avg = if total_units.is_zero() {
                    None
                } else {
                    weighted_average_cost(&matching, total_units, total_units_exact)
                        .ok()
                        .flatten()
                };
                (total_units, avg)
            };

            // Couldn't average a non-zero position (a cost total past
            // `Decimal`'s range): leave its lots untouched rather than
            // corrupt them. One pool holds one cost currency, so a currency
            // mismatch no longer lands here.
            if !total_units.is_zero() && avg.is_none() {
                continue;
            }

            self.positions.retain(|p| !on_side(p));
            if let Some((avg_cost, cost_currency)) = avg {
                let slot = self.positions.push_slot(Position::with_cost(
                    Amount::new(total_units, key.0.clone()),
                    Cost::new(avg_cost, cost_currency),
                ));
                self.set_lot_total(slot, pool_cost);
            }
        }
        self.rebuild_index();
        Ok(())
    }

    /// What `{*}` would merge, computed from `&self`.
    ///
    /// The selection half of [`Self::reduce_merge`], split out so the pool cost
    /// can be known WITHOUT building it (#2068). `reduce_merge` is the only
    /// mutating caller and it goes through here, so there is one implementation
    /// of "which lots merge and at what average" — the duplication that the
    /// plan/commit split (#2061) exists to prevent.
    ///
    /// `pool` is `None` when the matched lots carry no cost, which is
    /// `reduce_merge`'s AVERAGE fallback rather than an error.
    fn plan_merge(&self, units: &Amount) -> Result<MergePlan, BookingError> {
        // Only merge lots with opposite sign (same as other reduce methods).
        // This prevents accidentally netting long and short positions.
        //
        // And only lots held at cost (#2396): a cost-less position has no
        // basis to merge into the pool. Counted in, it diluted the average as
        // if it cost nothing (10 at 100 plus 10 cost-less units merged to 20
        // at 50) and gave those units a cost they never had. They stay as
        // they are, as `matches_cost_spec` leaves them for every other method.
        let matching: Vec<(usize, &Position)> = self
            .positions
            .iter_slots()
            .filter(|(_, p)| {
                p.units.currency == units.currency
                    && p.cost.is_some()
                    && !p.is_empty()
                    && p.units.number.is_sign_positive() != units.number.is_sign_positive()
            })
            .collect();

        if matching.is_empty() {
            return Err(BookingError::InsufficientUnits {
                currency: units.currency.clone(),
                requested: units.number.abs(),
                available: Decimal::ZERO,
            });
        }

        // Checked, like the other two callers. This used `Decimal`'s `Sum`,
        // which panics on overflow ("Addition overflowed"). It is not reachable
        // through the pipeline today, because `Inventory::add` refuses a lot that
        // would carry the running total out of range, but it was the one AVERAGE
        // total computed differently from the rest.
        let (total_units, total_units_exact) = pool_units(matching.iter().map(|(_, p)| *p))
            .ok_or_else(|| {
                BookingError::Overflow(OverflowError {
                    currency: units.currency.clone(),
                })
            })?;
        let reduction = units.number.abs();

        if reduction > total_units.abs() {
            return Err(BookingError::InsufficientUnits {
                currency: units.currency.clone(),
                requested: reduction,
                available: total_units.abs(),
            });
        }

        let matching_refs: Vec<&Position> = matching.iter().map(|(_, p)| *p).collect();
        let pool = weighted_average_cost(&matching_refs, total_units, total_units_exact)?
            .map(|(number, currency)| Amount::new(number, currency));

        Ok(MergePlan {
            matching_indices: matching.iter().map(|(i, _)| *i).collect(),
            total_units,
            total_units_exact,
            pool,
            total_cost: self.pool_total(matching.iter().map(|(i, _)| *i)),
        })
    }

    /// The per-unit pool cost `{*}` would produce here, without producing it.
    ///
    /// `Ok(None)` means there is no pool cost to compare against — cost-less
    /// lots, where `{*}` degrades to AVERAGE. Errors are the ones the reduction
    /// itself would raise (no matching lots, insufficient units); a caller
    /// checking a precondition should let the reduction report them rather than
    /// pre-empting it, so that one function keeps owning the message.
    ///
    /// Exists so `BookingEngine::apply` can verify a carried `{*}` against the
    /// cost booking recorded BEFORE the merge mutates anything (#2068).
    pub fn merged_pool_cost(&self, units: &Amount) -> Result<Option<Amount>, BookingError> {
        Ok(self.plan_merge(units)?.pool)
    }

    /// The pool an AVERAGE or `{*}` reduction of `units` draws from, summed
    /// exactly: `(units, total cost)`, each signed like the pool's lots
    /// (#2603).
    ///
    /// The pool is the one both reductions take: the lots of `units.currency`
    /// held at cost on the side the reduction faces, as AVERAGE's reduction
    /// and `{*}`'s merge select them. A lot's cost is its kept exact total where
    /// there is one (#2425), else `units × per-unit`, and the sums are taken in
    /// `BigDecimal`, so neither rounds. The average cost is `total / units`, a
    /// quotient the caller compares against without dividing.
    ///
    /// `None` when that side holds no lot at cost: nothing to compare against.
    #[must_use]
    pub fn reduction_pool_exact(
        &self,
        units: &Amount,
    ) -> Option<(bigdecimal::BigDecimal, bigdecimal::BigDecimal)> {
        use crate::decimal::to_bigdecimal;
        let mut pool_units = bigdecimal::BigDecimal::from(0);
        let mut pool_total = bigdecimal::BigDecimal::from(0);
        let mut any = false;
        for (idx, p) in self.positions.iter_slots() {
            let Some(cost) = p.cost.as_ref() else {
                continue;
            };
            if p.units.currency != units.currency
                || p.is_empty()
                || p.units.number.is_sign_positive() == units.number.is_sign_positive()
            {
                continue;
            }
            any = true;
            pool_units += to_bigdecimal(p.units.number);
            pool_total += match self.positions.total(idx) {
                Some(total) => to_bigdecimal(total),
                None => to_bigdecimal(p.units.number) * to_bigdecimal(cost.number),
            };
        }
        any.then_some((pool_units, pool_total))
    }

    /// Cost merge `{*}`: merge all lots of the currency into a single
    /// weighted-average-cost lot, then reduce from it.
    ///
    /// Example: 10 AAPL {150 USD} + 10 AAPL {160 USD} merged = 20 AAPL {155 USD}.
    /// Reducing 5 AAPL {*} takes 5 from the merged 20 AAPL {155 USD} lot.
    pub(super) fn reduce_merge(&mut self, units: &Amount) -> Result<BookingResult, BookingError> {
        let plan = self.plan_merge(units)?;
        let MergePlan {
            matching_indices,
            total_units,
            total_units_exact,
            pool: Some(pool),
            total_cost,
        } = plan
        else {
            // Cost-less lots: there is no pool to build (`plan_merge` says so),
            // so `{*}` degrades to AVERAGE, exactly as before the plan split.
            return self.reduce_average(units);
        };
        let reduction = units.number.abs();
        let (avg_cost, cost_currency) = (pool.number, pool.currency);
        // As in `reduce_average`: the remainder exact when the pool total is,
        // and the account's exact total in range (#2554).
        let overflow = || {
            BookingError::Overflow(OverflowError {
                currency: units.currency.clone(),
            })
        };
        let remaining = if total_units_exact {
            crate::decimal::checked_add_exact(total_units, units.number)
        } else {
            total_units.checked_add(units.number)
        }
        .ok_or_else(overflow)?;
        if !self.exact_total_after_in_range(
            &units.currency,
            |i, _| matching_indices.contains(&i),
            remaining,
        ) {
            return Err(overflow());
        }

        // The whole pool: what its lots cost, not the rounded average times
        // the units (#2417).
        let whole_pool = total_cost
            .filter(|_| reduction == total_units.abs())
            .map(|t| t * total_units.signum());
        let cost_basis = Some(Amount::new(
            match whole_pool {
                Some(total) => total,
                None => reduction
                    .checked_mul(avg_cost)
                    .map(|basis| total_cost.map_or(basis, |pool| fit_to_total(pool, basis)))
                    .ok_or_else(|| {
                        BookingError::Overflow(OverflowError {
                            currency: cost_currency.clone(),
                        })
                    })?,
            },
            cost_currency.clone(),
        ));

        // Return a single synthetic matched position representing the merged lot.
        // This prevents the booking engine from expanding the posting into multiple
        // postings (one per original lot), which would be incorrect for {*}.
        let make_avg_cost = || Cost {
            number: avg_cost,
            currency: cost_currency.clone(),
            date: None,
            label: None,
        };

        let matched: MatchedLots = smallvec![Position::with_cost(
            Amount::new(units.number.abs(), units.currency.clone()),
            make_avg_cost(),
        )];

        // Remove all matching lots of this currency
        self.positions
            .retain_slots(|slot, _| !matching_indices.contains(&slot));

        // Add back a single merged lot with the remainder
        if !remaining.is_zero() {
            let slot = self.positions.push_slot(Position::with_cost(
                Amount::new(remaining, units.currency.clone()),
                make_avg_cost(),
            ));
            // As `reduce_average`: the remainder keeps the rest of the pool's
            // cost (#2425).
            let rest = total_cost
                .zip(cost_basis.as_ref())
                .and_then(|(pool, taken)| pool.checked_sub(taken.number * total_units.signum()));
            self.set_lot_total(slot, rest);
        }

        self.rebuild_index();

        let matched_basis = smallvec![cost_basis.as_ref().map(|b| b.number)];
        Ok(BookingResult {
            matched,
            cost_basis,
            matched_basis,
        })
    }

    /// NONE booking: reduce without matching lots.
    pub(super) fn reduce_none(&mut self, units: &Amount) -> Result<BookingResult, BookingError> {
        // For NONE booking, we just reduce the total without caring about lots
        let total_units = self.units(&units.currency);

        // Check we have enough in the right direction
        if total_units.signum() == units.number.signum() || total_units.is_zero() {
            // This is an augmentation, not a reduction - just add it
            self.add(Position::simple(units.clone()))?;
            return Ok(BookingResult {
                matched: SmallVec::new(),
                cost_basis: None,
                matched_basis: SmallVec::new(),
            });
        }

        let mut available = total_units.abs();
        let requested = units.number.abs();

        if requested >= available {
            // About to short what is left over (or to drain it all), and the
            // cached total is allowed to round (#2363): lots summing to
            // `...169.6` cached as `...170` shorted against the wrong number,
            // or reported a shortfall NONE never has (#2554 review). So the
            // lots are recounted exactly, here only.
            let exact: bigdecimal::BigDecimal = self
                .positions
                .iter()
                .filter(|p| p.units.currency == units.currency)
                .map(|p| crate::to_bigdecimal(p.units.number))
                .sum();
            if exact.sign() != crate::to_bigdecimal(total_units).sign() {
                // The cache had drifted across zero: by the exact total the
                // account holds nothing on the side this sells from, so the
                // posting is an augmentation, as the branch above books it.
                self.add(Position::simple(units.clone()))?;
                return Ok(BookingResult {
                    matched: SmallVec::new(),
                    cost_basis: None,
                    matched_basis: SmallVec::new(),
                });
            }
            let exact_available = exact.abs();
            if exact_available >= crate::to_bigdecimal(requested)
                && exact.sign() == crate::to_bigdecimal(total_units).sign()
            {
                // Enough is held: a plain drain, which books exactly whether or
                // not the account's total has a `Decimal` form. Not a short.
                available = requested;
            } else if exact != crate::to_bigdecimal(total_units) {
                // A short against a wrong cache: it needs the exact total, and
                // one no `Decimal` holds cannot be shorted against.
                // (When the cache is right it is kept, for its scale: the
                // widest seen, which is what the short has always carried.)
                available = crate::decimal::decimal_from_big_exact(&exact)
                    .filter(|net| net.signum() == total_units.signum())
                    .ok_or_else(|| {
                        BookingError::Overflow(OverflowError {
                            currency: units.currency.clone(),
                        })
                    })?
                    .abs();
            }
        }

        if requested > available {
            // NONE performs no booking, so shorts are always allowed —
            // matching beancount's NONE semantics and NONECorrect.tla. This
            // arm previously returned InsufficientUnits, which made the
            // outcome depend on whether zero was crossed in one step (0 → -2
            // was allowed above; +1 → -1 was rejected here). Found by the
            // TLA+ behavior-replay suite (#1686): consume everything
            // available, then carry the remainder as a negative (short)
            // simple position.
            let sign = units.number.signum();
            // Exact, and computed before anything is consumed: `MAX - 0.48`
            // rounds to `MAX`, which would short `0.48` more than the posting
            // sold (#2554). (The `add` of the short below can still fail after
            // the drain has committed -- a pre-existing gap `apply`'s undo log
            // covers, not something this check closes.)
            let short =
                crate::decimal::checked_sub_exact(requested, available).ok_or_else(|| {
                    BookingError::Overflow(OverflowError {
                        currency: units.currency.clone(),
                    })
                })?;
            let consumed = Amount::new(available * sign, units.currency.clone());
            let result = self.reduce_ordered_in(
                &consumed,
                &CostSpec::default(),
                LotOrder::Date,
                LotScope::Any,
                Among::ALL,
            )?;
            self.add(Position::simple(Amount::new(
                short * sign,
                units.currency.clone(),
            )))?;
            return Ok(result);
        }

        // Reduce positions proportionally (simplified: just reduce first matching)
        self.reduce_ordered_in(
            units,
            &CostSpec::default(),
            LotOrder::Date,
            LotScope::Any,
            Among::ALL,
        )
    }

    /// Reduce from a specific lot.
    pub(super) fn plan_from_lot(
        &self,
        idx: usize,
        units: &Amount,
    ) -> Result<(BookingResult, Decimal), BookingError> {
        let pos = &self.positions[idx];
        let available = pos.units.number.abs();
        let requested = units.number.abs();

        if requested > available {
            return Err(BookingError::InsufficientUnits {
                currency: units.currency.clone(),
                requested,
                available,
            });
        }

        // Calculate cost basis: the lot's exact total when this empties it
        // (#2425), else `requested × per-unit`.
        let cost_basis = pos
            .cost
            .as_ref()
            .map(|c| {
                self.take_basis(idx, requested)
                    .map(|n| Amount::new(n, c.currency.clone()))
                    .ok_or_else(|| {
                        BookingError::Overflow(OverflowError {
                            currency: c.currency.clone(),
                        })
                    })
            })
            .transpose()?;

        // Record matched
        let (matched, _) = pos.split(requested * pos.units.number.signum());

        // Python scale rule, same as `Inventory::add` — see
        // `crate::decimal::add_python_scale`. A reduction that brings a lot
        // through zero would otherwise drop the scale here while `add` kept
        // it, so the same lot would render differently depending on whether
        // it was last touched by an add or a reduce.
        //
        // Exact: a lot of `MAX` sold down by `0.48` rounds back to `MAX` and
        // keeps the units it sold (#2554). And the currency's running total
        // must stay in range, or `commit_from_lot` cannot apply it.
        let overflow = || {
            BookingError::Overflow(OverflowError {
                currency: units.currency.clone(),
            })
        };
        let new_units =
            crate::decimal::checked_add_exact_python_scale(pos.units.number, units.number)
                .ok_or_else(overflow)?;
        if !self.net_stays_in_range(units) {
            return Err(overflow());
        }

        Ok((
            BookingResult {
                matched: smallvec![matched],
                matched_basis: smallvec![cost_basis.as_ref().map(|b| b.number)],
                cost_basis,
            },
            new_units,
        ))
    }

    /// The mutating half of a reduction from one lot, applying a
    /// [`Self::plan_from_lot`] result.
    ///
    /// Keeps the incremental cache maintenance the single-lot path always
    /// had: a full `rebuild_index` here would be O(lots) on the commit path
    /// that this split is meant to keep cheap.
    fn commit_from_lot(&mut self, idx: usize, units: &Amount, new_units: Decimal) {
        let currency = self.positions[idx].units.currency.clone();
        let new_pos = Position {
            units: Amount::new(new_units, currency.clone()),
            cost: self.positions[idx].cost.clone(),
        };
        // Drop the old classification before overwriting: a reduction can take
        // a lot through zero and flip its sign bucket.
        self.sign_index_bump(idx, -1);
        self.retotal_after_take(idx, new_units);
        self.positions[idx] = new_pos;
        self.sign_index_bump(idx, 1);

        // Update units cache incrementally (units.number is negative for
        // reductions). `plan_from_lot` proved the sum in range (`net_stays_in_range`),
        // so the unchecked addition cannot panic.
        if let Some(stats) = self.units_cache.get_mut(&currency) {
            stats.total = crate::decimal::add_python_scale(stats.total, units.number);
        }

        // Remove if empty, then repair `simple_index`.
        if self.positions[idx].is_empty() {
            self.sign_index_bump(idx, -1);
            self.cost_index_remove(idx);
            self.positions.remove(idx);

            // Removing shifts every later position down one, so the stored
            // indices past `idx` are now off by one. Patch the MAP rather than
            // rescanning the positions to rebuild it.
            //
            // `simple_index` holds at most one entry per currency — cost-less
            // lots of a currency merge into a single lot — so this is O(number
            // of currencies), against O(lots) for the rescan it replaces. On
            // an investment account, where every lot carries a cost and the
            // map is EMPTY, the rescan walked the entire lot list to find
            // nothing at all; it grew 164x for 10x the input on the
            // `investment` profiling shape.
            //
            // Nothing shifted: removal leaves a tombstone, so every
            // surviving lot keeps its slot. Only the entry naming the removed
            // lot has to go. It names a lot only if that lot is cost-less.
            // Since #2396 a cost spec, even `{}`, no longer matches one, so
            // STRICT never drains one here; the clear stays because it is the
            // invariant `simple_index` needs, whoever empties the lot.
            //
            // Before tombstones this also decremented the later entries to
            // follow the shift. Keeping that now would renumber indices that
            // did not move, pointing `add`'s merge at a tombstone — which is
            // exactly what `removing_a_lot_repairs_the_index_of_a_later_cost_less_lot`
            // caught.
            self.units_cache
                .values_mut()
                .filter(|stats| stats.simple_slot == Some(idx))
                .for_each(|stats| stats.simple_slot = None);
        }
    }
}

#[cfg(test)]
mod reduction_tests {
    //! Direct unit tests for the read-only `try_reduce_*` booking paths.
    //!
    //! These pin exact cost-basis, lot selection, and guard behavior so
    //! the lot-reduction mutants surfaced by the #1309 audit are killed
    //! (the public mutating `reduce_*` path was covered indirectly, but
    //! the `try_reduce_*` preview path had no direct assertions).
    use super::{Among, LotOrder};
    use crate::{Amount, BookingMethod, Cost, CostSpec, Inventory, Position, naive_date};
    use rust_decimal::Decimal;
    use rust_decimal_macros::dec;

    fn d(n: i64) -> Decimal {
        Decimal::from(n)
    }

    /// A cost-bearing lot of `units` STK at `cost` USD, dated 2024-01-`day`.
    fn lot(units: i64, cost: i64, day: u32) -> Position {
        Position::with_cost(
            Amount::new(d(units), "STK"),
            Cost::new(d(cost), "USD").with_date(naive_date(2024, 1, day).unwrap()),
        )
    }

    /// A multi-lot reduction removes what it drained, and nothing else.
    ///
    /// `commit_updates` used to `retain(|p| !p.is_empty())` over the whole
    /// inventory, so any reduction that crossed two lots also swept away every
    /// unrelated zero-unit position as a side effect. Zero-unit lots are not
    /// scrap: `Inventory::len` counts them and `currency_accounts` branches on
    /// `len() == 1`, so sweeping them changed what other surfaces reported
    /// depending on whether a reduction happened to be multi-lot.
    #[test]
    fn a_multi_lot_reduction_leaves_unrelated_empty_lots_alone() {
        let mut inv = mk([lot(10, 100, 1), lot(10, 200, 2)]);
        // An unrelated zero-unit position in another commodity. Netted to
        // zero rather than added as zero: `add` drops a zero-unit position
        // outright, so the only way one exists is a cost-less lot merging
        // through zero — which is exactly the case `Inventory::len`'s contract
        // is about.
        inv.add(Position::simple(Amount::new(d(5), "ZERO")))
            .expect("fixture fits in Decimal");
        inv.add(Position::simple(Amount::new(d(-5), "ZERO")))
            .expect("fixture fits in Decimal");
        let before = inv.len();

        // Cross both STK lots, draining the first.
        inv.reduce(
            &Amount::new(d(-15), "STK"),
            Some(&CostSpec::default()),
            BookingMethod::Fifo,
        )
        .expect("15 of 20 units are there");

        assert_eq!(
            inv.len(),
            before - 1,
            "exactly the drained lot should be gone: the untouched zero-unit \
             position is not this reduction's business",
        );
    }

    /// Insufficiency outranks overflow, as it did before the walk was made lazy.
    #[test]
    fn insufficient_units_are_reported_even_when_the_basis_would_overflow() {
        // A lot whose cost basis cannot be represented, and a reduction asking
        // for more units than exist.
        let huge = Decimal::MAX / d(2);
        let mut inv = Inventory::new();
        inv.add(Position::with_cost(
            Amount::new(d(10), "STK"),
            Cost::new(huge, "USD").with_date(naive_date(2024, 1, 1).unwrap()),
        ))
        .expect("fixture fits in Decimal");

        let err = inv
            .plan_ordered(
                &Amount::new(d(-99), "STK"),
                &CostSpec::default(),
                LotOrder::Date,
                Among::ALL,
            )
            .expect_err("99 units are not there");
        assert!(
            matches!(err, crate::BookingError::InsufficientUnits { .. }),
            "the shortfall is the actionable error, not the arithmetic it would \
             have done on the way: {err:?}",
        );
    }

    /// HIFO takes costed lots before cost-less ones.
    ///
    /// A cost-less lot has no cost to compare, and an empty cost spec matches
    /// it, so it is a candidate. The scan this replaced counted it as zero
    /// before reversing, which put it last; ordering on `Option<Decimal>`
    /// would put it FIRST, because `None` sorts before `Some`. Same lots,
    /// opposite lot chosen.
    #[test]
    fn hifo_takes_costed_lots_before_costless_ones() {
        let mut inv = Inventory::new();
        inv.add(Position::simple(Amount::new(d(10), "STK")))
            .expect("fixture fits in Decimal");
        inv.add(lot(10, 100, 1)).expect("fixture fits in Decimal");

        let result = inv
            .reduce(
                &Amount::new(d(-5), "STK"),
                Some(&CostSpec::default()),
                BookingMethod::Hifo,
            )
            .expect("5 of 20 units are there");

        assert_eq!(
            result.matched[0].cost.as_ref().map(|c| c.number),
            Some(d(100)),
            "the 100 USD lot outranks the cost-less one",
        );
        assert_eq!(
            result.cost_basis.map(|b| b.number),
            Some(d(500)),
            "and the basis comes from it",
        );
    }

    /// The ordered index selects exactly what the scan selects (#2083).
    ///
    /// `plan_ordered` used to sort every matching lot on every call; it now
    /// walks a maintained (date, slot) index and stops once the reduction is
    /// covered. That is only sound if the index reproduces the scan's order
    /// exactly — including the stable-sort tiebreak, `None` dates sorting
    /// first, and lots added out of date order — so this runs both paths over
    /// the same inventory and compares.
    ///
    /// Clearing `ordered_index` is what forces the scan: an empty index is
    /// how a shared snapshot looks, and the fallback exists for exactly that.
    ///
    /// What this does NOT check is whether the ORDER is the right one. Both
    /// sides call `order_key`, so reversing it moves them together and this
    /// test stays green — verified by mutating it. The orderings themselves
    /// are pinned by the method tests (`test_hifo_reduces_highest_cost_first`,
    /// `test_fifo_respects_dates` and their neighbors), which is the division
    /// of labor: those say what order a method takes lots in, this says the
    /// index reproduces whatever that order is.
    #[test]
    fn the_ordered_index_selects_what_the_scan_selects() {
        // Deliberately awkward: out-of-order dates, a duplicate date, a
        // date-less lot, a second currency, and a cost-less lot.
        let mut inv = Inventory::new();
        for lot in [
            lot(10, 100, 5),
            lot(10, 101, 2),
            lot(10, 102, 9),
            lot(10, 103, 2),
            Position::with_cost(Amount::new(d(10), "STK"), Cost::new(d(104), "USD")),
            Position::with_cost(Amount::new(d(10), "OTH"), Cost::new(d(105), "USD")),
            Position::simple(Amount::new(d(10), "STK")),
        ] {
            inv.add(lot).expect("fixture fits in Decimal");
        }

        let specs = [
            CostSpec::default(),
            CostSpec {
                number: Some(crate::CostNumber::PerUnit { value: d(101) }),
                currency: Some("USD".into()),
                ..CostSpec::default()
            },
            CostSpec {
                date: Some(naive_date(2024, 1, 2).unwrap()),
                ..CostSpec::default()
            },
        ];

        for order in [
            LotOrder::Date,
            // LIFO's ordering. It used to be `(Date, reverse: true)`; the
            // direction moved into the key so the slot tiebreak stops being
            // reversed with it (#2115).
            LotOrder::DateDescending,
            // HIFO: the cost ordering added in #2091. Its tiebreak has to match
            // the `sort_by_key(Reverse(cost))` it replaced — stable, so equal
            // costs stayed in ascending slot order.
            LotOrder::CostDescending,
        ] {
            for spec in &specs {
                {
                    for take in [1i64, 15, 45] {
                        let units = Amount::new(d(-take), "STK");

                        // Build it explicitly: `reduce` is what normally triggers
                        // the build, and calling `plan_ordered` directly would
                        // otherwise leave the index empty and compare the scan
                        // against itself. That vacuous version of this test passed
                        // against a deliberately reversed tiebreak.
                        let mut indexing = inv.clone();
                        indexing.build_ordered_index(order);
                        assert!(
                            indexing.ordered_index.is_some(),
                            "the fixture must produce an index, or this test compares \
                         the scan against itself",
                        );
                        let indexed = indexing.plan_ordered(&units, spec, order, Among::ALL);

                        let mut scanning = inv.clone();
                        scanning.ordered_index = None;
                        let scanned = scanning.plan_ordered(&units, spec, order, Among::ALL);

                        match (indexed, scanned) {
                            (Ok((a_result, a_updates)), Ok((b_result, b_updates))) => {
                                assert_eq!(
                                    a_updates, b_updates,
                                    "index and scan chose different lots for {spec:?} \
                                 take={take}",
                                );
                                assert_eq!(
                                    a_result.cost_basis, b_result.cost_basis,
                                    "index and scan disagree on cost basis for {spec:?} \
                                 take={take}",
                                );
                            }
                            (Err(a), Err(b)) => assert_eq!(
                                a.to_string(),
                                b.to_string(),
                                "index and scan report different errors for {spec:?} \
                             take={take}",
                            ),
                            (a, b) => panic!(
                                "index and scan disagree on success for {spec:?} \
                             order={order:?} take={take}: {a:?} vs {b:?}"
                            ),
                        }
                    }
                }
            }
        }
    }

    fn mk(lots: impl IntoIterator<Item = Position>) -> Inventory {
        let mut i = Inventory::new();
        for l in lots {
            i.add(l).expect("fixture fits in Decimal");
        }
        i
    }

    fn sell_stk(n: i64) -> Amount {
        Amount::new(d(-n), "STK")
    }

    /// A 3-unit lot bought for 500: per-unit 500/3, which `Decimal` rounds.
    fn total_lot(units: i64, total: i64) -> (Position, Decimal) {
        let per_unit = d(total) / d(units.abs());
        (
            Position::with_cost(
                Amount::new(d(units), "STK"),
                Cost::new(per_unit, "USD").with_date(naive_date(2024, 1, 1).unwrap()),
            ),
            d(total) * d(units.signum()),
        )
    }

    fn inv_with_total(units: i64, total: i64) -> Inventory {
        let (lot, exact) = total_lot(units, total);
        let mut i = Inventory::new();
        i.add_with_total(lot, Some(exact))
            .expect("fixture fits in Decimal");
        i
    }

    fn basis_of(r: &super::BookingResult) -> Decimal {
        r.cost_basis.as_ref().expect("a costed match").number
    }

    /// A lot bought as `{{500 USD}}` and sold whole takes 500, not `3 ×
    /// 166.66…67` (#2425), under every method that can take it.
    #[test]
    fn a_whole_total_cost_lot_is_sold_at_its_total() {
        for method in [
            BookingMethod::Fifo,
            BookingMethod::Lifo,
            BookingMethod::Hifo,
            BookingMethod::Strict,
            BookingMethod::StrictWithSize,
            BookingMethod::Average,
        ] {
            let mut i = inv_with_total(3, 500);
            let r = i
                .reduce(&sell_stk(3), Some(&CostSpec::default()), method)
                .unwrap();
            assert_eq!(basis_of(&r), d(500), "{method:?}");
            assert_eq!(r.matched_basis.as_slice(), &[Some(d(500))], "{method:?}");
        }
        // Rounding is the whole point: the per-unit cost cannot give 500.
        assert_ne!(d(3) * (d(500) / d(3)), d(500));
    }

    /// Sold down, a lot's sales add up to exactly what it cost: a partial
    /// sale takes `units × per-unit`, fitted to the total, and the lot keeps
    /// the rest, which the sale that empties it takes (#2425).
    #[test]
    fn a_lot_sold_down_takes_exactly_its_total() {
        let per_unit = d(500) / d(3);
        let mut i = inv_with_total(3, 500);
        let spec = CostSpec::default();
        let first = i
            .reduce(&sell_stk(1), Some(&spec), BookingMethod::Fifo)
            .unwrap();
        // At the per-unit cost, fitted to the three-digit total: 25 decimals.
        assert_eq!(
            basis_of(&first),
            per_unit.round_dp(25),
            "a partial sale is at the per-unit cost, fitted to the total"
        );
        let rest = i
            .reduce(&sell_stk(2), Some(&spec), BookingMethod::Fifo)
            .unwrap();
        assert_eq!(basis_of(&rest), d(500) - basis_of(&first));
        assert_eq!(basis_of(&first) + basis_of(&rest), d(500));
        assert!(i.is_empty());
    }

    /// Sold down in takes of any size, the lot realizes exactly its total:
    /// 19 units bought for 55505, sold in several ways.
    #[test]
    fn any_sell_down_realizes_exactly_the_total() {
        // `1 + 1 + 17` is the hard one: 55505 less one sale at the per-unit
        // cost needs 30 digits, unless the partial basis is fitted to the
        // total (`fit_to_total`).
        for takes in [vec![18, 1], vec![16, 2, 1], vec![1, 1, 17], vec![9, 9, 1]] {
            let mut i = inv_with_total(19, 55505);
            let mut sum = Decimal::ZERO;
            for &take in &takes {
                let r = i
                    .reduce(
                        &sell_stk(take),
                        Some(&CostSpec::default()),
                        BookingMethod::Fifo,
                    )
                    .unwrap();
                sum += basis_of(&r);
            }
            assert_eq!(sum, d(55505), "{takes:?}");
        }
    }

    /// A negative cost (E4005, but still booked) keeps its sign: the basis
    /// of a sale is signed like the per-unit cost, as `take × per-unit` is,
    /// so selling the whole lot takes -500, not +500 (which flipped the gain).
    /// Whole and partial, lot and pool.
    #[test]
    fn a_negative_cost_lot_keeps_its_sign() {
        let per_unit = d(-500) / d(3);
        let negative_lot = || {
            let mut i = Inventory::new();
            i.add_with_total(
                Position::with_cost(
                    Amount::new(d(3), "STK"),
                    Cost::new(per_unit, "USD").with_date(naive_date(2024, 1, 1).unwrap()),
                ),
                Some(d(-500)),
            )
            .unwrap();
            i
        };
        let spec = CostSpec::default();
        for method in [BookingMethod::Fifo, BookingMethod::Average] {
            let whole = negative_lot()
                .reduce(&sell_stk(3), Some(&spec), method)
                .unwrap();
            assert_eq!(basis_of(&whole), d(-500), "{method:?} whole");

            let mut i = negative_lot();
            let a = i.reduce(&sell_stk(1), Some(&spec), method).unwrap();
            let b = i.reduce(&sell_stk(2), Some(&spec), method).unwrap();
            assert!(basis_of(&a).is_sign_negative(), "{method:?} partial");
            assert_eq!(basis_of(&a) + basis_of(&b), d(-500), "{method:?} sold down");
        }
    }

    /// An AVERAGE sale on an inventory an ordered method already reduced
    /// keeps that method's ordered index in step: `commit_average` takes its
    /// rebuilding branch there, and the FIFO sale after it finds exactly the
    /// pool's remainder. On an index left without the remainder, that sale
    /// found only the short lot, which a sale does not take, and failed.
    #[test]
    fn an_average_sale_after_a_fifo_sale_keeps_the_ordered_index() {
        let spec = CostSpec::default();
        // A short lot on the other side keeps the currency in the index after
        // the pool's lots leave it.
        let mut i = mk([lot(2, 10, 1), lot(2, 30, 2), lot(-1, 50, 3)]);
        // Builds the date-ordered index; takes 1 of the 10 USD lot.
        let first = i
            .reduce(&sell_stk(1), Some(&spec), BookingMethod::Fifo)
            .unwrap();
        assert_eq!(basis_of(&first), d(10));
        // Pools the 3 long units left (70 USD) and leaves 2 at the average
        // cost; the short lot is not touched.
        let average = i
            .reduce(&sell_stk(1), Some(&spec), BookingMethod::Average)
            .unwrap();
        assert_eq!(i.len(), 2, "the pool's lots became one remainder");
        // Takes the remainder, whatever is left of the pool's 70 USD.
        let last = i
            .reduce(&sell_stk(2), Some(&spec), BookingMethod::Fifo)
            .unwrap();
        assert_eq!(basis_of(&average) + basis_of(&last), d(70));
        assert_eq!(i.len(), 1, "only the short lot is left: {i:?}");
        assert_eq!(i.units("STK"), d(-1));
    }

    /// The remainder an AVERAGE sale leaves is in the cost index, as every
    /// lot is: a lot bought later at exactly its cost merges into it (#2118)
    /// rather than standing beside it. `commit_average` pushes the remainder
    /// into the index itself instead of rebuilding it; a debug build also
    /// compares the index with a rebuilt one, a release build only has this.
    #[test]
    fn an_average_sales_remainder_merges_with_a_lot_at_its_cost() {
        let undated = |units: i64, cost: i64| {
            Position::with_cost(Amount::new(d(units), "STK"), Cost::new(d(cost), "USD"))
        };
        let mut i = mk([undated(1, 10), undated(1, 30)]);
        i.reduce(
            &sell_stk(1),
            Some(&CostSpec::default()),
            BookingMethod::Average,
        )
        .unwrap();
        // One unit left at the average, 20 USD; buy another at 20 USD.
        i.add(undated(1, 20)).unwrap();
        assert_eq!(i.len(), 1, "one lot of 2 STK at 20 USD: {i:?}");
        assert_eq!(i.units("STK"), d(2));
    }

    /// A short lot's total is signed like its units, and covering it takes
    /// the total as a magnitude.
    #[test]
    fn covering_a_whole_short_total_lot_takes_its_total() {
        let mut i = inv_with_total(-3, 500);
        let r = i
            .reduce(
                &Amount::new(d(3), "STK"),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            )
            .unwrap();
        assert_eq!(basis_of(&r), d(500));
    }

    /// Identical lots merge (#2118), and so do their totals.
    #[test]
    fn merged_identical_lots_keep_their_combined_total() {
        let mut i = inv_with_total(3, 500);
        let (lot, exact) = total_lot(3, 500);
        i.add_with_total(lot, Some(exact)).unwrap();
        assert_eq!(i.len(), 1, "the two lots are one position");
        let r = i
            .reduce(
                &sell_stk(6),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            )
            .unwrap();
        assert_eq!(basis_of(&r), d(1000));
    }

    /// A total is kept even when `units × per-unit` rounds to it:
    /// `19 × 2921.3157…895` rounds to exactly 55505, yet 18 and 1 sold
    /// separately must still add up to it.
    #[test]
    fn a_total_is_kept_even_when_the_rounded_product_matches_it() {
        assert_eq!(
            d(19) * (d(55505) / d(19)),
            d(55505),
            "the fixture's premise"
        );
        let mut i = inv_with_total(19, 55505);
        let spec = CostSpec::default();
        let a = i
            .reduce(&sell_stk(18), Some(&spec), BookingMethod::Fifo)
            .unwrap();
        let b = i
            .reduce(&sell_stk(1), Some(&spec), BookingMethod::Fifo)
            .unwrap();
        assert_eq!(basis_of(&a) + basis_of(&b), d(55505));
    }

    /// A rolled-back reduction restores the lot's total with its units, so
    /// a later sale of the whole lot still takes it exactly.
    #[test]
    fn a_rollback_restores_a_lots_total() {
        let mut i = inv_with_total(3, 500);
        i.begin_undo();
        i.reduce(
            &sell_stk(1),
            Some(&CostSpec::default()),
            BookingMethod::Fifo,
        )
        .unwrap();
        i.rollback_undo();
        let r = i
            .reduce(
                &sell_stk(3),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            )
            .unwrap();
        assert_eq!(basis_of(&r), d(500));
    }

    /// A pool holding a total-cost lot, sold down, long and short, under
    /// AVERAGE and `{*}`: the partial sale is at the average, the remainder
    /// keeps the rest of the pool's cost, and the last sale takes it (#2425).
    /// 3 for 500 and 4 at 200 pool at 1300/7, which does not terminate.
    #[test]
    fn a_pool_sold_down_takes_exactly_its_total() {
        for sign in [1, -1] {
            for (method, spec) in [
                (BookingMethod::Average, CostSpec::default()),
                (BookingMethod::Fifo, CostSpec::default().with_merge()),
            ] {
                let mut i = inv_with_total(3 * sign, 500);
                i.add(lot(4 * sign, 200, 2)).unwrap();
                let take = |n: i64| Amount::new(d(-n * sign), "STK");
                let a = i.reduce(&take(1), Some(&spec), method).unwrap();
                let b = i.reduce(&take(6), Some(&spec), method).unwrap();
                assert_eq!(
                    basis_of(&a) + basis_of(&b),
                    d(1300),
                    "{method:?} sign {sign}"
                );
                assert!(i.is_empty(), "{method:?} sign {sign}");
            }
        }
    }

    /// An exact-total lot merging into an identical plain lot keeps the
    /// combined total: the plain side counts at `units × per-unit`. 7 for
    /// 1300 twice over, once without its total: `7 × per-unit + 1300`, which
    /// is not `14 × per-unit`.
    #[test]
    fn an_exact_lot_merged_into_a_plain_one_keeps_its_total() {
        let (lot, exact) = total_lot(7, 1300);
        let per_unit = lot.cost.as_ref().unwrap().number;
        let expected = d(7) * per_unit + d(1300);
        assert_ne!(expected, d(14) * per_unit, "the fixture's premise");
        let mut i = Inventory::new();
        i.add(lot.clone()).unwrap();
        i.add_with_total(lot, Some(exact)).unwrap();
        let r = i
            .reduce(
                &sell_stk(14),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            )
            .unwrap();
        assert_eq!(basis_of(&r), expected);
    }

    /// `merge_average` carries the lots' exact totals onto the merged lot, and
    /// only this currency's costed lots: a sale of the merged lot takes it.
    #[test]
    fn merge_average_keeps_the_pools_exact_total() {
        let mut i = inv_with_total(3, 500);
        i.add(lot(4, 200, 2)).unwrap();
        i.add(Position::with_cost(
            Amount::new(d(5), "OTH"),
            Cost::new(d(7), "USD"),
        ))
        .unwrap();
        i.merge_average().unwrap();
        let r = i
            .reduce(
                &sell_stk(7),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            )
            .unwrap();
        assert_eq!(basis_of(&r), d(1300));
    }

    /// Selling a whole pool takes what its lots cost, not the rounded
    /// average times the units (#2417): 1 at 100 and 2 at 200 cost 500,
    /// where `3 × 166.66…67` is 500.00…01. A partial sale still takes the
    /// average, the only figure there is.
    #[test]
    fn a_whole_pool_sale_takes_the_lots_exact_cost() {
        let pool = || {
            let mut i = Inventory::new();
            i.add(lot(1, 100, 1)).expect("fixture fits in Decimal");
            i.add(lot(2, 200, 2)).expect("fixture fits in Decimal");
            i
        };
        for (method, spec) in [
            (BookingMethod::Average, CostSpec::default()),
            (BookingMethod::Fifo, CostSpec::default().with_merge()),
        ] {
            let whole = pool().reduce(&sell_stk(3), Some(&spec), method).unwrap();
            assert_eq!(
                whole.cost_basis.unwrap().number,
                d(500),
                "{method:?}: whole pool"
            );

            let part = pool().reduce(&sell_stk(2), Some(&spec), method).unwrap();
            let average = d(500) / d(3);
            // At the average, fitted to the pool's three-digit total so the
            // remainder stays exact (#2425): 25 decimals.
            assert_eq!(
                part.cost_basis.unwrap().number,
                (d(2) * average).round_dp(25),
                "{method:?}: a partial sale is priced at the average"
            );
        }
    }

    /// A cost-basis overflow part-way through a multi-lot reduction must leave
    /// the inventory untouched.
    ///
    /// `reduce_ordered` states the rule itself — "a failed reduction must
    /// leave the inventory untouched" — and enforced it for the sufficiency
    /// check, which runs up front. The overflow check did NOT get the same
    /// treatment: it lived inside the mutation loop, so a reduction that
    /// overflowed on the third lot returned `Err` with the first two already
    /// drained. The validator reduces against live `LedgerState` inventories,
    /// so that partial drain corrupts every later balance assertion on the
    /// account.
    ///
    /// Computing the whole plan before committing any of it makes the rule
    /// hold for both checks by construction.
    #[test]
    fn an_overflowing_multi_lot_reduction_leaves_the_inventory_untouched() {
        // Two lots whose combined cost basis cannot be represented: each is
        // two thirds of the range, so the first accumulates fine and the sum
        // overflows on the second.
        let huge = Decimal::MAX / Decimal::from(3) * Decimal::from(2);
        let mut inv = Inventory::new();
        for day in 1..=2 {
            let mut cost = Cost::new(huge, "USD");
            cost.date = naive_date(2024, 1, day);
            inv.add(Position::with_cost(Amount::new(Decimal::ONE, "AAPL"), cost))
                .expect("lots fit individually");
        }
        let before: Vec<Position> = inv.positions().cloned().collect();
        assert_eq!(before.len(), 2, "fixture must hold two distinct lots");

        let err = inv
            .reduce(
                &Amount::new(Decimal::from(-2), "AAPL"),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            )
            .expect_err("the combined cost basis overflows");
        assert!(
            matches!(err, super::BookingError::Overflow(_)),
            "expected an overflow, got {err:?}",
        );

        let after: Vec<Position> = inv.positions().cloned().collect();
        assert_eq!(
            after, before,
            "the failed reduction drained lots anyway — a partial mutation on \
             the error path is what this pins",
        );
    }

    fn try_reduce(inv: &Inventory, units: &Amount, method: BookingMethod) -> super::BookingResult {
        inv.try_reduce(units, Some(&CostSpec::default()), method)
            .expect("reduction should succeed")
    }

    fn basis(r: &super::BookingResult) -> Decimal {
        r.cost_basis.as_ref().expect("cost basis present").number
    }

    // ---- FIFO / LIFO ordered ------------------------------------------

    #[test]
    fn fifo_partial_multilot_cost_basis_and_order() {
        // 10 @ $100 (older), 10 @ $200 (newer); sell 15.
        let inv = mk([lot(10, 100, 1), lot(10, 200, 2)]);
        let r = try_reduce(&inv, &sell_stk(15), BookingMethod::Fifo);
        // FIFO: 10@100 + 5@200 = 1000 + 1000 = 2000.
        assert_eq!(basis(&r), dec!(2000));
        assert_eq!(r.matched.len(), 2);
        assert_eq!(r.matched[0].units.number.abs(), dec!(10));
        assert_eq!(r.matched[0].cost.as_ref().unwrap().number, dec!(100));
        assert_eq!(r.matched[1].units.number.abs(), dec!(5));
        assert_eq!(r.matched[1].cost.as_ref().unwrap().number, dec!(200));
    }

    #[test]
    fn lifo_takes_newest_lot_first() {
        let inv = mk([lot(10, 100, 1), lot(10, 200, 2)]);
        let r = try_reduce(&inv, &sell_stk(15), BookingMethod::Lifo);
        // LIFO: 10@200 + 5@100 = 2000 + 500 = 2500 (distinguishes the
        // `DateDescending` ordering from FIFO's 2000).
        assert_eq!(basis(&r), dec!(2500));
        assert_eq!(r.matched[0].cost.as_ref().unwrap().number, dec!(200));
    }

    /// Every ordered method breaks a tie the same way: the lot that appears
    /// FIRST in the file wins.
    ///
    /// This is the property a reversed walk silently broke. LIFO used to take
    /// the LAST of two same-date lots while FIFO and HIFO took the first,
    /// because `candidates.iter().rev()` reversed the slot tiebreak along with
    /// the sort key (#2115). Nothing caught it: the tiebreak is invisible to
    /// any assertion on units or total basis, so `test_hifo_with_tie_breaking`
    /// — whose whole subject is this — passed with the tiebreak reversed at
    /// every sort site, because all of its lots share one cost.
    ///
    /// Each case below ties on the key its OWN method sorts by, so the primary
    /// key cannot decide the outcome and only the tiebreak can. Asserting on
    /// the identity of the consumed lot rather than on its value is the point:
    /// consuming the wrong lot at the same total is exactly the failure that
    /// hides from a basis assertion.
    #[test]
    fn ordered_methods_break_ties_on_insertion_order() {
        // Same date, two costs. FIFO and LIFO both sort on date, so neither
        // can separate these by its primary key.
        for method in [BookingMethod::Fifo, BookingMethod::Lifo] {
            let inv = mk([lot(1, 10, 3), lot(1, 12, 3)]);
            let r = try_reduce(&inv, &sell_stk(1), method);
            assert_eq!(
                r.matched[0].cost.as_ref().unwrap().number,
                dec!(10),
                "{method:?} must consume the FIRST of two same-date lots, not the last",
            );
        }

        // Same cost, two dates. HIFO sorts on cost, so its primary key cannot
        // separate these.
        let inv = mk([lot(1, 11, 3), lot(1, 11, 4)]);
        let r = try_reduce(&inv, &sell_stk(1), BookingMethod::Hifo);
        assert_eq!(
            r.matched[0].cost.as_ref().unwrap().date,
            Some(naive_date(2024, 1, 3).unwrap()),
            "HIFO must consume the FIRST of two same-cost lots, not the last",
        );
    }

    /// A date-less lot is consumed LAST under LIFO, not first.
    ///
    /// `DateDescending` holds `Reverse<Option<NaiveDate>>`, so `None` — which
    /// normally sorts before every `Some` — lands at the END. That is where
    /// the reversed walk it replaced left date-less lots, so this is the half
    /// of the #2115 change that must NOT move.
    ///
    /// The distinction is one layer of nesting: `Option<Reverse<NaiveDate>>`
    /// is equally plausible to write and puts date-less lots FIRST. No other
    /// test separates the two. `the_ordered_index_selects_what_the_scan_selects`
    /// calls `order_key` on both sides, so it moves with any change to the
    /// key, and every other LIFO test uses dated lots only.
    #[test]
    fn lifo_takes_the_date_less_lot_last() {
        let mut inv = Inventory::new();
        // Date-less first in the file, so slot order alone would take it first
        // and cannot be what produces the expected answer.
        inv.add(Position::with_cost(
            Amount::new(d(10), "STK"),
            Cost::new(d(100), "USD"),
        ))
        .expect("fixture fits in Decimal");
        inv.add(lot(10, 200, 1)).expect("fixture fits in Decimal");

        let r = try_reduce(&inv, &sell_stk(15), BookingMethod::Lifo);
        assert_eq!(
            r.matched[0].cost.as_ref().unwrap().number,
            dec!(200),
            "LIFO must reach the DATED lot before the date-less one",
        );
        // 10 @200 then 5 @100 = 2500. Date-less-first would be 2000.
        assert_eq!(basis(&r), dec!(2500));
    }

    /// A lot acquired AFTER the index exists lands in LIFO order too.
    ///
    /// `ordered_index` is built on the first ordered reduction and then
    /// maintained by `ordered_index_insert` on every later `add`. Those are
    /// two different code paths and only the first one was covered:
    /// `the_ordered_index_selects_what_the_scan_selects` calls
    /// `build_ordered_index` directly, so it never exercises an incremental
    /// insert at all.
    ///
    /// The distinction matters most for `DateDescending`, where a newly
    /// acquired lot is the NEWEST and therefore belongs at the FRONT — the
    /// opposite end from where every ascending order puts it. An insert that
    /// appended would be invisible to FIFO and wrong for LIFO.
    #[test]
    fn lifo_orders_a_lot_added_after_the_index_was_built() {
        let mut inv = mk([lot(10, 100, 1), lot(10, 200, 2)]);

        // Forces the index to exist; 20 held, take 5 off the newest (day 2).
        let first = inv
            .reduce(&sell_stk(5), None, BookingMethod::Lifo)
            .expect("15 units remain");
        assert_eq!(first.matched[0].cost.as_ref().unwrap().number, dec!(200));

        // Acquired last, so LIFO must reach it FIRST — and it has to travel
        // to the front of a descending index to get there.
        inv.add(lot(10, 300, 3)).expect("fixture fits in Decimal");

        let r = inv
            .reduce(&sell_stk(10), None, BookingMethod::Lifo)
            .expect("25 units remain");
        assert_eq!(
            r.matched[0].cost.as_ref().unwrap().number,
            dec!(300),
            "a lot added after the index was built must still sort newest-first",
        );
        assert_eq!(basis(&r), dec!(3000));
    }

    /// Reordering INTERCHANGEABLE acquisitions does not change what is
    /// consumed.
    ///
    /// Two lots agreeing on commodity, cost, cost currency, date and label are
    /// interchangeable: no recorded attribute separates them, so `add` stores
    /// them as ONE position. That is what makes the outcome independent of the
    /// order they happen to be written in, and it is why a cost basis no
    /// longer depends on an editing accident (#2118).
    ///
    /// Before this rule, `A B C` and `A C B` disagreed by 50 USD of remaining
    /// basis on exactly these fixtures.
    ///
    /// Both code paths are exercised deliberately. `try_reduce` on a fresh
    /// inventory sorts a scanned list; a reduction after the index exists
    /// places later acquisitions through `ordered_index_insert`.
    #[test]
    fn interchangeable_lots_consume_independently_of_write_order() {
        let a = || lot(10, 10, 2);
        let b = || lot(10, 20, 2);
        let c = || lot(10, 10, 2);

        // A and C merge, so any ledger writing B after the first acquisition
        // holds the same two positions and consumes identically.
        let consumed = |lots: [Position; 3]| -> Vec<(Decimal, Decimal)> {
            let inv = mk(lots);
            assert_eq!(inv.len(), 2, "A and C are interchangeable: one position");
            try_reduce(&inv, &sell_stk(15), BookingMethod::Fifo)
                .matched
                .iter()
                .map(|m| (m.cost.as_ref().unwrap().number, m.units.number.abs()))
                .collect()
        };

        let after_first = [
            ("A B C", consumed([a(), b(), c()])),
            ("A C B", consumed([a(), c(), b()])),
            ("C A B", consumed([c(), a(), b()])),
            ("C B A", consumed([c(), b(), a()])),
        ];
        for (name, got) in &after_first {
            assert_eq!(
                got,
                &vec![(dec!(10), dec!(15))],
                "{name}: 15 units all come from the merged 10.00 position",
            );
        }

        // The same property through the MAINTAINED INDEX rather than the scan.
        let via_index = |lots: [Position; 3]| -> Vec<Decimal> {
            let mut inv = mk([lots[0].clone()]);
            inv.reduce(&sell_stk(1), None, BookingMethod::Fifo)
                .expect("one unit is there");
            for l in &lots[1..] {
                inv.add(l.clone()).expect("fixture fits in Decimal");
            }
            inv.reduce(&sell_stk(14), None, BookingMethod::Fifo)
                .expect("29 units remain")
                .matched
                .iter()
                .map(|m| m.cost.as_ref().unwrap().number)
                .collect()
        };
        assert_eq!(
            via_index([a(), b(), c()]),
            via_index([a(), c(), b()]),
            "the maintained index must order merged lots the same way the scan does",
        );

        // B written FIRST is distinguishable and legitimately differs: it is
        // not interchangeable with either of the others.
        for (name, lots) in [("B A C", [b(), a(), c()]), ("B C A", [b(), c(), a()])] {
            let inv = mk(lots);
            let got: Vec<Decimal> = try_reduce(&inv, &sell_stk(15), BookingMethod::Fifo)
                .matched
                .iter()
                .map(|m| m.cost.as_ref().unwrap().number)
                .collect();
            assert_eq!(
                got,
                vec![dec!(20), dec!(10)],
                "{name}: B first must be consumed first, got {got:?}",
            );
        }
    }

    #[test]
    fn fifo_single_lot_partial_cost_basis() {
        let inv = mk([lot(10, 100, 1)]);
        let r = try_reduce(&inv, &sell_stk(3), BookingMethod::Fifo);
        assert_eq!(basis(&r), dec!(300)); // 3 * 100
    }

    // ---- HIFO ---------------------------------------------------------

    #[test]
    fn hifo_takes_highest_cost_lot_first() {
        // costs 100, 300, 200 → HIFO order 300, 200, 100.
        let inv = mk([lot(10, 100, 1), lot(10, 300, 2), lot(10, 200, 3)]);
        let r = try_reduce(&inv, &sell_stk(15), BookingMethod::Hifo);
        // 10@300 + 5@200 = 3000 + 1000 = 4000.
        assert_eq!(basis(&r), dec!(4000));
        assert_eq!(r.matched[0].cost.as_ref().unwrap().number, dec!(300));
        assert_eq!(r.matched[1].cost.as_ref().unwrap().number, dec!(200));
    }

    // ---- AVERAGE ------------------------------------------------------

    #[test]
    fn average_cost_basis_partial() {
        // 10 @ $100, 30 @ $200 → 40 units, $7000 total, avg $175.
        let inv = mk([lot(10, 100, 1), lot(30, 200, 2)]);
        let r = try_reduce(&inv, &sell_stk(20), BookingMethod::Average);
        assert_eq!(basis(&r), dec!(3500)); // 20 * 175
    }

    #[test]
    fn average_reduce_exact_total_succeeds() {
        // Reducing exactly the held quantity must succeed (kills
        // `reduction > total` → `>=`/`==`).
        let inv = mk([lot(10, 100, 1), lot(30, 200, 2)]);
        let r = try_reduce(&inv, &sell_stk(40), BookingMethod::Average);
        assert_eq!(basis(&r), dec!(7000)); // 40 * 175
    }

    #[test]
    fn average_over_reduction_errors() {
        // Reducing more than held must error (kills `>` → `<`).
        let inv = mk([lot(10, 100, 1)]);
        let err = inv
            .try_reduce(
                &sell_stk(20),
                Some(&CostSpec::default()),
                BookingMethod::Average,
            )
            .unwrap_err();
        assert!(matches!(err, super::BookingError::InsufficientUnits { .. }));
    }

    // ---- Filter isolation (currency / sign) ---------------------------
    // One fixture per method: an unrelated OTH lot plus the real STK lot.
    // A correct reducer touches ONLY the real STK lot; the currency `==`
    // and the `&&` connecting it would pull OTH in (or drop the real
    // one), changing the basis. (A zero-units "empty" lot is intentionally
    // NOT added here: `Inventory::add` drops empty positions on insert, so
    // the `!is_empty()` filter clause is unreachable for add-built
    // inventories and can't be exercised this way.)

    fn isolation_inv() -> Inventory {
        let mut i = Inventory::new();
        i.add(Position::with_cost(
            Amount::new(dec!(10), "OTH"), // different currency: must be ignored
            Cost::new(dec!(888), "USD").with_date(naive_date(2024, 1, 1).unwrap()),
        ))
        .expect("fixture fits in Decimal");
        i.add(lot(10, 100, 2)).expect("fixture fits in Decimal"); // the real STK lot
        i
    }

    fn assert_isolated(method: BookingMethod) {
        let inv = isolation_inv();
        let r = try_reduce(&inv, &sell_stk(5), method);
        assert_eq!(
            basis(&r),
            dec!(500),
            "must reduce only the real STK lot (5 * 100)"
        );
        assert!(
            r.matched.iter().all(|p| p.units.currency.as_ref() == "STK"),
            "no non-STK lot should be matched"
        );
    }

    #[test]
    fn fifo_filters_currency() {
        assert_isolated(BookingMethod::Fifo);
    }

    #[test]
    fn hifo_filters_currency() {
        assert_isolated(BookingMethod::Hifo);
    }

    #[test]
    fn strict_filters_currency() {
        assert_isolated(BookingMethod::Strict);
    }

    #[test]
    fn average_filters_currency() {
        // average filters by currency + non-empty (no cost-spec / sign filter).
        let inv = isolation_inv();
        let r = try_reduce(&inv, &sell_stk(5), BookingMethod::Average);
        // Only the STK lot participates: 10 units @ $100 → avg $100 → 5 * 100.
        assert_eq!(basis(&r), dec!(500));
    }

    // ---- Sign guard ---------------------------------------------------

    #[test]
    fn does_not_match_same_sign_lot() {
        // A short (negative) STK lot must NOT satisfy a sell (negative
        // units): same sign. Only the long lot is reducible. Kills the
        // `signum() != signum()` → `==` mutant (== would match the short
        // lot or nothing).
        let mut i = Inventory::new();
        i.add(lot(-10, 50, 1)).expect("fixture fits in Decimal"); // short lot, same sign as a sell
        i.add(lot(10, 100, 2)).expect("fixture fits in Decimal"); // long lot
        let r = try_reduce(&i, &sell_stk(5), BookingMethod::Fifo);
        assert_eq!(basis(&r), dec!(500)); // 5 * 100 from the long lot only
        assert!(r.matched.iter().all(|p| p.units.number.is_sign_positive()));
    }

    #[test]
    fn strict_rejects_when_only_same_sign_lot_present() {
        // STRICT against an inventory holding ONLY a same-sign (short)
        // lot must return NoMatchingLot — the single reducible lot fails
        // `can_reduce`, leaving zero matches. This pins all three `&&`
        // connectors in `try_reduce_strict`'s filter: each `&& -> ||`
        // mutant wrongly admits the short lot (currency==STK or the
        // always-true `matches_cost_spec` on the default spec satisfies
        // the disjunction), turning 0 matches into 1 and succeeding via
        // `try_reduce_from_lot` instead of erroring.
        let mut i = Inventory::new();
        i.add(lot(-10, 100, 1)).expect("fixture fits in Decimal"); // short STK only; a sell is the same sign
        let res = i.try_reduce(
            &sell_stk(5),
            Some(&CostSpec::default()),
            BookingMethod::Strict,
        );
        assert!(
            matches!(res, Err(super::BookingError::NoMatchingLot { .. })),
            "strict reduction against a same-sign-only inventory must not match; got {res:?}"
        );
    }

    // ---- Insufficient-units accounting --------------------------------

    #[test]
    fn fifo_insufficient_reports_available() {
        // `available = requested - remaining`; kills the `-` → `+`/`/`
        // mutant in the insufficient branch.
        let inv = mk([lot(10, 100, 1)]);
        let err = inv
            .try_reduce(
                &sell_stk(15),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            )
            .unwrap_err();
        match err {
            super::BookingError::InsufficientUnits {
                requested,
                available,
                ..
            } => {
                assert_eq!(requested, dec!(15));
                assert_eq!(available, dec!(10)); // 15 requested - 5 remaining
            }
            other => panic!("expected InsufficientUnits, got {other:?}"),
        }
    }

    // ---- STRICT single-lot path (try_reduce_from_lot) -----------------

    #[test]
    fn strict_single_lot_partial_cost_basis() {
        // Exactly one matching lot → try_reduce_from_lot; partial take.
        let inv = mk([lot(10, 100, 1)]);
        let r = try_reduce(&inv, &sell_stk(4), BookingMethod::Strict);
        assert_eq!(basis(&r), dec!(400)); // 4 * 100
    }

    #[test]
    fn strict_single_lot_over_reduction_errors() {
        // from_lot `requested > available` guard.
        let inv = mk([lot(10, 100, 1)]);
        let err = inv
            .try_reduce(
                &sell_stk(11),
                Some(&CostSpec::default()),
                BookingMethod::Strict,
            )
            .unwrap_err();
        assert!(matches!(err, super::BookingError::InsufficientUnits { .. }));
    }

    #[test]
    fn strict_single_lot_exact_full_reduction_succeeds() {
        // requested == available must succeed (kills from_lot `>` → `>=`).
        let inv = mk([lot(10, 100, 1)]);
        let r = try_reduce(&inv, &sell_stk(10), BookingMethod::Strict);
        assert_eq!(basis(&r), dec!(1000));
    }

    /// A STRICT (or `STRICT_WITH_SIZE`) reduction taking every matching lot
    /// lists them in the order they were added, as beancount lists its
    /// insertion-ordered inventory: a lot added second but dated earlier
    /// comes second. By date it came first, so the booked postings came out
    /// in the other order from beancount's.
    #[test]
    fn strict_total_match_lists_lots_in_the_order_they_were_added() {
        // Added first, dated the 20th; added second, dated the 5th.
        let inv = mk([lot(14, 207, 20), lot(4, 75, 5)]);
        for method in [BookingMethod::Strict, BookingMethod::StrictWithSize] {
            let r = try_reduce(&inv, &sell_stk(18), method);
            let order: Vec<Decimal> = r.matched.iter().map(|p| p.units.number.abs()).collect();
            assert_eq!(order, [dec!(14), dec!(4)], "{method:?}");
            assert_eq!(basis(&r), dec!(14) * dec!(207) + dec!(4) * dec!(75));
        }
    }

    // ---- HIFO matched units + insufficient accounting ----------------

    #[test]
    fn hifo_matched_units_and_insufficient_available() {
        let inv = mk([lot(10, 100, 1), lot(10, 300, 2)]);
        let r = try_reduce(&inv, &sell_stk(8), BookingMethod::Hifo);
        // 8 taken from the $300 lot (kills the split `take * signum -> +`).
        assert_eq!(r.matched[0].units.number.abs(), dec!(8));
        let err = inv
            .try_reduce(
                &sell_stk(25),
                Some(&CostSpec::default()),
                BookingMethod::Hifo,
            )
            .unwrap_err();
        match err {
            super::BookingError::InsufficientUnits { available, .. } => {
                assert_eq!(available, dec!(20)); // 20 held; kills `abs - remaining` mutants
            }
            other => panic!("expected InsufficientUnits, got {other:?}"),
        }
    }

    #[test]
    fn strict_from_lot_matched_units() {
        let inv = mk([lot(10, 100, 1)]);
        let r = try_reduce(&inv, &sell_stk(4), BookingMethod::Strict);
        assert_eq!(r.matched[0].units.number.abs(), dec!(4)); // kills from_lot split `* -> +`
    }

    // ---- StrictWithSize ----------------------------------------------

    #[test]
    fn strict_with_size_picks_exact_size_lot() {
        let inv = mk([lot(10, 100, 1), lot(5, 200, 2)]);
        let r = try_reduce(&inv, &sell_stk(5), BookingMethod::StrictWithSize);
        assert_eq!(basis(&r), dec!(1000)); // 5 @ $200, the exact-size lot
    }

    #[test]
    fn strict_with_size_takes_the_oldest_of_several_exact_size_lots() {
        // #2097. Two lots of the reduction's size, so size alone does not
        // disambiguate. Beancount sorts the size matches by `cost.date` and
        // takes the first; the choice decides both the basis realized and the
        // holding period of what survives.
        //
        // The lots are built in the OPPOSITE order to their dates, which is
        // what the old `find`-first-in-slot-order got wrong. Slot order is
        // insertion order and usually matches date order by accident — but a
        // lot carrying an explicit cost date is inserted when its transaction
        // books and dated whenever the user wrote. Verified against beancount
        // 3.2.3, which leaves the 100-cost lot standing.
        let inv = mk([lot(10, 100, 20), lot(10, 200, 5)]);
        let r = try_reduce(&inv, &sell_stk(10), BookingMethod::StrictWithSize);
        assert_eq!(
            basis(&r),
            dec!(2000),
            "must realize the OLDEST size match (day 5, cost 200), not the \
             first one stored (day 20, cost 100)"
        );
    }

    /// Two size matches sharing a date resolve by insertion order.
    ///
    /// The date comparison cannot separate these, so only the `i` in
    /// `min_by_key`'s key decides — and the comment above it promises a
    /// deterministic result. Nothing pinned that: reversing the slot tiebreak
    /// to `Reverse(i)` leaves all 485 core tests passing.
    ///
    /// Determinism here is not decoration. `report capgains` splits short from
    /// long on the surviving lot's acquisition date, and per-lot IRR keys
    /// eligibility off it, so a reduction that picks arbitrarily between two
    /// same-date lots moves tax figures between runs.
    #[test]
    fn strict_with_size_breaks_a_date_tie_by_insertion_order() {
        // Same date, same size, different costs — so the choice is visible in
        // the basis and nothing but the tiebreak can make it.
        let inv = mk([lot(10, 100, 7), lot(10, 200, 7)]);
        let r = try_reduce(&inv, &sell_stk(10), BookingMethod::StrictWithSize);
        assert_eq!(
            basis(&r),
            dec!(1000),
            "must take the FIRST of two same-date size matches (cost 100)",
        );
    }

    /// An undated size match loses to a dated one.
    ///
    /// `map_or((1, NaiveDate::MAX), ..)` sorts `None` last, on the reasoning
    /// that a booked lot always carries a date and an unbooked one is not what
    /// the user meant. That is a real decision — `None` sorts BEFORE `Some`
    /// naturally, so the encoding exists precisely to override it — and it was
    /// unpinned: flipping it to sort `None` first leaves the whole core suite
    /// green, along with `rustledger`, `rustledger-validate` and
    /// `rustledger-query`.
    #[test]
    fn strict_with_size_prefers_a_dated_lot_over_an_undated_lot() {
        let mut inv = Inventory::new();
        // Undated FIRST, so insertion order alone would pick it and cannot
        // be what produces the expected answer.
        inv.add(Position::with_cost(
            Amount::new(d(10), "STK"),
            Cost::new(d(100), "USD"),
        ))
        .expect("fixture fits in Decimal");
        inv.add(lot(10, 200, 9)).expect("fixture fits in Decimal");

        let r = try_reduce(&inv, &sell_stk(10), BookingMethod::StrictWithSize);
        assert_eq!(
            basis(&r),
            dec!(2000),
            "must take the DATED size match (cost 200), not the undated one",
        );
    }

    #[test]
    fn strict_with_size_ambiguous_without_exact_or_total() {
        let inv = mk([lot(10, 100, 1), lot(10, 200, 2)]);
        let err = inv
            .try_reduce(
                &sell_stk(5),
                Some(&CostSpec::default()),
                BookingMethod::StrictWithSize,
            )
            .unwrap_err();
        assert!(matches!(err, super::BookingError::AmbiguousMatch { .. }));
    }

    #[test]
    fn strict_with_size_total_match_falls_back_to_fifo() {
        let inv = mk([lot(10, 100, 1), lot(10, 200, 2)]);
        let r = try_reduce(&inv, &sell_stk(20), BookingMethod::StrictWithSize);
        assert_eq!(basis(&r), dec!(3000)); // total match → FIFO: 1000 + 2000

        // The basis alone cannot tell FIFO from LIFO here: a total match
        // consumes every matching lot, so any order sums to 3000. The name of
        // this test is about the ORDER, so assert it — flipping the fallback
        // to LIFO used to leave this green.
        assert_eq!(
            r.matched
                .iter()
                .map(|p| p.cost.as_ref().map(|c| c.number))
                .collect::<Vec<_>>(),
            vec![Some(dec!(100)), Some(dec!(200))],
            "oldest lot first",
        );
    }

    // ---- Mutating reduce() path (reduce_*) ----------------------------

    #[test]
    fn reduce_fifo_commits_and_basis() {
        let mut inv = mk([lot(10, 100, 1), lot(10, 200, 2)]);
        let r = inv
            .reduce(
                &sell_stk(15),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            )
            .unwrap();
        assert_eq!(r.cost_basis.unwrap().number, dec!(2000));
        assert_eq!(inv.units("STK"), dec!(5)); // 20 - 15
    }

    #[test]
    fn reduce_on_large_shared_inventory_does_not_corrupt() {
        // Regression: the rich-workload profiler found a heap-corruption /
        // SIGSEGV when reducing an inventory that had been cloned (imbl O(1)
        // structural share, as the booking engine does for working copies).
        // In-place mutation of the SHARED imbl `Vector` double-freed the interned
        // `Arc<str>` inside `Position`. Needs >64 distinct lots so the `Vector`
        // spans multiple Arc-backed chunks — the representation that actually
        // shares (and corrupted). Without the fix this aborts/segfaults on drop.
        // 100 distinct-cost lots (>64 = the imbl chunk size) so the `Vector`
        // spans multiple Arc-backed chunks — the shared representation that
        // corrupted. Day stays a valid 1..=28 (lots remain distinct by cost).
        // The Miri CI job (`rustledger-core`, strict provenance) executes this
        // and flags the use-after-free deterministically when the guard is gone.
        let mut inv = mk((0i64..100).map(|i| lot(10, 100 + i, ((i % 28) + 1) as u32)));
        let snapshot = inv.clone(); // structurally shares chunks with `inv`
        inv.reduce(
            &sell_stk(700),
            Some(&CostSpec::default()),
            BookingMethod::Fifo,
        )
        .unwrap();
        assert_eq!(inv.units("STK"), dec!(300)); // 1000 - 700
        // The shared snapshot stays independent and intact; `units` re-reads
        // every interned currency, and dropping both must not double-free.
        assert_eq!(snapshot.units("STK"), dec!(1000));
    }

    #[test]
    fn reduce_hifo_commits_basis_units_insufficient() {
        let mut inv = mk([lot(10, 100, 1), lot(10, 300, 2)]);
        let r = inv
            .reduce(
                &sell_stk(15),
                Some(&CostSpec::default()),
                BookingMethod::Hifo,
            )
            .unwrap();
        assert_eq!(r.cost_basis.unwrap().number, dec!(3500)); // 10@300 + 5@100
        assert_eq!(r.matched[0].units.number.abs(), dec!(10)); // kills reduce_hifo split `* -> +`
        let mut inv2 = mk([lot(10, 100, 1)]);
        let err = inv2
            .reduce(
                &sell_stk(25),
                Some(&CostSpec::default()),
                BookingMethod::Hifo,
            )
            .unwrap_err();
        match err {
            super::BookingError::InsufficientUnits { available, .. } => {
                assert_eq!(available, dec!(10));
            }
            other => panic!("expected InsufficientUnits, got {other:?}"),
        }
    }

    #[test]
    fn reduce_average_only_matching_currency() {
        let mut i = Inventory::new();
        i.add(lot(10, 100, 2)).expect("fixture fits in Decimal");
        i.add(Position::with_cost(
            Amount::new(dec!(10), "OTH"),
            Cost::new(dec!(888), "USD").with_date(naive_date(2024, 1, 1).unwrap()),
        ))
        .expect("fixture fits in Decimal");
        let r = i
            .reduce(
                &sell_stk(5),
                Some(&CostSpec::default()),
                BookingMethod::Average,
            )
            .unwrap();
        assert_eq!(r.cost_basis.unwrap().number, dec!(500)); // only the STK lot
    }

    /// A date or label on an AVERAGE sale names no lot in the undated,
    /// unlabeled pool (#2627), in `reduce` and `try_reduce` alike, and the
    /// inventory is left untouched.
    #[test]
    fn reduce_average_refuses_a_date_or_label() {
        let mut i = Inventory::new();
        i.add(lot(10, 100, 2)).expect("fixture fits in Decimal");
        let before = i.clone();
        for (spec, stated) in [
            (
                CostSpec::default().with_date(naive_date(2024, 1, 2).unwrap()),
                "2024-01-02",
            ),
            (CostSpec::default().with_label("lot-a"), "\"lot-a\""),
            (
                CostSpec::default()
                    .with_label("lot-a")
                    .with_date(naive_date(2024, 1, 9).unwrap()),
                "2024-01-09",
            ),
        ] {
            let expected = crate::BookingError::AverageSpecDateOrLabel {
                currency: "STK".into(),
                stated: stated.into(),
            };
            assert_eq!(
                i.try_reduce(&sell_stk(5), Some(&spec), BookingMethod::Average)
                    .unwrap_err(),
                expected
            );
            assert_eq!(
                i.reduce(&sell_stk(5), Some(&spec), BookingMethod::Average)
                    .unwrap_err(),
                expected
            );
            assert_eq!(i, before, "a refused sale leaves the pool alone");
            // Every other method reads a date or label as a filter.
            assert!(!matches!(
                i.try_reduce(&sell_stk(5), Some(&spec), BookingMethod::Fifo),
                Err(crate::BookingError::AverageSpecDateOrLabel { .. })
            ));
        }
        // Without one, the sale books from the pool.
        assert!(
            i.reduce(
                &sell_stk(5),
                Some(&CostSpec::default()),
                BookingMethod::Average
            )
            .is_ok()
        );
    }

    #[test]
    fn reduce_average_partial_multi_lot_matches_single_synthetic_lot() {
        // Regression: a partial AVERAGE sale across multiple lots matches a
        // SINGLE synthetic lot of the reduced quantity at the average cost, not
        // every underlying lot. Returning the full lot set made the consumer
        // (book.rs) expand the reduction into one posting per lot, emptying the
        // position and booking a garbage gain.
        let mut i = Inventory::new();
        i.add(lot(10, 150, 1)).expect("fixture fits in Decimal");
        i.add(lot(10, 170, 2)).expect("fixture fits in Decimal");
        let r = i
            .reduce(
                &sell_stk(5),
                Some(&CostSpec::default()),
                BookingMethod::Average,
            )
            .unwrap();

        // One synthetic matched lot at the average cost {160}; basis 5*160=800.
        // Long pool: the matched lot carries the inventory (positive) sign.
        assert_eq!(r.matched.len(), 1);
        assert_eq!(r.cost_basis.as_ref().unwrap().number, dec!(800));
        assert_eq!(r.matched[0].cost.as_ref().unwrap().number, dec!(160));
        assert_eq!(r.matched[0].units.number, dec!(5));

        // 15 STK remain as a single lot carrying the average cost {160}.
        assert_eq!(i.units("STK"), dec!(15));
        let remaining: Vec<&Position> = i
            .positions()
            .filter(|p| p.units.currency == "STK")
            .collect();
        assert_eq!(remaining.len(), 1);
        assert_eq!(remaining[0].cost.as_ref().unwrap().number, dec!(160));
    }

    #[test]
    fn reduce_average_short_cover_matched_lot_carries_inventory_sign() {
        // Covering a short (positive units reducing a negative pool) must return
        // a matched lot with the inventory (negative) sign, like FIFO/ordered.
        let mut i = Inventory::new();
        i.add(Position::with_cost(
            Amount::new(dec!(-10), "STK"),
            Cost::new(dec!(150), "USD"),
        ))
        .expect("fixture fits in Decimal");
        let r = i
            .reduce(
                &Amount::new(dec!(5), "STK"),
                Some(&CostSpec::default()),
                BookingMethod::Average,
            )
            .unwrap();
        assert_eq!(r.matched.len(), 1);
        assert_eq!(r.matched[0].units.number, dec!(-5));
        // Short pool shrinks from -10 to -5.
        assert_eq!(i.units("STK"), dec!(-5));
    }

    /// AVERAGE pools only the side a reduction takes from (#2393).
    ///
    /// Holding a long of 5 at 102 and a short of 2 at 101, a sale of 2 comes
    /// from the long pool at 102 and leaves the short alone. Pooling every
    /// lot booked it at (510 - 202) / 3 = 102.67 and left `1 X {102.67}`, the
    /// short gone; a sale of 4 was refused as "available 3".
    #[test]
    fn reduce_average_pools_only_the_side_it_reduces() {
        let mixed = || {
            let mut i = Inventory::new();
            i.add(lot(5, 102, 1)).expect("fits");
            i.add(lot(-2, 101, 1)).expect("fits");
            i
        };
        let lots = |i: &Inventory| {
            let mut v: Vec<(Decimal, Decimal)> = i
                .positions()
                .map(|p| (p.units.number, p.cost.as_ref().expect("cost").number))
                .collect();
            v.sort();
            v
        };

        // A sale takes from the long pool only.
        let mut sold = mixed();
        let r = sold
            .reduce(&Amount::new(d(-2), "STK"), None, BookingMethod::Average)
            .expect("the long pool has 5");
        assert_eq!(
            r.cost_basis.map(|a| a.number),
            Some(d(204)),
            "2 at the long pool's 102"
        );
        assert_eq!(
            lots(&sold),
            vec![(d(-2), d(101)), (d(3), d(102))],
            "the short is untouched"
        );

        // The whole long side is available, not the net of both sides.
        let mut sold_more = mixed();
        sold_more
            .reduce(&Amount::new(d(-4), "STK"), None, BookingMethod::Average)
            .expect("4 of a long 5, not 'available 3'");
        assert_eq!(lots(&sold_more), vec![(d(-2), d(101)), (d(1), d(102))]);

        // A cover takes from the short pool only.
        let mut covered = mixed();
        let r = covered
            .reduce(&Amount::new(d(1), "STK"), None, BookingMethod::Average)
            .expect("the short pool has 2");
        assert_eq!(r.cost_basis.map(|a| a.number), Some(d(101)));
        assert_eq!(
            lots(&covered),
            vec![(d(-1), d(101)), (d(5), d(102))],
            "the long is untouched"
        );

        // Tidying touches only this currency: an emptied STK position goes, a
        // zero position of another currency stays where it was.
        let mut tidy = Inventory::new();
        tidy.add(lot(5, 102, 1)).expect("fits");
        tidy.add(Position::simple(Amount::new(d(3), "STK")))
            .expect("fits");
        tidy.add(Position::simple(Amount::new(d(-3), "STK")))
            .expect("fits");
        tidy.add(Position::simple(Amount::new(d(4), "USD")))
            .expect("fits");
        tidy.add(Position::simple(Amount::new(d(-4), "USD")))
            .expect("fits");
        tidy.reduce(&Amount::new(d(-1), "STK"), None, BookingMethod::Average)
            .expect("the long pool has 5");
        let zero = |c: &str| {
            tidy.positions()
                .any(|p| p.units.currency == c && p.is_empty())
        };
        assert!(
            !zero("STK"),
            "the emptied STK position is dropped with the pool"
        );
        assert!(zero("USD"), "another currency's positions are left alone");

        // More than the side holds is refused against that side's size.
        let err = mixed()
            .reduce(&Amount::new(d(3), "STK"), None, BookingMethod::Average)
            .expect_err("the short pool has only 2");
        assert!(
            matches!(err, super::BookingError::InsufficientUnits { available, .. } if available == d(2)),
            "got {err:?}",
        );
    }

    #[test]
    fn merge_average_collapses_lots_to_single_weighted_lot() {
        // The realized balance of an AVERAGE account is one pool at the
        // weighted-average cost: (10*150 + 10*170) / 20 = 160.
        let mut i = Inventory::new();
        i.add(lot(10, 150, 1)).expect("fixture fits in Decimal");
        i.add(lot(10, 170, 2)).expect("fixture fits in Decimal");
        i.merge_average().expect("fixture fits in Decimal");
        let stk: Vec<&Position> = i
            .positions()
            .filter(|p| p.units.currency == "STK")
            .collect();
        assert_eq!(stk.len(), 1);
        assert_eq!(stk[0].units.number, dec!(20));
        assert_eq!(stk[0].cost.as_ref().unwrap().number, dec!(160));
    }

    /// A long and a short are two pools, merged apart (#2394).
    ///
    /// The input is realized, so the negative lots are shorts, not sales.
    /// Pooling both sides netted them into one lot nobody held: these four
    /// lots came out as `14 STK {184.43…}`, an average of the long and the
    /// short costs over the difference of their units.
    #[test]
    fn merge_average_pools_each_side_apart() {
        let short = |units: i64, cost: i64| {
            Position::with_cost(
                Amount::new(Decimal::from(units), "STK"),
                Cost::new(Decimal::from(cost), "USD"),
            )
        };
        let mut i = Inventory::new();
        i.add(lot(10, 150, 1)).expect("fits");
        i.add(short(-2, 101)).expect("fits");
        i.add(lot(10, 170, 2)).expect("fits");
        i.add(short(-4, 104)).expect("fits");
        i.merge_average().expect("fits");
        let mut stk: Vec<(Decimal, Decimal)> = i
            .positions()
            .filter(|p| p.units.currency == "STK")
            .map(|p| (p.units.number, p.cost.as_ref().unwrap().number))
            .collect();
        stk.sort();
        assert_eq!(stk, vec![(dec!(-6), dec!(103)), (dec!(20), dec!(160))]);
    }

    /// The cost currency is part of the pool (#2543): two USD lots pool into
    /// one, two EUR lots into another, and the two never pool together. A
    /// side mixing cost currencies was left unmerged altogether, so the USD
    /// lots stayed two lots as well.
    #[test]
    fn merge_average_pools_each_cost_currency_apart() {
        let at = |units: i64, cost: i64, currency: &str, day: u32| {
            Position::with_cost(
                Amount::new(Decimal::from(units), "STK"),
                Cost::new(Decimal::from(cost), currency)
                    .with_date(naive_date(2024, 1, day).unwrap()),
            )
        };
        let mut i = Inventory::new();
        i.add(at(1, 100, "USD", 1)).expect("fits");
        i.add(at(2, 90, "EUR", 2)).expect("fits");
        i.add(at(2, 200, "USD", 3)).expect("fits");
        i.add(at(2, 110, "EUR", 4)).expect("fits");
        i.merge_average().expect("fits");
        let mut stk: Vec<(Decimal, Decimal, String, Option<crate::NaiveDate>)> = i
            .positions()
            .map(|p| {
                let c = p.cost.as_ref().unwrap();
                (p.units.number, c.number, c.currency.to_string(), c.date)
            })
            .collect();
        stk.sort();
        assert_eq!(stk.len(), 2, "one pool per cost currency: {stk:?}");
        assert_eq!(
            (stk[0].0, stk[0].1, stk[0].2.as_str(), stk[0].3),
            (dec!(3), dec!(500) / dec!(3), "USD", None)
        );
        assert_eq!(
            (stk[1].0, stk[1].1, stk[1].2.as_str(), stk[1].3),
            (dec!(4), dec!(100), "EUR", None)
        );
    }

    #[test]
    fn merge_average_leaves_costless_positions_untouched() {
        let mut i = Inventory::new();
        i.add(Position::simple(Amount::new(dec!(100), "USD")))
            .expect("fixture fits in Decimal");
        i.add(lot(10, 150, 1)).expect("fixture fits in Decimal");
        i.merge_average().expect("fixture fits in Decimal");
        // Cash stays; the single STK lot stays a single lot.
        assert_eq!(i.units("USD"), dec!(100));
        assert_eq!(
            i.positions().filter(|p| p.units.currency == "STK").count(),
            1
        );
    }

    #[test]
    fn reduce_from_lot_matched_and_remaining_units() {
        let mut inv = mk([lot(10, 100, 1)]);
        let r = inv
            .reduce(
                &sell_stk(4),
                Some(&CostSpec::default()),
                BookingMethod::Strict,
            )
            .unwrap();
        assert_eq!(r.matched[0].units.number.abs(), dec!(4)); // kills reduce_from_lot split `* -> +`
        // Assert the stored POSITION units directly, not `units()` — the
        // latter reads a separate incremental cache, so it would not catch
        // a bug in `new_units = pos.units.number + units.number`.
        let remaining: Vec<_> = inv.position_list();
        assert_eq!(remaining.len(), 1);
        assert_eq!(remaining[0].units.number, dec!(6)); // 10 + (-4); kills `+ -> -`/`*`
        assert_eq!(inv.units("STK"), dec!(6)); // cache stays consistent
    }

    #[test]
    fn reduce_merge_filters_currency_sign_and_preserves_other_lots() {
        // Merge two long STK lots; a short STK lot (same sign as the
        // sell) and an unrelated OTH lot must be excluded from the merge
        // AND survive in the inventory.
        let mut inv = Inventory::new();
        inv.add(lot(10, 100, 1)).expect("fixture fits in Decimal"); // long STK
        inv.add(lot(30, 200, 2)).expect("fixture fits in Decimal"); // long STK
        inv.add(lot(-5, 999, 3)).expect("fixture fits in Decimal"); // short STK — excluded by the sign filter
        inv.add(Position::with_cost(
            Amount::new(dec!(10), "OTH"), // different currency — excluded
            Cost::new(dec!(888), "USD").with_date(naive_date(2024, 1, 4).unwrap()),
        ))
        .expect("fixture fits in Decimal");
        let spec = CostSpec {
            merge: true,
            ..CostSpec::default()
        };
        let r = inv
            .reduce(&sell_stk(20), Some(&spec), BookingMethod::Strict)
            .unwrap();
        // Only the two long STK lots merge: 40 units @ avg $175 → 20 * 175.
        // Including the short (sign) or OTH (currency) lot would change this.
        assert_eq!(r.cost_basis.unwrap().number, dec!(3500));
        // The excluded lots must still be present (kills the retain-index mutant).
        assert!(
            inv.position_list()
                .iter()
                .any(|p| p.units.currency.as_ref() == "OTH" && p.units.number == dec!(10)),
            "OTH lot must survive the merge"
        );
        assert!(
            inv.position_list()
                .iter()
                .any(|p| p.units.currency.as_ref() == "STK" && p.units.number == dec!(-5)),
            "short STK lot must survive the merge"
        );
    }

    #[test]
    fn reduce_none_exact_succeeds_over_reduction_shorts() {
        let mut inv = Inventory::new();
        inv.add(Position::simple(Amount::new(dec!(10), "STK")))
            .expect("fixture fits in Decimal");
        assert!(
            inv.reduce(&sell_stk(10), None, BookingMethod::None).is_ok(),
            "exact NONE reduction should succeed"
        );
        // NONE performs no booking, so over-reduction shorts past zero
        // instead of erroring (#1686 — previously InsufficientUnits, which
        // made the outcome depend on whether zero was crossed in one step).
        let mut inv2 = Inventory::new();
        inv2.add(Position::simple(Amount::new(dec!(10), "STK")))
            .expect("fixture fits in Decimal");
        assert!(
            inv2.reduce(&sell_stk(15), None, BookingMethod::None)
                .is_ok(),
            "NONE over-reduction must short, not error (#1686)"
        );
        assert_eq!(inv2.units("STK"), dec!(-5));
    }

    #[test]
    fn reduce_merge_uses_weighted_average() {
        let mut inv = mk([lot(10, 100, 1), lot(30, 200, 2)]);
        let spec = CostSpec {
            merge: true,
            ..CostSpec::default()
        };
        let r = inv
            .reduce(&sell_stk(20), Some(&spec), BookingMethod::Strict)
            .unwrap();
        assert_eq!(r.cost_basis.unwrap().number, dec!(3500)); // 20 @ avg $175
        assert_eq!(inv.units("STK"), dec!(20)); // 40 - 20
    }

    /// #2554 -- reductions whose arithmetic leaves `Decimal`'s mantissa.
    ///
    /// `Decimal::MAX` is a 29-digit integer, so `MAX` and a fractional lot
    /// cannot be summed or differenced exactly: `MAX - 0.48` rounds to `MAX`
    /// and `MAX + 0.6` rounds UP past the range. Each test below panicked or
    /// booked a wrong number before the fix.
    mod mantissa_edges {
        use super::*;
        use crate::BookingError;

        /// A lot of `units` CORP at `cost` USD, dated 2020-01-`day`.
        fn corp(units: Decimal, cost: Decimal, day: u32) -> Position {
            Position::with_cost(
                Amount::new(units, "CORP"),
                Cost::new(cost, "USD").with_date(naive_date(2020, 1, day).unwrap()),
            )
        }

        fn sell(units: Decimal) -> Amount {
            Amount::new(-units, "CORP")
        }

        fn holdings(inv: &Inventory) -> Vec<Decimal> {
            inv.positions().map(|p| p.units.number).collect()
        }

        fn is_overflow(r: &Result<crate::BookingResult, BookingError>) -> bool {
            matches!(r, Err(BookingError::Overflow(_)))
        }

        /// Lots of `0.48` and `0.1`, then a ceiling lot of `MAX`, all at
        /// different costs, oldest first. The cost-less `-1` exists only to
        /// let `add` accept the ceiling lot: its running total dips to `-0.42`
        /// first, where `0.58 + MAX` would have left the range. A cost spec
        /// never matches it (#2396).
        fn small_lots_then_the_ceiling() -> Inventory {
            let mut inv = mk([corp(dec!(0.48), d(1), 1), corp(dec!(0.1), d(2), 2)]);
            inv.add(Position::simple(Amount::new(d(-1), "CORP")))
                .expect("fits");
            inv.add(corp(Decimal::MAX, dec!(0.01), 3)).expect("fits");
            inv
        }

        /// The fuzz input's shape: the walk's running `available_total` hit
        /// `0.58 + MAX` on the lot that covered the sale, and `+=` panicked.
        #[test]
        fn a_covering_lot_past_the_range_is_an_overflow_not_a_panic() {
            let mut inv = small_lots_then_the_ceiling();
            let before = holdings(&inv);
            let r = inv.reduce(
                &sell(Decimal::MAX),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            );
            assert!(is_overflow(&r), "got {r:?}");
            assert_eq!(holdings(&inv), before, "a failed reduction changes nothing");
        }

        /// `remaining -= take` rounded `MAX - 1 - 0.48` back to `MAX - 1`, so
        /// the walk went on to take all of the second lot: `MAX - 0.52` units
        /// sold for a posting of `MAX - 1`, and the account emptied.
        #[test]
        fn a_rounded_remainder_never_drains_more_than_was_sold() {
            let big = Decimal::MAX - d(1);
            let mut inv = mk([corp(big, dec!(0.01), 2), corp(dec!(0.48), d(1), 1)]);
            let before = holdings(&inv);
            let r = inv.reduce(&sell(big), Some(&CostSpec::default()), BookingMethod::Fifo);
            assert!(is_overflow(&r), "got {r:?}");
            assert_eq!(holdings(&inv), before);
        }

        /// The exact remainder can come back into range. `MAX - 1 - 0.48` has
        /// no `Decimal`, but `MAX - 1 - 0.48 - 0.48 - 0.04` does, so the sale
        /// is booked -- and leaves exactly the one unit it did not sell. The
        /// rounding walk read every intermediate as `MAX - 1`, took all of
        /// the last lot, and left nothing.
        #[test]
        fn a_remainder_that_returns_to_range_books_exactly() {
            let big = Decimal::MAX - d(1);
            let mut inv = mk([
                corp(big, dec!(0.01), 4),
                corp(dec!(0.48), d(1), 1),
                corp(dec!(0.48), d(2), 2),
                corp(dec!(0.04), d(3), 3),
            ]);
            let r = inv
                .reduce(&sell(big), Some(&CostSpec::default()), BookingMethod::Fifo)
                .expect("every take and every lot is a Decimal");
            let taken: Vec<Decimal> = r.matched.iter().map(|p| p.units.number).collect();
            assert_eq!(taken, [dec!(0.48), dec!(0.48), dec!(0.04), big - d(1)]);
            assert_eq!(holdings(&inv), [d(1)]);
        }

        /// A lot of `MAX` sold down by `0.48` rounded back to `MAX`: the sale
        /// was booked and the lot kept the units. Both lot paths: the ordered
        /// walk (FIFO) and the single-lot plan (STRICT, one match).
        #[test]
        fn a_lot_that_cannot_hold_its_remainder_is_an_overflow() {
            for method in [BookingMethod::Fifo, BookingMethod::Strict] {
                let mut inv = mk([corp(Decimal::MAX, dec!(0.01), 1)]);
                let r = inv.reduce(&sell(dec!(0.48)), Some(&CostSpec::default()), method);
                assert!(is_overflow(&r), "{method:?}: got {r:?}");
                assert_eq!(holdings(&inv), [Decimal::MAX], "{method:?}");
            }
        }

        /// The bottom of the range, where nothing overflows: `10 - 1e-28` is
        /// `9.9999999999999999999999999999`, 29 nines, one digit more than the
        /// mantissa holds, so it rounded back to `10` and the sale vanished.
        #[test]
        fn a_sale_below_the_lot_resolution_is_an_overflow() {
            for method in [
                BookingMethod::Fifo,
                BookingMethod::Strict,
                BookingMethod::Average,
            ] {
                let mut inv = mk([corp(d(10), d(1), 1)]);
                let r = inv.reduce(
                    &sell(Decimal::new(1, 28)),
                    Some(&CostSpec::default()),
                    method,
                );
                assert!(is_overflow(&r), "{method:?}: got {r:?}");
                assert_eq!(holdings(&inv), [d(10)], "{method:?}");
            }
            // The same at magnitudes a token ledger reaches: 1e11 units, an
            // 18-decimal sale. beancount accepts it and rounds the lot.
            let mut inv = mk([corp(Decimal::new(100_000_000_000, 0), dec!(0.00001), 1)]);
            let r = inv.reduce(
                &sell(Decimal::new(1, 18)),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            );
            assert!(is_overflow(&r), "got {r:?}");
            // One digit fewer fits, and books exactly.
            let mut inv = mk([corp(d(1), d(1), 1)]);
            inv.reduce(
                &sell(Decimal::new(1, 28)),
                Some(&CostSpec::default()),
                BookingMethod::Fifo,
            )
            .expect("0.9999999999999999999999999999 is a Decimal");
            assert_eq!(holdings(&inv), [Decimal::ONE - Decimal::new(1, 28)]);
        }

        /// Review of #2554, round 2: AVERAGE had no range check on the running
        /// total. A long at the ceiling, a short at the floor and a cost-less
        /// short of `K` net to `-K`; selling `K` more from the long moves the
        /// net to `-2K`, past `-MAX`. Release booked it with a wrong cached
        /// total; debug hit `rebuild_index`'s assertion.
        #[test]
        fn an_average_sale_past_the_range_is_an_overflow() {
            let k = Decimal::from_str_exact("39614081257132168796771975168").unwrap();
            let mut inv = mk([corp(Decimal::MAX, d(1), 1), corp(-Decimal::MAX, d(2), 2)]);
            inv.add(Position::simple(Amount::new(-k, "CORP")))
                .expect("nets to -K");
            let merge = CostSpec {
                merge: true,
                ..CostSpec::default()
            };
            // AVERAGE, and the `{*}` merge, which shares the hazard.
            for (spec, method) in [
                (None, BookingMethod::Average),
                (Some(&merge), BookingMethod::Strict),
            ] {
                let mut inv = inv.clone();
                let r = inv.reduce(&sell(k), spec, method);
                assert!(is_overflow(&r), "{method:?}: got {r:?}");
                assert_eq!(inv.units("CORP"), -k, "{method:?}");
            }
        }

        /// Review of #2554, round 2: NONE shorted against the CACHED total,
        /// which may round (`...169.6` cached as `...170`). The true short,
        /// `...164.4`, needs 30 digits, so the sale is an overflow -- not a
        /// shortfall, which NONE never reports.
        #[test]
        fn a_none_short_against_a_rounded_total_is_an_overflow() {
            let half = Decimal::from_str_exact("39614081257132168796771975168").unwrap();
            let mut inv = mk([
                corp(half, dec!(1.50), 1),
                corp(dec!(0.1), d(2), 2),
                corp(dec!(1.5), d(1), 3),
            ]);
            let before = holdings(&inv);
            let r = inv.reduce(&sell(Decimal::MAX - d(1)), None, BookingMethod::None);
            assert!(is_overflow(&r), "got {r:?}");
            assert_eq!(holdings(&inv), before);
        }

        /// Review of #2554, round 3: AVERAGE and `{*}` checked the CACHED
        /// total, which may have rounded down (`...334` for an exact
        /// `...334.6`), so a reduction whose exact total passed `MAX` got
        /// through and the rebuild could not hold it.
        #[test]
        fn a_pooled_sale_past_the_range_of_the_exact_total_is_an_overflow() {
            let build = || {
                let mut inv = mk([corp(d(1), d(1), 1), corp(dec!(-1.5), dec!(2.0), 2)]);
                inv.add(Position::simple(Amount::new(Decimal::MAX, "CORP")))
                    .expect("fits");
                inv.add(corp(dec!(0.1), d(3), 3))
                    .expect("the cache rounds and accepts");
                inv
            };
            let merge = CostSpec {
                merge: true,
                ..CostSpec::default()
            };
            for (spec, method) in [
                (None, BookingMethod::Average),
                (Some(&merge), BookingMethod::Strict),
            ] {
                let mut inv = build();
                let before = holdings(&inv);
                let r = inv.reduce(&Amount::new(d(1), "CORP"), spec, method);
                assert!(is_overflow(&r), "{method:?}: got {r:?}");
                assert_eq!(holdings(&inv), before, "{method:?}");
            }
        }

        /// Review of #2554, round 3: `{*}` kept the units it sold below a
        /// lot's resolution (`15 - 1e-28` rounds to `15`), as AVERAGE did.
        #[test]
        fn a_merge_sale_below_the_pool_resolution_is_an_overflow() {
            let merge = CostSpec {
                merge: true,
                ..CostSpec::default()
            };
            let mut inv = mk([corp(d(10), d(1), 1), corp(d(5), d(2), 2)]);
            let r = inv.reduce(
                &sell(Decimal::new(1, 28)),
                Some(&merge),
                BookingMethod::Strict,
            );
            assert!(is_overflow(&r), "got {r:?}");
            assert_eq!(holdings(&inv), [d(10), d(5)]);
        }

        /// Review of #2554, round 3: NONE's exact recount took the surviving
        /// lots' scale (`2`), where the short has always been booked at the
        /// cached total's (`2.000`, the widest seen). Recount only when the
        /// cache is wrong.
        #[test]
        fn a_none_short_keeps_the_cached_scale() {
            let mut inv = mk([corp(dec!(1.000), d(1), 1), corp(d(2), d(1), 2)]);
            inv.reduce(&sell(dec!(1.000)), None, BookingMethod::None)
                .expect("drains the first lot");
            let r = inv
                .reduce(&sell(d(5)), None, BookingMethod::None)
                .expect("NONE shorts");
            let matched: Vec<String> = r
                .matched
                .iter()
                .map(|p| p.units.number.to_string())
                .collect();
            assert_eq!(matched, ["2.000"]);
            let lots: Vec<String> = holdings(&inv).iter().map(ToString::to_string).collect();
            assert_eq!(lots, ["-3.000"]);
        }

        /// Review of #2554, round 4 (`fuzz_booking`): `add` kept its total with
        /// `checked_add`, which rounds, so a total at `MAX` took `0.3` more and
        /// still read `MAX`. A failed transaction's rollback then rebuilt the
        /// caches from the lots, totaled `MAX + 0.3` exactly, and hit the
        /// rebuild's range assertion. Near the ceiling `add` checks the exact
        /// total.
        #[test]
        fn add_refuses_an_exact_total_past_the_range() {
            let mut inv = mk([corp(Decimal::MAX, d(1), 1)]);
            // And the guard `apply` asks first must agree that the add can
            // fail, or the transaction is applied without an undo snapshot.
            assert!(!inv.add_headroom_for("CORP", dec!(0.3)));
            let r = inv.add(corp(dec!(0.3), d(2), 2));
            assert!(r.is_err(), "got {r:?}");
            assert_eq!(holdings(&inv), [Decimal::MAX]);
            // Below the ceiling nothing changes: rounding stays allowed.
            let mut inv = mk([corp(Decimal::MAX - d(1), d(1), 1)]);
            inv.add(corp(dec!(0.3), d(2), 2))
                .expect("MAX - 0.7 is in range");
        }

        /// Review of #2554, round 4: the exact recount refused a NONE sale
        /// that needs no short when the account's total has no `Decimal`
        /// (`10 + 1e-28`, cached as `10.000...0`). Selling `10` is a plain
        /// drain, as FIFO books it.
        #[test]
        fn a_none_drain_against_a_total_without_a_decimal_books() {
            let mut inv = mk([corp(d(10), d(1), 1), corp(Decimal::new(1, 28), d(1), 2)]);
            let r = inv
                .reduce(&sell(d(10)), None, BookingMethod::None)
                .expect("enough is held");
            let matched: Vec<Decimal> = r.matched.iter().map(|p| p.units.number).collect();
            assert_eq!(matched, [d(10)]);
            assert_eq!(holdings(&inv), [Decimal::new(1, 28)]);
        }

        /// Review of #2554, round 5: the near-ceiling check summed the lots
        /// plus the ADDED units, but a merge stores `lot + units` rounded:
        /// `...0001 + 0.5` is stored as `...0002`, an exact total of
        /// `MAX + 0.5`. The check uses the merged lot as stored.
        #[test]
        fn add_checks_the_merged_lot_as_stored() {
            let simple = |n: Decimal| Position::simple(Amount::new(n, "CORP"));
            let mut inv = Inventory::new();
            inv.add(simple(
                Decimal::from_str_exact("10000000000000000000000000001").unwrap(),
            ))
            .expect("fits");
            inv.add(corp(
                Decimal::from_str_exact("69228162514264337593543950333").unwrap(),
                Decimal::new(1, 28),
                1,
            ))
            .expect("fits");
            inv.add(corp(dec!(0.5), d(1), 2))
                .expect("MAX - 0.5 exactly");
            let before = holdings(&inv);
            let r = inv.add(simple(dec!(0.5)));
            assert!(r.is_err(), "got {r:?}");
            assert_eq!(holdings(&inv), before);
        }

        /// Review of #2554, round 5: NONE's recount refused a buy when the
        /// cached total had drifted across zero (`-1e-18` cached, `0`
        /// exact). By the exact total nothing is held on the other side, so
        /// the posting is an augmentation.
        #[test]
        fn a_none_buy_against_a_cache_drifted_across_zero_augments() {
            let mut inv = mk([corp(Decimal::new(10_000_000_000, 0), d(1), 1)]);
            for day in 2..12 {
                inv.add(corp(Decimal::new(1, 19), d(1), day)).expect("fits");
            }
            // Opposite pairs at distinct costs, so nothing compacts the
            // cache back into agreement.
            for i in 0..30_i64 {
                let cost = Decimal::new(100 + i, 0);
                inv.add(corp(d(5), cost, 1)).expect("fits");
                inv.add(corp(d(-5), cost + d(1000), 1)).expect("fits");
            }
            let sale = Decimal::from_str_exact("10000000000.000000000000000001").unwrap();
            inv.reduce(&sell(sale), None, BookingMethod::None)
                .expect("drains");
            let r = inv.reduce(
                &Amount::new(Decimal::new(1, 18), "CORP"),
                None,
                BookingMethod::None,
            );
            assert!(r.is_ok(), "got {r:?}");
        }

        /// Review of #2554, round 6: the pooled range check added the sale to
        /// the lots, but the stored remainder comes from a pool total that
        /// may round (`...333 + 0.5` is stored as `...334`), so the exact
        /// total became `MAX + 0.5`: a rebuild assertion in debug, `units()`
        /// reading `1.5` in release.
        #[test]
        fn a_pooled_remainder_is_checked_as_stored() {
            let build = || {
                let mut inv = mk([corp(
                    Decimal::from_str_exact("79228162514264337593543950333").unwrap(),
                    d(1),
                    1,
                )]);
                inv.add(Position::simple(Amount::new(dec!(1.5), "CORP")))
                    .expect("fits");
                inv.add(corp(dec!(0.5), d(2), 2)).expect("exactly MAX");
                inv
            };
            let merge = CostSpec {
                merge: true,
                ..CostSpec::default()
            };
            for (spec, method) in [
                (None, BookingMethod::Average),
                (Some(&merge), BookingMethod::Strict),
            ] {
                let mut inv = build();
                let before = holdings(&inv);
                let r = inv.reduce(&sell(Decimal::new(1, 28)), spec, method);
                assert!(is_overflow(&r), "{method:?}: got {r:?}");
                assert_eq!(holdings(&inv), before, "{method:?}");
            }
        }

        /// `is_near_ceiling` reads the representation; pin its boundary.
        #[test]
        fn near_ceiling_boundary() {
            let e28 = Decimal::from_str_exact("10000000000000000000000000000").unwrap();
            assert!(Inventory::is_near_ceiling(e28));
            assert!(Inventory::is_near_ceiling(-e28));
            assert!(Inventory::is_near_ceiling(Decimal::MAX));
            assert!(!Inventory::is_near_ceiling(e28 - d(1)));
            assert!(!Inventory::is_near_ceiling(dec!(
                7922816251426433759354395033.5
            )));
            assert!(!Inventory::is_near_ceiling(Decimal::ZERO));
            assert_eq!(Inventory::NEAR_CEILING, e28);
        }

        /// Review of #2554: the fix first adjusted the units cache by the
        /// sale's own `-10.00`, which widened an ordinary total to `1.00`
        /// where beancount and `main` say `1`. Values were equal; the scale,
        /// which a balance error renders, was not.
        #[test]
        fn a_multi_lot_sale_keeps_the_totals_scale() {
            for method in [
                BookingMethod::Fifo,
                BookingMethod::Lifo,
                BookingMethod::Hifo,
            ] {
                let mut inv = mk([corp(d(2), d(3), 1), corp(d(8), dec!(1.50), 2)]);
                inv.reduce(&sell(dec!(10.00)), Some(&CostSpec::default()), method)
                    .expect("sells both lots");
                inv.add(corp(d(1), d(2), 3)).expect("fits");
                assert_eq!(inv.units("CORP").to_string(), "1", "{method:?}");
            }
        }

        /// STRICT's total-match exception summed the matching lots with
        /// `Decimal`'s `Sum`, which PANICS past the range (`MAX + 0.58`) and
        /// rounds short of it (`MAX + 0.48 == MAX`, a false "total match"
        /// that then drained every lot). Neither is a total match: lots at
        /// different costs, part of them sold, is ambiguous.
        ///
        /// No lot holds exactly the units sold, so `STRICT_WITH_SIZE` reaches
        /// the same exception rather than its exact-size pick.
        #[test]
        fn strict_total_match_is_decided_exactly() {
            let below = Decimal::MAX - d(1);
            // `0.48 + 0.1 + 1 + (MAX - 1)`; the cost-less `-2` keeps `add`'s
            // running total in range, as in `small_lots_then_the_ceiling`.
            let past_the_range = || {
                let mut inv = mk([
                    corp(dec!(0.48), d(1), 1),
                    corp(dec!(0.1), d(2), 2),
                    corp(d(1), d(3), 3),
                ]);
                inv.add(Position::simple(Amount::new(d(-2), "CORP")))
                    .expect("fits");
                inv.add(corp(Decimal::MAX - d(1), dec!(0.01), 4))
                    .expect("fits");
                inv
            };
            // `(MAX - 2) + 1.48`, which `Decimal` rounds to exactly `MAX - 1`,
            // the sale below.
            let rounds_to_the_sale =
                move || mk([corp(below - d(1), dec!(0.01), 2), corp(dec!(1.48), d(1), 1)]);
            let fixtures: [(&str, &dyn Fn() -> Inventory, Decimal); 2] = [
                ("sum past the range", &past_the_range, Decimal::MAX),
                ("sum that rounds", &rounds_to_the_sale, below),
            ];
            for (what, build, sale) in fixtures {
                for method in [BookingMethod::Strict, BookingMethod::StrictWithSize] {
                    let mut inv = build();
                    let before = holdings(&inv);
                    let r = inv.reduce(&sell(sale), Some(&CostSpec::default()), method);
                    assert!(
                        matches!(r, Err(BookingError::AmbiguousMatch { .. })),
                        "{what} {method:?}: got {r:?}"
                    );
                    assert_eq!(holdings(&inv), before, "{what} {method:?}");
                }
            }
        }

        /// The units cache took the per-lot changes with a bare `+=` and a
        /// bare `+`. A long at the ceiling beside a deeper short nets to `-1`,
        /// and selling the long moves the net to `-1 - MAX`: that is out of
        /// range, so the reduction cannot be booked -- it panicked instead.
        #[test]
        fn a_net_pushed_past_the_range_is_an_overflow_not_a_panic() {
            let mut inv = mk([corp(Decimal::MAX, d(1), 1)]);
            inv.add(Position::simple(Amount::new(-Decimal::MAX, "CORP")))
                .expect("nets to zero");
            inv.add(corp(d(-1), d(2), 2)).expect("nets to -1");
            let spec = CostSpec::default().with_number(crate::CostNumber::PerUnit { value: d(1) });
            for method in [BookingMethod::Fifo, BookingMethod::Strict] {
                let mut inv = inv.clone();
                let r = inv.reduce(&sell(Decimal::MAX), Some(&spec), method);
                assert!(is_overflow(&r), "{method:?}: got {r:?}");
                assert_eq!(inv.units("CORP"), d(-1), "{method:?}");
            }
        }

        /// NONE shorts what a sale leaves over: `requested - available`, which
        /// rounded `MAX - 0.48` to `MAX` and shorted `0.48` more than sold.
        #[test]
        fn a_none_short_that_cannot_be_held_is_an_overflow() {
            let mut inv = Inventory::new();
            inv.add(Position::simple(Amount::new(dec!(0.48), "CORP")))
                .expect("fits");
            let r = inv.reduce(&sell(Decimal::MAX), None, BookingMethod::None);
            assert!(is_overflow(&r), "got {r:?}");
            assert_eq!(inv.units("CORP"), dec!(0.48), "nothing consumed");
        }
    }

    /// A lot at `cost` USD (a decimal), dated 2024-01-`day`.
    fn lot_at(units: Decimal, cost: Decimal, day: u32) -> Position {
        Position::with_cost(
            Amount::new(units, "STK"),
            Cost::new(cost, "USD").with_date(naive_date(2024, 1, day).unwrap()),
        )
    }

    /// `use_total_cost_lot_matching` (beancount#1055): the lots a total-only
    /// sale may draw from are those that round to its total, closest first,
    /// and the spec's number does not narrow them.
    #[test]
    fn test_stated_total_lot_costs_keeps_the_closest_and_a_tie() {
        let total_spec = |total| {
            CostSpec::empty()
                .with_number(crate::CostNumber::Total { value: total })
                .with_currency("USD")
        };
        let sell = Amount::new(dec!(-1), "STK");
        let first = crate::py_div(dec!(988.49), dec!(3)).unwrap();
        let inv = mk([
            lot_at(dec!(3), first, 1),
            lot_at(dec!(4), dec!(329.495), 1),
            lot_at(dec!(1), dec!(340), 1),
        ]);
        // Both round to 329.50; the first is closer.
        let costs = inv.stated_total_lot_costs(&sell, &total_spec(dec!(329.50)), dec!(329.50));
        assert_eq!(costs.as_slice(), &[first]);
        // None rounds to 329.60.
        assert!(
            inv.stated_total_lot_costs(&sell, &total_spec(dec!(329.60)), dec!(329.60))
                .is_empty()
        );
        // A tie keeps both, in slot order.
        let tie = mk([
            lot_at(dec!(250), dec!(99.996), 1),
            lot_at(dec!(250), dec!(100.004), 2),
        ]);
        let costs = tie.stated_total_lot_costs(&sell, &total_spec(dec!(100.00)), dec!(100.00));
        assert_eq!(costs.as_slice(), &[dec!(99.996), dec!(100.004)]);
        // The spec's date still filters.
        let dated = total_spec(dec!(100.00)).with_date(naive_date(2024, 1, 2).unwrap());
        let costs = tie.stated_total_lot_costs(&sell, &dated, dec!(100.00));
        assert_eq!(costs.as_slice(), &[dec!(100.004)]);
        // A purchase reduces nothing.
        let buy = Amount::new(dec!(1), "STK");
        assert!(
            tie.stated_total_lot_costs(&buy, &total_spec(dec!(100.00)), dec!(100.00))
                .is_empty()
        );
    }

    /// `reduce_among` previews as `try_reduce_among` and draws only from the
    /// listed costs; the method chooses among them.
    #[test]
    fn test_reduce_among_agrees_with_try_reduce_among() {
        let spec = CostSpec::empty().with_currency("USD");
        let lots = [
            lot_at(dec!(250), dec!(99.996), 1),
            lot_at(dec!(250), dec!(100.004), 2),
            lot_at(dec!(250), dec!(90), 3),
        ];
        let sell = Amount::new(dec!(-1), "STK");
        let among = [dec!(99.996), dec!(100.004)];
        for method in [
            BookingMethod::Strict,
            BookingMethod::StrictWithSize,
            BookingMethod::Fifo,
            BookingMethod::Lifo,
            BookingMethod::Hifo,
        ] {
            let mut live = mk(lots.clone());
            let preview = live.try_reduce_among(&sell, Some(&spec), method, &among);
            let done = live.reduce_among(&sell, Some(&spec), method, &among);
            assert_eq!(format!("{preview:?}"), format!("{done:?}"), "{method:?}");
            if let Ok(result) = done {
                let cost = result.matched[0].cost.as_ref().unwrap().number;
                assert!(among.contains(&cost), "{method:?} took {cost}");
            }
        }
        // STRICT cannot choose between two costs; LIFO takes the newer of
        // the two, not the 90 lot added after them.
        let mut inv = mk(lots);
        assert!(matches!(
            inv.reduce_among(&sell, Some(&spec), BookingMethod::Strict, &among),
            Err(crate::BookingError::AmbiguousMatch { num_matches: 2, .. })
        ));
        let result = inv
            .reduce_among(&sell, Some(&spec), BookingMethod::Lifo, &among)
            .unwrap();
        assert_eq!(
            result.matched[0].cost.as_ref().unwrap().number,
            dec!(100.004)
        );
    }
}

#[cfg(test)]
mod average_numerator_tests {
    use super::{average_numerator_i128, pool_units, weighted_average_cost_with};
    use crate::{Amount, Cost, Position};
    use rust_decimal::Decimal;

    /// The `i128` numerator is `BigDecimal`'s, digits AND scale, whenever it
    /// answers, and it declines the shapes `BigDecimal` treats specially (a
    /// factor equal to 1 in any representation) or that overflow.
    #[test]
    fn average_numerator_i128_matches_bigdecimal() {
        let reference = |terms: &[(Decimal, Decimal)]| {
            terms
                .iter()
                .map(|&(u, c)| crate::to_bigdecimal(u) * crate::to_bigdecimal(c))
                .sum::<bigdecimal::BigDecimal>()
                .into_bigint_and_scale()
        };
        let lit = |s: &str| Decimal::from_str_exact(s).expect("literal");
        // Factors equal to 1 are declined; the reference's `*` skips the scale
        // addition for them.
        for one in ["1", "1.0", "1.000"] {
            assert!(average_numerator_i128([(lit(one), lit("2.5"))].into_iter()).is_none());
            assert!(average_numerator_i128([(lit("2.5"), lit(one))].into_iter()).is_none());
        }
        assert!(
            average_numerator_i128([(Decimal::MAX, Decimal::MAX)].into_iter()).is_none(),
            "an overflowing product is declined"
        );

        let mut state: u64 = 0x2545_F491_4F6C_DD1D;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        // Shrunk under Miri (#3151), whose per-step cost made the native
        // count a share of the weekly job's 40-minute budget on its own; the
        // full count runs in the normal test suite.
        let cases = if cfg!(miri) { 50 } else { 50_000 };
        let mut answered = 0;
        for _ in 0..cases {
            let lots = 1 + next() % 5;
            let terms: Vec<(Decimal, Decimal)> = (0..lots)
                .map(|_| {
                    let (ud, us, cd, cs) =
                        (1 + next() % 6, next() % 4, 1 + next() % 18, next() % 28);
                    let mut draw = |digits: u64, scale: u64| {
                        let m = i64::try_from(
                            next() % 10u64.pow(u32::try_from(digits).expect("small")),
                        )
                        .expect("fits");
                        let sign = if next().is_multiple_of(5) { -1 } else { 1 };
                        Decimal::new(m * sign, u32::try_from(scale).expect("small"))
                    };
                    let units = draw(ud, us);
                    let cost = draw(cd, cs);
                    (units, cost)
                })
                .collect();
            if let Some(fast) = average_numerator_i128(terms.iter().copied()) {
                answered += 1;
                assert_eq!(fast.into_bigint_and_scale(), reference(&terms), "{terms:?}");
            }
        }
        assert!(
            answered > cases * 4 / 5,
            "the i128 path answered only {answered} of {cases}"
        );
    }

    /// Skipping the `Decimal` tier (`provably_escalates`) changes nothing:
    /// same average, same scale, same error, on pools of long average costs
    /// (where it skips), ordinary prices (where it does not), magnitudes near
    /// `Decimal::MAX` (where the tier can overflow), and mixed cost currencies.
    #[test]
    fn skipping_the_decimal_tier_changes_no_average() {
        let mut state: u64 = 0x9FB2_1C65_1E98_DF25;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        // Shrunk under Miri (#3151), as above.
        let cases = if cfg!(miri) { 60 } else { 60_000u32 };
        let mut skipped = 0;
        for i in 0..cases {
            let lots = 1 + next() % 5;
            let positions: Vec<Position> = (0..lots)
                .map(|_| {
                    let (ud, us, cd, cs, neg, eur) = (
                        1 + next() % if i.is_multiple_of(7) { 28 } else { 6 },
                        next() % 4,
                        1 + next() % if i.is_multiple_of(3) { 28 } else { 8 },
                        next() % 29,
                        next().is_multiple_of(9),
                        next().is_multiple_of(40),
                    );
                    let mut mantissa = |digits: u64| {
                        let m = (u128::from(next()) << 64 | u128::from(next()))
                            % 10u128.pow(u32::try_from(digits).expect("small"))
                            % (1u128 << 96);
                        i128::try_from(m).expect("96 bits")
                    };
                    let units = Decimal::from_i128_with_scale(
                        mantissa(ud) * if neg { -1 } else { 1 },
                        u32::try_from(us).expect("small"),
                    );
                    let cost = Decimal::from_i128_with_scale(
                        mantissa(cd),
                        u32::try_from(cs).expect("small"),
                    );
                    Position::with_cost(
                        Amount::new(units, "X"),
                        Cost::new(cost, if eur { "EUR" } else { "USD" }),
                    )
                })
                .collect();
            let refs: Vec<&Position> = positions.iter().collect();
            let Some((total, exact)) = pool_units(refs.iter().copied()) else {
                continue;
            };
            if super::provably_escalates(&refs).is_some() {
                skipped += 1;
            }
            let repr = |r: Result<Option<(Decimal, crate::Currency)>, crate::BookingError>| {
                r.map(|o| o.map(|(d, c)| (d.mantissa(), d.scale(), c)))
            };
            assert_eq!(
                repr(weighted_average_cost_with(&refs, total, exact, true)),
                repr(weighted_average_cost_with(&refs, total, exact, false)),
                "{positions:?}"
            );
        }
        assert!(
            skipped > cases / 6,
            "the skip was taken only {skipped} of {cases} times"
        );
    }
}
