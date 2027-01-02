//! Transaction interpolation.
//!
//! Fills in missing posting amounts to balance transactions.

use rust_decimal::Decimal;
use rust_decimal::prelude::Signed;
use rustledger_core::{
    Amount, BookedCost, CostNumber, CostSpec, Currency, IncompleteAmount, Transaction,
};
use std::collections::HashMap;
use thiserror::Error;

/// Errors that can occur during interpolation.
#[derive(Debug, Clone, Error)]
pub enum InterpolationError {
    /// Multiple unknowns in the same currency group, where an unknown is
    /// either a posting with a missing amount or a posting with an empty
    /// cost spec (`{}`) whose cost-basis weight is deferred to booking-
    /// time lot matching. Bean-check enforces "at most one unknown per
    /// currency group" — see issue #1026 for the cost-spec extension.
    ///
    /// The variant name `MultipleMissing` is kept for API stability;
    /// "missing amounts" in the error message is a slight overgeneral
    /// (the count includes cost-unknowns, not just missing amounts), but
    /// the field semantics are correct.
    #[error(
        "multiple postings missing amounts or with unresolved cost specs for currency {currency} ({count} unknowns)"
    )]
    MultipleMissing {
        /// The currency group with too many unknowns.
        currency: Currency,
        /// Total count of unknowns: missing-amount postings plus
        /// empty-cost-spec postings whose weight is deferred to
        /// booking-time lot matching.
        count: usize,
    },
    /// The residual-solved cost for an empty `{}` augmentation came out
    /// negative — beancount rejects this ("Cost is negative") rather than
    /// booking a negative-cost lot (#1705 edge e14).
    #[error(
        "inferred cost for {currency} posting is negative ({per_unit} per unit); \
         a lot cannot be acquired at a negative cost"
    )]
    NegativeInferredCost {
        /// The cost currency the negative value was solved in.
        currency: Currency,
        /// The (negative) solved per-unit value.
        per_unit: Decimal,
    },
    /// An empty `{}` cost spec names no currency and the transaction's
    /// other postings span more than one currency, so the cost currency
    /// (and therefore the residual to solve from) is ambiguous — beancount
    /// rejects this ("Failed to categorize posting") (#1705 edge e15).
    #[error(
        "cannot infer the cost currency for the {{}} cost spec: candidates \
         {candidates}; name it explicitly (e.g. {{EUR}})"
    )]
    AmbiguousInferredCostCurrency {
        /// Comma-joined candidate currencies observed.
        candidates: String,
    },

    /// A lot is acquired under a cost spec that names no currency (`{}`,
    /// `{2024-01-01}`, `{"label"}`, `{100}`) and nothing in the transaction
    /// names one either: no price, no cost-less posting, no other cost, no
    /// lots already held in the account (#3580). The posting's weight is its
    /// cost, in a currency nobody wrote, so the transaction cannot be checked
    /// for balance at all; booking it without a cost accepted `10 HOOL {}`
    /// beside `5 HOOL {}`, which balances nothing. Beancount refuses the
    /// same posting ("Failed to categorize posting").
    #[error(
        "cannot infer the cost currency of the {account} posting: nothing in the \
         transaction names a currency; write it in the cost (e.g. {{USD}})"
    )]
    UnresolvedCostCurrency {
        /// The account of the posting whose cost currency is unknown.
        account: rustledger_core::Account,
    },

    /// A posting's units number is missing and cannot be recovered from the
    /// balance, because the posting's weight does not vary with that number
    /// (#1911). The cases are enumerated on the private `UnitsWeight` classifier
    /// in this module: a total cost or price, a zero factor, an empty `{}` spec,
    /// a compound cost, and a cost with no units currency to write into.
    ///
    /// Reported rather than left unfilled: `validate_transaction_balance` skips
    /// a transaction that still has an unfilled posting, so staying silent here
    /// would accept an unbalanced transaction.
    #[error("cannot interpolate the units number for the {account} posting: {reason}")]
    UnsolvableUnits {
        /// The account of the posting whose units could not be solved.
        account: rustledger_core::Account,
        /// Why the balance does not determine the number.
        reason: &'static str,
    },

    /// A bare price sigil (`@` / `@@` with no amount) asks for the price to be
    /// computed, but no single currency stands out to compute it in (#1915).
    #[error(
        "cannot tell which currency the bare price on the {account} posting should be \
         computed in; write the price currency (e.g. `@ 1.20 USD`)"
    )]
    AmbiguousBarePriceCurrency {
        /// The account of the posting carrying the bare sigil.
        account: rustledger_core::Account,
    },

    /// A bare price sigil cannot be answered from the balance for a reason
    /// other than an ambiguous currency (#1915).
    #[error("cannot compute the price for the {account} posting: {reason}")]
    UnsolvablePrice {
        /// The account of the posting carrying the bare sigil.
        account: rustledger_core::Account,
        /// Why the balance does not determine the price.
        reason: &'static str,
    },

    /// A posting held at a cost carries a price whose number is to be
    /// computed (`@`, `@@`, `@ USD`): beancount's "Cannot infer price for
    /// postings with units held at cost". The cost decides the posting's
    /// weight, so the balance says nothing about the price. It used to be
    /// inert (#1919); a price NUMBER without a currency (`@ 12`) still takes
    /// the cost's currency (#3047).
    #[error(
        "cannot infer the price of the {account} posting: its units are held at a cost, \
         so the balance does not determine a price; write the price (e.g. `@ 12.00 USD`) \
         or remove it"
    )]
    PriceBesideCost {
        /// The account of the posting held at a cost.
        account: rustledger_core::Account,
    },

    /// Solving a bare price sigil from the residual gives a negative price
    /// (#1915). Refused for the same reason as [`Self::NegativeInferredCost`]:
    /// the balance is asking for something that is not a price.
    #[error(
        "the price of the {account} posting would have to be {price} {currency} to \
         balance this transaction, and a negative price is not meaningful; check the \
         signs of the other postings"
    )]
    NegativeInferredPrice {
        /// The account of the posting carrying the bare sigil.
        account: rustledger_core::Account,
        /// The currency the price was solved in.
        currency: Currency,
        /// The (negative) solved price.
        price: Decimal,
    },

    /// Cannot infer currency for a posting.
    #[error("cannot infer currency for posting to account {account}")]
    CannotInferCurrency {
        /// The account of the posting.
        account: rustledger_core::Account,
    },

    /// Transaction does not balance after interpolation.
    #[error("transaction does not balance: residual {residual} {currency}")]
    DoesNotBalance {
        /// The unbalanced currency.
        currency: Currency,
        /// The residual amount.
        residual: Decimal,
    },

    /// The weight arithmetic left `rust_decimal`'s ~7.9e28 range, so the
    /// amount to interpolate cannot be represented (#1863).
    ///
    /// This is reported rather than clamped because an interpolated amount is
    /// WRITTEN INTO the posting and then flows to every report, BQL result and
    /// balance check as if the user had typed it. A saturated value there is a
    /// fabricated figure presented as the user's own data.
    #[error(
        "amounts in this transaction exceed the {} range, so the {currency} \
         posting amount cannot be computed; split the transaction, or \
         denominate it in larger units (thousands, millions) so the number \
         is smaller",
        "±7.9e28"
    )]
    Unrepresentable {
        /// The currency group whose arithmetic left the range.
        currency: Currency,
    },

    /// A cost solved from the balance spread over so many units that its
    /// per-unit cost is below `1e-28`, the smallest positive `Decimal`, so it
    /// would round to a zero nobody wrote (#2689). Not a range overflow:
    /// every amount in the transaction fits; only the quotient is too small.
    #[error(
        "the per-unit cost of {total} {currency} over {units} units is below 1e-28, the \
         smallest number a decimal holds, so the lot cannot record it; denominate the \
         commodity in larger units (thousands, millions) so there are fewer of them"
    )]
    PerUnitCostUnderflow {
        /// The cost currency.
        currency: Currency,
        /// The solved total cost.
        total: Decimal,
        /// The units, unsigned.
        units: Decimal,
    },

    /// The residual a number would be solved from is not zero, but below
    /// `1e-28`, the smallest positive `Decimal`, so it would be solved as a
    /// zero nobody wrote (#3460). It comes from a weight that is a product
    /// `Decimal` had to round (`0.000000000000000001 BTC @ 0.00000000001 EUR`
    /// weighs `1E-29 EUR`). Beancount fills the elided posting with that
    /// `-1E-29 EUR`; rledger cannot hold it, and refuses rather than round a
    /// non-zero value to zero, the rule a written number already follows
    /// (#3229).
    #[error(
        "the {currency} amount this transaction leaves to interpolate is below 1e-28, the \
         smallest number a decimal holds, so it would be filled in as 0 {currency}; write the \
         posting's amount, or denominate the commodity in larger units (thousands, millions) \
         so the weights are larger"
    )]
    ResidualUnderflow {
        /// The currency whose residual underflowed.
        currency: Currency,
    },
}

impl InterpolationError {
    /// The account this failure is about, when it names one.
    ///
    /// Several of these variants are about a single posting and name its
    /// account; the rest are about the transaction as a whole -- a balance
    /// that does not reach zero, or several postings missing at once -- and
    /// have no one posting to point at. Callers use this to place a
    /// diagnostic on the offending posting rather than the whole directive
    /// (#2330), and fall back to the directive when it returns `None`.
    #[must_use]
    pub const fn account(&self) -> Option<&rustledger_core::Account> {
        match self {
            Self::UnsolvableUnits { account, .. }
            | Self::AmbiguousBarePriceCurrency { account, .. }
            | Self::UnsolvablePrice { account, .. }
            | Self::PriceBesideCost { account }
            | Self::NegativeInferredPrice { account, .. }
            | Self::UnresolvedCostCurrency { account }
            | Self::CannotInferCurrency { account, .. } => Some(account),
            Self::MultipleMissing { .. }
            | Self::NegativeInferredCost { .. }
            | Self::AmbiguousInferredCostCurrency { .. }
            | Self::DoesNotBalance { .. }
            | Self::Unrepresentable { .. }
            | Self::PerUnitCostUnderflow { .. }
            | Self::ResidualUnderflow { .. } => None,
        }
    }
}

/// Result of interpolation.
#[derive(Debug, Clone)]
pub struct InterpolationResult {
    /// The interpolated transaction.
    pub transaction: Transaction,
    /// Which posting indices were filled in.
    pub filled_indices: Vec<usize>,
    /// Residuals after interpolation (should all be near zero).
    pub residuals: HashMap<Currency, Decimal>,
}

/// Add `amount` into `currency`'s running residual.
///
/// On overflow the currency is recorded in `unrepresentable` and its running
/// total is left untouched, rather than panicking (#1863) or aborting outright.
///
/// The distinction matters: a residual that cannot be represented is only
/// FATAL when interpolation must actually solve an amount from it — that
/// amount would be written into the posting as if the user had typed it. When
/// there is nothing to solve (no elided posting AND no unresolved `{}` cost
/// spec — see the gate after the posting loop), the balance validator
/// recomputes the residual in `BigDecimal` and reports the exact imbalance,
/// matching Python beancount, whose `decimal` context has no magnitude
/// ceiling. Aborting here would replace that precise diagnostic with a vaguer
/// one.
/// Per-currency running totals for one transaction, in the order the
/// currencies were first seen.
///
/// This replaced a `std::collections::HashMap`, and the order is the point as
/// much as the allocation is. `HashMap`'s `RandomState` is seeded per process,
/// so `residuals.iter()` yielded a different order on every run — and the
/// multi-currency split below picks `non_zero_residuals[0]` to fill the
/// original posting, so the same ledger produced postings in a different
/// currency order from one run to the next. Amounts agreed; the ordering did
/// not, which is enough to make a diff churn and a snapshot flake.
///
/// A transaction has one currency, occasionally two. A linear scan over two
/// entries beats a hash of an interned string before the hash is computed,
/// and it allocates nothing until there are more than two.
#[derive(Debug, Default, Clone)]
struct Residuals(smallvec::SmallVec<[(Currency, Decimal); 2]>);

impl Residuals {
    /// The running total for `currency`, inserted as zero if unseen.
    fn slot(&mut self, currency: &Currency) -> &mut Decimal {
        if let Some(i) = self.0.iter().position(|(c, _)| c == currency) {
            return &mut self.0[i].1;
        }
        self.0.push((currency.clone(), Decimal::ZERO));
        &mut self.0.last_mut().expect("just pushed").1
    }

    fn get(&self, currency: &Currency) -> Option<Decimal> {
        self.0.iter().find(|(c, _)| c == currency).map(|(_, v)| *v)
    }

    fn remove(&mut self, currency: &Currency) {
        self.0.retain(|(c, _)| c != currency);
    }

    fn iter(&self) -> impl Iterator<Item = (&Currency, &Decimal)> {
        self.0.iter().map(|(c, v)| (c, v))
    }

    /// The public `InterpolationResult::residuals` shape.
    ///
    /// Allocates for every currency the transaction weighed in, a balanced
    /// one included (its residual is a zero entry, not a missing one), so it
    /// is called only by the entry points that hand the map out: the booking
    /// hot path ([`interpolate_in_place_undoable_with`]) reads no residuals,
    /// and building the map it then dropped was 700 instructions a
    /// transaction (a `RandomState` hash map, `SipHash` and an allocation).
    fn into_map(self) -> HashMap<Currency, Decimal> {
        self.0.into_iter().collect()
    }
}

fn accumulate_residual(
    residuals: &mut Residuals,
    unrepresentable: &mut std::collections::HashSet<Currency>,
    currency: &Currency,
    amount: Decimal,
) {
    let slot = residuals.slot(currency);
    match slot.checked_add(amount) {
        Some(v) => *slot = v,
        None => {
            unrepresentable.insert(currency.clone());
        }
    }
}

/// Note that a product in `currency` was one `Decimal` had to round (#3460).
fn note_rounding(rounded: &mut Vec<Currency>, currency: &Currency) {
    if !rounded.contains(currency) {
        rounded.push(currency.clone());
    }
}

/// How beancount would solve an unknown from a residual, for
/// [`refuse_underflowed_residual`] to ask whether the number it writes is
/// zero.
#[derive(Clone, Copy)]
enum SolvedFrom {
    /// Divided by the posting's own numbers, not quantized: an empty `{}`
    /// cost or a price sigil. Non-zero whenever the residual is.
    Division,
    /// Quantized to `grid`'s rounding position after dividing by
    /// `multiplier` (`1` when the weight is the units), as
    /// `interpolate.quantize_with_tolerance` quantizes an elided posting's
    /// units.
    Quantized {
        grid: Option<Decimal>,
        multiplier: Decimal,
    },
}

/// Refuse to solve a number from `currency`'s residual when it is zero only
/// because a product was rounded (#3460): beancount's residual is not zero,
/// but below `1e-28`, so the number it solves is one a `Decimal` cannot
/// hold, and solving from the zero would write one the arithmetic does not
/// give, which the #3229 rule forbids for a number the user wrote
/// (`1E-32 USD`). compatibility.md B-21.
///
/// Narrowed to what beancount computes (#3623). The `Decimal` residual is
/// exactly zero and `rounded` has a product in `currency`; refused only when
/// all of these hold:
///
/// * beancount's residual ([`crate::python_residual`]) is not zero. Python
///   rounds products to 28 significant digits too, so a product rounded at
///   its 28th digit that cancels (`1.000000000000000000000000001 X @
///   1.000000000000000000000000001 USD` against `-1.000000000000000000000000002
///   USD`) leaves 0 there as well, and bean-check 3.2.3 accepts it.
/// * it is below `1e-28`, the floor the refusal is about. A larger one that
///   this residual still calls zero comes from a number the two read
///   differently, not from an underflow (beancount's parser rounds a negated
///   29-digit literal to 28 digits; a `Decimal` keeps it), and is left to the
///   solve as it always was.
/// * the number beancount solves from it is not zero: `solved` says how it
///   is solved. An elided leg of a currency whose postings carry 27 places
///   (a `1e-27` grid) quantizes a `4E-29` residual to `-0E-27`, a zero both
///   write (bean-check 3.2.3). A 28-place grid's tolerance (`5E-29`) is below
///   what a `Decimal` holds, so there is no grid to ask and such a leg is
///   refused where beancount fills `-0E-28`.
fn refuse_underflowed_residual(
    rounded: &[Currency],
    currency: &Currency,
    residual: Decimal,
    python_residual: impl FnOnce() -> bigdecimal::BigDecimal,
    solved: SolvedFrom,
) -> Result<(), InterpolationError> {
    use bigdecimal::Zero;
    if !residual.is_zero() || !rounded.contains(currency) {
        return Ok(());
    }
    let beancount = python_residual().abs();
    let floor = bigdecimal::BigDecimal::new(1.into(), i64::from(Decimal::MAX_SCALE));
    if beancount.is_zero() || beancount >= floor {
        return Ok(());
    }
    let solved_nonzero = match solved {
        SolvedFrom::Division => true,
        SolvedFrom::Quantized { grid, multiplier } => match grid_exponent(grid) {
            None => true,
            // `quantize` to `10^exponent`, half to even, is zero exactly when
            // `|residual / multiplier|` is at most half of `10^exponent` (a
            // tie rounds to the even 0). Compared without dividing:
            // `2 × |residual| <= 10^exponent × |multiplier|`. Python divides
            // to 28 significant digits first; the exact quotient differs from
            // it only when that rounding lands on the tie itself.
            Some(exponent) => {
                let unit = bigdecimal::BigDecimal::new(1.into(), -exponent);
                beancount * bigdecimal::BigDecimal::from(2)
                    > unit * rustledger_core::to_bigdecimal(multiplier.abs())
            }
        },
    };
    if solved_nonzero {
        return Err(InterpolationError::ResidualUnderflow {
            currency: currency.clone(),
        });
    }
    Ok(())
}

/// The missing-amount posting indices for each weight currency, in the order
/// the currencies were first seen.
///
/// Ordered for the same reason as [`Residuals`]: the `HashMap` this replaced
/// was iterated to decide which currency's postings get filled first, and
/// `RandomState` made that order differ per process. One use site already
/// sorted `keys()` to dodge it — with a comment saying unsorted order "would
/// produce non-reproducible test output" — but the consuming iteration below
/// did not, so the workaround covered one of the two. Insertion order is
/// deterministic at every use site without anyone remembering to sort.
#[derive(Debug, Default)]
struct MissingByCurrency(smallvec::SmallVec<[(Currency, smallvec::SmallVec<[usize; 2]>); 2]>);

impl MissingByCurrency {
    fn push(&mut self, currency: Currency, index: usize) {
        if let Some(i) = self.0.iter().position(|(c, _)| *c == currency) {
            self.0[i].1.push(index);
            return;
        }
        let mut indices = smallvec::SmallVec::new();
        indices.push(index);
        self.0.push((currency, indices));
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn keys(&self) -> impl Iterator<Item = &Currency> {
        self.0.iter().map(|(c, _)| c)
    }

    fn count(&self, currency: &Currency) -> usize {
        self.0
            .iter()
            .find(|(c, _)| c == currency)
            .map_or(0, |(_, v)| v.len())
    }

    fn into_iter_pairs(self) -> impl Iterator<Item = (Currency, smallvec::SmallVec<[usize; 2]>)> {
        self.0.into_iter()
    }
}

/// Beancount's `MAX_TOLERANCE_DIGITS`. A quantum carrying this many or more
/// significant digits reads as machine-derived rather than user-specified,
/// and beancount declines to quantize against it.
const MAX_TOLERANCE_DIGITS: u32 = 5;

/// Python `Decimal.normalize()` semantics, which `rust_decimal` only half
/// implements: the significant digits with trailing zeros stripped, plus the
/// power-of-ten exponent they were stripped into.
///
/// `rust_decimal` has no positive exponent, so `10000` normalizes to itself
/// (mantissa `10000`, scale 0) where Python yields `1E+4` — one digit at
/// exponent 4. Beancount's rule reads BOTH of those Python values: the digit
/// count feeds `is_tolerance_user_specified` and the exponent is the rounding
/// position, so each has to be recovered explicitly rather than taken from
/// `mantissa()` / `scale()`.
fn normalized_parts(quantum: Decimal) -> (u32, i64) {
    let normalized = quantum.normalize();
    let mut mantissa = normalized.mantissa().unsigned_abs();
    if mantissa == 0 {
        // Python: `Decimal(0).normalize()` is `0` — one digit, exponent 0.
        return (1, 0);
    }
    // `i64::from(u32)` is infallible, so there is no fallback branch that
    // could silently substitute a different exponent — and hence a different
    // rounding position — if the conversion ever went wrong.
    let mut exponent = -i64::from(normalized.scale());
    while mantissa.is_multiple_of(10) {
        mantissa /= 10;
        exponent += 1;
    }
    (mantissa.ilog10() + 1, exponent)
}

/// Round `value` to the decimal position `10^exponent` — the operation
/// Python's `Decimal.quantize` performs. Half-even, matching Python's default
/// context (and `round_dp`'s default strategy).
///
/// Returns `None` only if the power of ten needed for a positive exponent
/// leaves `rust_decimal`'s range, in which case the caller leaves the value
/// unrounded rather than guessing.
fn quantize_to_exponent(value: Decimal, exponent: i64) -> Option<Decimal> {
    if exponent <= 0 {
        let dp = u32::try_from(-exponent).ok()?;
        // `rustledger_core::round_dp_python`, not a hand-rolled
        // `round_dp` + `rescale`. Both differences from `round_dp` matter here
        // and the canonical carries both:
        //
        //   * `round_dp` never pads UP, so a value coarser than the grid came
        //     back unchanged — `(-100).round_dp(2)` is `-100`, not `-100.00`.
        //     That is what left `option "inferred_tolerance_default"
        //     "USD:0.01"` inert: it parsed, threaded, reached this function
        //     and changed nothing.
        //   * `round_dp` drops the SIGN when a small negative rounds to zero,
        //     so a residual of `-0.004` on a 0.01 grid filled `0.00` where
        //     Python fills `-0.00`. Quantized-to-zero fills are deliberately
        //     kept (see the zero-residual prune below), so that is visible
        //     output. Copilot's catch on #2052.
        return Some(rustledger_core::round_dp_python(value, dp));
    }
    // Rounding to tens or coarser. Only reachable via a tolerance >= 0.5,
    // which needs `infer_tolerance_from_cost` on a high-priced commodity or
    // an explicit `inferred_tolerance_default`.
    let mut power = Decimal::ONE;
    for _ in 0..exponent {
        power = power.checked_mul(Decimal::TEN)?;
    }
    value.checked_div(power)?.round_dp(0).checked_mul(power)
}

/// Solve an elided posting's number from a residual, quantizing it the way
/// beancount's `interpolate.quantize_with_tolerance` does.
///
/// The rounding grid is the transaction's own balance tolerance for the
/// currency, not the scale of the amounts written in it. That is what keeps
/// the result self-consistent: `quantize` rounds to the EXPONENT of
/// `tolerance * 2` (not to a multiple of it), and for any normalized decimal
/// `d = D x 10^e` with integer `D >= 1` we have `10^e <= d`, so the worst-case
/// rounding error is
///
/// ```text
/// 1/2 x 10^exponent(2t)  <=  1/2 x 2t  =  t
/// ```
///
/// — never more than the tolerance the balance validator already accepts.
/// The bound holds for every `tolerance_multiplier`, which is why the literal
/// `2` is copied from beancount rather than replaced with
/// `1 / tolerance_multiplier`: the latter reconstructs the raw quantum `q`,
/// whose half-ulp is `q/2` against a tolerance of only `q x multiplier`, and
/// so breaks the bound for every multiplier below 0.5. Beancount's own
/// `TODO(blais)` about the `2` is about where the multiplier is applied, not
/// a defect in this direction.
///
/// Rounding by tolerance also replaces an older scale-based rule that tracked
/// the maximum observed scale per currency. That rule diverged from beancount
/// three ways, all fixed here: it took the FINEST scale where beancount takes
/// the COARSEST quantum, it let a total-price annotation establish a currency's
/// precision when beancount only looks at posting units, and it carried a
/// carve-out (#274) that kept full precision whenever rounding would land on
/// zero — which is exactly when beancount rounds, and exactly the residual in
/// #2034.
#[cfg(test)]
fn round_interpolated(residual: Decimal, tolerance: Option<Decimal>) -> Decimal {
    let bound = tolerance.unwrap_or_default().abs();
    round_interpolated_bounded(residual, tolerance, |quantized| {
        residual
            .checked_add(quantized)
            .is_some_and(|left| left.abs() <= bound)
    })
}

/// `round_interpolated` (test-only) on the grid of `tolerance`, keeping the
/// quantized amount only when `keep` accepts it: when the residual it leaves
/// is within the tolerance the balance check will apply (see the guard at the
/// end). `keep` is called only when quantizing changed the number.
fn round_interpolated_bounded(
    residual: Decimal,
    tolerance: Option<Decimal>,
    keep: impl FnOnce(Decimal) -> bool,
) -> Decimal {
    let interpolated = -residual;
    let Some(exponent) = grid_exponent(tolerance) else {
        return interpolated;
    };
    let Some(quantized) = quantize_to_exponent(interpolated, exponent) else {
        return interpolated;
    };
    if quantized == interpolated {
        return quantized;
    }
    // The guard (#2591): keep the quantized amount only while the residual it
    // leaves is within the tolerance the balance check will apply, else book
    // the exact amount, which balances. An `E3001` must never land on a number
    // the author did not write.
    //
    // The grid and the check part ways in three places, and each was such an
    // `E3001`:
    //
    // * The grid's tolerance is rounded to NEAREST, the check's DOWN; they
    //   differ only past a `Decimal`'s digits, by a unit in the 28th place
    //   (#2582 review: `-2.005…` quantized to `-2.00` against `0.0049999…9`).
    // * The grid comes from the transaction as written (`prepare`, #2465); the
    //   check computes its tolerance on the BOOKED transaction, which counts a
    //   number whose currency booking read off the account's balance
    //   (`Assets:Cash  -12.3456`, #2465; `@ 1.25 USD`, #3413) and leaves out
    //   every interpolated posting (#3414). Under `*:0.005` the grid of USD
    //   is the `*` default, cents, and `12.3456` rounds to `12.35`, but the
    //   check's USD tolerance is `-12.3456`'s own `0.00005`.
    // * A number solved through a price or cost (`@ 1.25 USD`) is quantized in
    //   its own currency, but the residual lands in the price's, scaled by it.
    //
    // So `keep` judges the residual in the currency it lands in against the
    // balance check's own tolerance (`ToleranceLookup::bound`).
    //
    // Deliberately not beancount (3.2.3), which keeps the quantized amount
    // whatever it leaves and then rejects its own auto-posting ("Transaction
    // does not balance: (0.0044 USD)"). docs/reference/compatibility.md, B-20.
    if keep(quantized) {
        quantized
    } else {
        interpolated
    }
}

/// The decimal position `10^exponent` a solved number is quantized to on the
/// grid of `tolerance`, or `None` when it is not quantized: beancount's
/// `quantize_with_tolerance`, which rounds to the exponent of `tolerance * 2`
/// only when that has fewer than `MAX_TOLERANCE_DIGITS` digits.
fn grid_exponent(tolerance: Option<Decimal>) -> Option<i64> {
    // Beancount guards with a truthiness test (`if tolerance:`), so an absent
    // tolerance AND a tolerance of exactly zero both skip quantization. The
    // zero case is not theoretical — `option "inferred_tolerance_multiplier"
    // "0"` produces one, and reading it as a rounding position would mean
    // `round_dp(0)`, reviving the "0.049 becomes 0" failure of #274.
    let tolerance = tolerance.filter(|t| !t.is_zero())?;
    let quantum = tolerance.checked_mul(Decimal::TWO)?;
    let (digits, exponent) = normalized_parts(quantum);
    (digits < MAX_TOLERANCE_DIGITS).then_some(exponent)
}

/// Whether `left`, the residual a quantized amount leaves, is within
/// `bound`: the balance check's test (`|residual| <= tolerance`, with no
/// tolerance meaning an exact balance).
fn within(left: Option<Decimal>, bound: Option<Decimal>) -> bool {
    left.is_some_and(|left| left.abs() <= bound.unwrap_or_default().abs())
}

/// The tolerances interpolation rounds with: the grid it quantizes to, and the
/// bound the residual a quantized amount leaves must stay within. A plain map
/// is both; booking passes [`BookingTolerances`], whose grid comes from the
/// transaction as written and whose bound is the balance check's tolerance on
/// the booked transaction (#2591).
pub trait ToleranceLookup {
    /// The tolerance whose `2 x` last digit is the rounding grid.
    fn grid(&self, currency: &Currency) -> Option<Decimal>;
    /// The tolerance the residual a quantized amount leaves in `currency`
    /// must stay within. `booked` is the transaction being interpolated, every
    /// posting solved so far flagged ([`rustledger_core::Posting::solved`]);
    /// `cache` keeps what is computed from it for the next lookup, which a
    /// later fill cannot change (it only fills an elided posting, which has no
    /// number for the tolerance to read).
    fn bound(
        &self,
        currency: &Currency,
        booked: &Transaction,
        cache: &mut Option<rustc_hash::FxHashMap<Currency, Decimal>>,
    ) -> Option<Decimal>;
}

impl<S: std::hash::BuildHasher> ToleranceLookup
    for std::collections::HashMap<Currency, Decimal, S>
{
    fn grid(&self, currency: &Currency) -> Option<Decimal> {
        self.get(currency).copied()
    }
    fn bound(
        &self,
        currency: &Currency,
        _booked: &Transaction,
        _cache: &mut Option<rustc_hash::FxHashMap<Currency, Decimal>>,
    ) -> Option<Decimal> {
        self.get(currency).copied()
    }
}

/// Booking's tolerances: the grid of [`crate::InterpolationTolerances`], and the
/// balance check's own tolerance under `options` as the bound.
pub struct BookingTolerances<'a> {
    tolerances: &'a crate::InterpolationTolerances,
    options: &'a crate::ToleranceOptions<'a>,
}

impl ToleranceLookup for BookingTolerances<'_> {
    fn grid(&self, currency: &Currency) -> Option<Decimal> {
        let tolerances = self.tolerances;
        tolerances
            .grid
            .as_ref()
            .unwrap_or(&tolerances.written)
            .get(currency)
            .copied()
            .or(tolerances.default)
    }
    /// The canonical [`crate::transaction_tolerances`] of `booked`, which is
    /// what the balance check computes on the booked transaction: a posting
    /// still to be solved has no number to count, and a solved one is flagged
    /// and left out.
    fn bound(
        &self,
        currency: &Currency,
        booked: &Transaction,
        cache: &mut Option<rustc_hash::FxHashMap<Currency, Decimal>>,
    ) -> Option<Decimal> {
        let tolerances =
            cache.get_or_insert_with(|| crate::transaction_tolerances(booked, self.options));
        crate::balance_check_tolerance(tolerances, self.options, currency)
    }
}

/// How a units-missing posting's balance weight depends on the number we are
/// about to solve for.
///
/// The number is recovered from a residual, so the question is always "which
/// currency's residual, and scaled by what?". For a plain posting the weight
/// IS the units, and the answer is the units currency's residual unchanged.
/// For a posting carrying a cost or price the weight is `units × multiplier`
/// denominated in the cost/price currency, so the number is that currency's
/// residual DIVIDED by the multiplier, written back in the posting's own units
/// currency (#1911).
///
/// This mirrors the weight ladder in [`crate::cost_weight`] /
/// [`crate::cost_number_weight_generic`] — inverted. A new `CostNumber` variant
/// must be classified here as well as given a weight there; the `_ =>` arm
/// below fails closed (refuse to solve) rather than guessing a multiplier.
enum UnitsWeight {
    /// `weight = units`, in the posting's own units currency: a plain posting,
    /// or one whose price annotation is too incomplete to convert (matching the
    /// "fall back to units" arm of the complete-units branch).
    Units,
    /// `weight = units × multiplier`, in `currency`. Only ever constructed with
    /// a NON-ZERO multiplier, which is what makes the inverting division safe.
    Scaled {
        /// The currency the weight lands in, whose residual we solve from.
        currency: Currency,
        /// The non-zero per-unit factor.
        multiplier: Decimal,
    },
    /// The weight does not depend on the units number, so no number can be
    /// recovered from any residual. Carries the user-facing explanation.
    ///
    /// A total cost (`{{600 USD}}`) or total price (`@@ 600 USD`) contributes a
    /// CONSTANT weight — every units number balances equally, so the input is
    /// genuinely ambiguous rather than merely hard. A zero per-unit factor
    /// collapses the weight to zero for the same reason. An empty `{}` spec has
    /// no number to divide by, and a compound `{a # b}` weight
    /// (`units×a + b×signum(units)`) admits two roots; we refuse rather than
    /// pick one.
    ///
    /// Python beancount does not diagnose these — it crashes: `TypeError: bad
    /// operand type for abs(): 'type'` on a total or zero cost, and
    /// `AssertionError: Internal error; residual currency different than
    /// missing currency` on a zero price. We report
    /// [`InterpolationError::UnsolvableUnits`] instead.
    ///
    /// This MUST be an error and not a silent skip: `validate_transaction_balance`
    /// deliberately returns without checking a transaction that still has an
    /// unfilled posting, on the documented assumption that interpolation already
    /// reported the real failure. Leaving one unfilled and quiet would accept an
    /// unbalanced transaction outright.
    Undetermined {
        /// Why no number can be recovered, phrased for the ledger author.
        reason: &'static str,
    },
}

/// Classify how `posting`'s weight scales with its (missing) units number.
fn units_weight(
    posting: &rustledger_core::Posting,
    infer_currency: impl FnOnce() -> Option<Currency>,
) -> UnitsWeight {
    // Cost beats price, exactly as in `cost_weight`: a posting with both
    // annotations weighs at cost, so the price is not what we invert.
    if let Some(cost_spec) = posting.cost.as_deref() {
        return match cost_spec.number {
            Some(CostNumber::PerUnit { value }) if !value.is_zero() => {
                match crate::cost_currency_of(posting, infer_currency) {
                    Some(currency) => UnitsWeight::Scaled {
                        currency,
                        multiplier: value,
                    },
                    // A per-unit cost whose currency we cannot name gives us a
                    // multiplier but no residual to apply it to.
                    None => UnitsWeight::Undetermined {
                        reason: "the cost currency cannot be determined, so there is no \
                                 residual to solve from; name it explicitly (e.g. `{300.00 USD}`)",
                    },
                }
            }
            Some(CostNumber::PerUnit { .. }) => UnitsWeight::Undetermined {
                reason: "a zero per-unit cost makes every units number weigh zero, \
                         so the balance cannot single one out",
            },
            Some(CostNumber::Total { .. } | CostNumber::PerUnitFromTotal(_)) => {
                UnitsWeight::Undetermined {
                    reason: "a total cost `{{...}}` contributes the same weight whatever the \
                             units are, so the balance cannot single one out; write the cost \
                             per unit (`{...}`) or state the units",
                }
            }
            Some(CostNumber::Compound { .. }) => UnitsWeight::Undetermined {
                reason: "a compound cost `{a # b}` can balance at two different \
                         units numbers, one positive and one negative",
            },
            None => UnitsWeight::Undetermined {
                reason: "an empty cost spec `{}` has no cost number to solve against, \
                         and its own value is not known until lot matching",
            },
        };
    }

    if let Some(price) = posting.price.as_deref() {
        let Some(price_amt) = price.amount.as_ref().and_then(IncompleteAmount::as_amount) else {
            // A bare `@` sigil is itself a request to compute the price
            // (#1915). Together with a missing units number that is two
            // unknowns on one posting, and one residual cannot determine both.
            return UnitsWeight::Undetermined {
                reason: "the units number and the price are both missing, and a single \
                         residual cannot determine two unknowns; write one of them",
            };
        };
        return match price.kind {
            rustledger_core::PriceKind::Unit if !price_amt.number.is_zero() => {
                UnitsWeight::Scaled {
                    currency: price_amt.currency.clone(),
                    multiplier: price_amt.number,
                }
            }
            rustledger_core::PriceKind::Unit => UnitsWeight::Undetermined {
                reason: "a zero per-unit price makes every units number weigh zero, \
                         so the balance cannot single one out",
            },
            rustledger_core::PriceKind::Total => UnitsWeight::Undetermined {
                reason: "a total price `@@ ...` contributes the same weight whatever the \
                         units are, so the balance cannot single one out; write the price \
                         per unit (`@ ...`) or state the units",
            },
        };
    }

    UnitsWeight::Units
}

/// The price currency the author WROTE, whether or not they also wrote a
/// number: both `@ 1.20 USD` and `@ USD` say USD.
///
/// Deliberately wider than [`crate::price_currency_of`], which reads only a
/// COMPLETE price amount and so cannot see `@ USD` at all. That is the right
/// reading where a price's numeric contribution is what matters, but here the
/// question is "which currency does this posting's weight land in", and
/// `@ USD` answers it perfectly well. Using the narrow one made a posting
/// priced `@ USD` offer its UNITS currency as a candidate instead.
fn declared_price_currency(posting: &rustledger_core::Posting) -> Option<Currency> {
    posting
        .price
        .as_ref()
        .and_then(|p| p.amount.as_ref())
        .and_then(|amount| match amount {
            IncompleteAmount::Complete(amount) => Some(amount.currency.clone()),
            IncompleteAmount::CurrencyOnly(currency) => Some(currency.clone()),
            IncompleteAmount::NumberOnly(_) => None,
        })
}

/// The currency a bare price sigil resolves in.
///
/// **A declared currency always wins.** `@ USD` (the form beancount's own
/// parser docs call "recommended") states the answer's currency and leaves only
/// the number to compute, so there is nothing to infer and nothing we are
/// entitled to override. Inferring anyway would let `100.00 USD @ CAD` against
/// `-50.00 EUR` be written back as `@ 0.50 EUR` — substituting a currency the
/// author did not write, which is the same fabrication this module refuses
/// everywhere else.
///
/// Only a fully bare `@` / `@@` needs inference, and then the answer is the
/// currency the transaction is out of balance in: that is the residual the
/// posting has to cancel.
///
/// When nothing is known yet (every other posting is itself an unknown, so all
/// residuals are zero) fall back to the currencies the other postings are
/// denominated in. That is what lets the count rule name a group and say
/// "two unknowns in USD" rather than failing with something vaguer.
///
/// `None` when no single currency stands out, in either pass.
fn bare_price_currency(
    txn: &Transaction,
    self_index: usize,
    residuals: &Residuals,
) -> Option<Currency> {
    if let Some(declared) = declared_price_currency(&txn.postings[self_index]) {
        return Some(declared);
    }

    let candidates: Vec<&Currency> = residuals
        .iter()
        .filter(|(_, value)| !value.is_zero())
        .map(|(currency, _)| currency)
        .collect();

    if candidates.is_empty() {
        // The other postings' WEIGHT currencies, not their units currencies:
        // this posting has to cancel what they contribute to the balance, and
        // a price annotation redenominates that. `? CAD @ 1.2 USD` weighs in
        // USD, so a bare sigil facing it resolves in USD too — reading CAD off
        // its units would put the two unknowns in different groups and hide a
        // genuine ambiguity.
        let mut weights: Vec<Currency> = Vec::new();
        for (i, posting) in txn.postings.iter().enumerate() {
            if i == self_index {
                continue;
            }
            // Cost beats price beats units, the same ladder the residual scan
            // walks. A cost-bearing posting weighs in its COST currency, so
            // `HOOL {300.00 USD}` offers USD and never HOOL; reading the
            // commodity off its units would put this sigil in a different
            // group from a posting it actually competes with, and downgrade a
            // "too many unknowns in USD" into a bare imbalance report. When a
            // `{}` spec names no currency there is no candidate to offer, so
            // contribute none rather than guess.
            let currency = if posting.cost.is_some() {
                crate::cost_currency_of(posting, || None)
            } else {
                declared_price_currency(posting).or_else(|| match &posting.units {
                    Some(IncompleteAmount::Complete(amount)) => Some(amount.currency.clone()),
                    Some(IncompleteAmount::CurrencyOnly(currency)) => Some(currency.clone()),
                    _ => None,
                })
            };
            if let Some(currency) = currency
                && !weights.contains(&currency)
            {
                weights.push(currency);
            }
        }
        return match weights.as_slice() {
            [only] => Some(only.clone()),
            _ => None,
        };
    }

    match candidates.as_slice() {
        [only] => Some((*only).clone()),
        _ => None,
    }
}

/// One of a posting's three currencies, as beancount's `categorize_by_currency`
/// sees it: not written at all, written without a currency, or known.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot<'a> {
    /// The annotation is not there (no cost spec, no price).
    Absent,
    /// The annotation is there but its currency was elided.
    Missing,
    /// The currency is written.
    Known(&'a Currency),
}

/// A posting's (units, cost, price) currency [`Slot`]s, with beancount's rule
/// that a cost and a price must agree filling one from the other. Units are
/// `None` for an auto-posting: no units, no cost and no price.
///
/// A posting with no units but a cost or price (`Assets:Cash  @ 1.25 USD`)
/// is not an auto-posting: beancount parses its units as `Amount(MISSING,
/// MISSING)`, whose currency is found the way `42.50`'s is, and only a bare
/// `Assets:Cash` as the auto-posting `MISSING` (#3413).
fn currency_slots(posting: &rustledger_core::Posting) -> (Option<Slot<'_>>, Slot<'_>, Slot<'_>) {
    let units = match posting.units.as_ref() {
        Some(IncompleteAmount::Complete(amount)) => Some(Slot::Known(&amount.currency)),
        Some(IncompleteAmount::CurrencyOnly(currency)) => Some(Slot::Known(currency)),
        Some(IncompleteAmount::NumberOnly(_)) => Some(Slot::Missing),
        None if posting.cost.is_some() || posting.price.is_some() => Some(Slot::Missing),
        None => None,
    };
    let mut cost = posting.cost.as_ref().map_or(Slot::Absent, |spec| {
        spec.currency.as_ref().map_or(Slot::Missing, Slot::Known)
    });
    let mut price =
        posting
            .price
            .as_ref()
            .map_or(Slot::Absent, |price| match price.amount.as_ref() {
                Some(IncompleteAmount::Complete(amount)) => Slot::Known(&amount.currency),
                Some(IncompleteAmount::CurrencyOnly(currency)) => Slot::Known(currency),
                Some(IncompleteAmount::NumberOnly(_)) | None => Slot::Missing,
            });
    if let (Slot::Missing, Slot::Known(c)) = (cost, price) {
        cost = Slot::Known(c);
    }
    if let (Slot::Missing, Slot::Known(c)) = (price, cost) {
        price = Slot::Known(c);
    }
    (units, cost, price)
}

/// The currency a units number written WITHOUT one (`Assets:Foo  42.50`) is
/// in, for every such posting of `txn` (#2465), and the currency of the units
/// of a posting that has a cost or price but no units at all
/// (`Assets:Cash  @ 1.25 USD`, #3413), whose number interpolation then solves.
///
/// **This is Python beancount's rule, ported from `booking_full.
/// categorize_by_currency`, not a rule of our own.** For each such posting:
///
/// 1. If it carries no cost and no price, it is the transaction's ONLY
///    posting whose currency is still undetermined, and every other posting
///    (auto-postings aside) falls in ONE currency group, it takes that
///    group's currency. A posting's group is its cost currency, else its
///    price currency, else its units currency.
/// 2. Otherwise it takes the currency the account already holds, if the
///    account's balance before this transaction holds exactly one currency
///    (`held` returns that balance; zero positions do not count).
/// 3. Otherwise it is refused with [`InterpolationError::CannotInferCurrency`].
///
/// Step 2 is what lets a posting carrying a cost or price resolve: the cost
/// or price names ITS OWN currency, never the commodity being counted, so
/// `-5 {300 USD}` is five of something and only the account can say what,
/// and `@ 1.25 USD` is so many of something at 1.25 USD each. A posting
/// with no units at all always carries a cost or price (else it is an
/// auto-posting), so only step 2 applies to it.
///
/// Both the residual and an `open` directive's currency list are deliberately
/// NOT consulted, because beancount consults neither. An earlier rule here
/// (#1920) read the currency off the one non-zero residual; that accepted
/// `5.00` as EUR in a transaction whose other postings span USD and EUR, which
/// beancount refuses, and it is a guess at a typo rather than a reading of
/// anything the author wrote.
///
/// Running balances do not include `pad` postings, because padding runs after
/// booking — in beancount and here alike — so an account funded only by a pad
/// holds nothing at this point.
///
/// `held` is `|_| None` for a caller with no running balances (the free
/// [`interpolate`] function), which leaves step 1 alone. The booking engine
/// passes its inventories, and must resolve BEFORE booking a reduction, which
/// needs the commodity to find the lot. The two can only differ by the free
/// function refusing what the engine resolves from a balance, never by a
/// different currency, because step 1 outranks step 2. The LSP's inlay hints
/// (`rustledger-lsp/src/handlers/inlay_hints.rs`) are the one consumer of the
/// free function that sees unbooked input, and document that they show no
/// hint in that case. A posting with no units beside a price or cost
/// (`Assets:Cash  @ 1.25 USD`, #3413) is always that case: only step 2 can
/// name its currency, so the free function refuses it, and the hint that used
/// to show it solved in the price currency (`-500 USD`) is gone.
///
/// Tolerances must still be inferred from the transaction as WRITTEN, before
/// this fills anything in: beancount's tolerance for the posting's precision
/// lands under its MISSING currency, so it never loosens the currency the
/// posting resolves to (see `BookingEngine::book_interpolate_apply`).
///
/// # Errors
///
/// [`InterpolationError::CannotInferCurrency`] for the first such posting no
/// step resolves.
pub fn resolve_elided_units_currencies<'a>(
    txn: &Transaction,
    held: impl Fn(&rustledger_core::Account) -> Option<&'a rustledger_core::Inventory>,
) -> Result<Vec<(usize, Currency)>, InterpolationError> {
    resolve_elided_currencies(txn, held).units_or_refuse(txn)
}

/// What [`resolve_elided_currencies`] resolved: a currency for every units
/// number written without one (and every posting with no units but a cost
/// or price), for every cost spec written without one, and for every price
/// number written without one on a posting whose units number is missing,
/// that beancount's rule resolves.
#[derive(Debug, Default)]
pub struct ElidedCurrencies {
    /// `(posting index, currency)` for each currency-less units number, or
    /// posting with no units but a cost or price; `None` where no step
    /// resolves it.
    units: Vec<(usize, Option<Currency>)>,
    /// The currencies of the cost specs naming none.
    pub costs: ElidedCosts,
    /// `(posting index, currency)` for each price written as a number alone
    /// (`@ 1.25`) on a posting without a cost whose units number is missing
    /// (`Assets:Cash  @ 1.25`, `Assets:Cash  EUR @ 1.25`), where beancount's
    /// rule resolves it (#3413): the one currency group the other postings
    /// fall in when this is the only undetermined posting, else the one cost
    /// currency the account's lots are held in. Interpolation then solves
    /// the units at that price; with the price currency unknown it cannot.
    pub prices: Vec<(usize, Currency)>,
}

/// The currency of each cost spec written without one (`{}`, `{11.00}`,
/// `{2020-01-02}`), by posting index.
#[derive(Debug, Default)]
pub struct ElidedCosts {
    /// Beancount's answer, for each spec its rule resolves.
    pub costs: Vec<(usize, Currency)>,
    /// For a spec whose answer is its own commodity (`10 X` moved in beside
    /// `-4 X {}`), the account's one cost currency (or `None`), which a
    /// REDUCTION takes instead: no lot of X is held at a cost in X, so the
    /// commodity's own postings say nothing about which lot is sold. An
    /// augmentation keeps beancount's answer and is booked at a cost in X, as
    /// beancount books it (#2571 review).
    pub reduction_overrides: Vec<(usize, Option<Currency>)>,
}

impl ElidedCurrencies {
    /// The units currencies, or [`InterpolationError::CannotInferCurrency`]
    /// for the first currency-less units number no step resolves.
    pub fn units_or_refuse(
        self,
        txn: &Transaction,
    ) -> Result<Vec<(usize, Currency)>, InterpolationError> {
        self.units
            .into_iter()
            .map(|(i, currency)| {
                currency
                    .map(|c| (i, c))
                    .ok_or_else(|| InterpolationError::CannotInferCurrency {
                        account: txn.postings[i].account.clone(),
                    })
            })
            .collect()
    }
}

/// [`resolve_elided_units_currencies`], plus the currency of every cost spec
/// written without one (#2571).
///
/// Both come out of ONE categorization of the transaction as written, as in
/// beancount's `categorize_by_currency`, because each counts the other: a
/// currency-less units number is an unknown that keeps a `{}` from taking the
/// other postings' currency, and resolving the units first and the cost
/// afterwards would let it.
///
/// A cost spec's currency, when not written:
///
/// 1. is its price's currency, when the posting has a priced currency
///    (beancount: "cost-currency and price-currency must match");
/// 2. else, when it is the transaction's only posting whose group is
///    undetermined and every other posting (auto-postings aside) falls in ONE
///    currency group, that group's currency;
/// 3. else the one cost currency the account's lots are held in before this
///    transaction (beancount's `Inventory.cost_currencies`, across every
///    commodity the account holds).
///
/// Step 2 is what refuses `-1 HOOL {}` beside `Assets:Cash 13.00 USD` when the
/// lots cost EUR: the sale's cost currency is USD, no lot matches, and the
/// EUR lot is not sold for a "gain" in two currencies with no rate between
/// them.
///
/// Two departures from beancount, both where its rule refuses a well-defined
/// sale that booked before #2571 (compatibility.md, Known Differences 17):
///
/// - A SALE skips a group that is its own commodity. Beside `10 X` moved in
///   from elsewhere, beancount gives `-4 X {}` the cost currency X, which no
///   lot of X is held in, and finds no position.
/// - A cost spec no step resolves is left out of `costs`. Beancount refuses
///   such a posting ("Failed to categorize posting"), and so does booking a
///   sale, unless every other posting is an auto-posting: then it sells by the
///   account's method as before, and the auto-postings absorb whatever
///   currency that lot cost.
pub fn resolve_elided_currencies<'a>(
    txn: &Transaction,
    held: impl Fn(&rustledger_core::Account) -> Option<&'a rustledger_core::Inventory>,
) -> ElidedCurrencies {
    // (index, plain unknown) for each currency-less units number, and
    // (index, price-or-None) for each cost spec naming no currency.
    let mut targets: Vec<(usize, bool)> = Vec::new();
    let mut cost_targets: Vec<(usize, Option<&Currency>)> = Vec::new();
    // Each cost-less posting priced `@ 1.25` whose units number is missing.
    let mut price_targets: Vec<usize> = Vec::new();
    let mut group: Option<&Currency> = None;
    let mut several_groups = false;
    let mut unknowns = 0usize;
    for (i, posting) in txn.postings.iter().enumerate() {
        let (units, cost, price) = currency_slots(posting);
        if units.is_none() && price == Slot::Absent {
            // An auto-posting: grouped separately, never a candidate.
            continue;
        }
        let bucket = match (cost, price, units) {
            (Slot::Known(c), _, _) | (_, Slot::Known(c), _) => Some(c),
            (Slot::Absent, Slot::Absent, Some(Slot::Known(c))) => Some(c),
            _ => None,
        };
        match bucket {
            Some(c) => match group {
                None => group = Some(c),
                Some(g) if g != c => several_groups = true,
                Some(_) => {}
            },
            None => unknowns += 1,
        }
        if units == Some(Slot::Missing) {
            let plain = cost == Slot::Absent && price == Slot::Absent;
            targets.push((i, plain && bucket.is_none()));
        }
        if posting
            .cost
            .as_ref()
            .is_some_and(|spec| spec.currency.is_none())
        {
            // `currency_slots` has already filled the cost from the price.
            cost_targets.push((
                i,
                match cost {
                    Slot::Known(c) => Some(c),
                    _ => None,
                },
            ));
        }
        if cost == Slot::Absent
            && matches!(
                posting.price.as_deref().and_then(|p| p.amount.as_ref()),
                Some(IncompleteAmount::NumberOnly(_))
            )
            && matches!(
                posting.units,
                None | Some(IncompleteAmount::CurrencyOnly(_))
            )
        {
            price_targets.push(i);
        }
    }
    let sole_group = if unknowns == 1 && !several_groups {
        group
    } else {
        None
    };

    let mut units = Vec::with_capacity(targets.len());
    for (i, plain_unknown) in targets {
        let posting = &txn.postings[i];
        let from_group = if plain_unknown {
            sole_group.cloned()
        } else {
            None
        };
        let currency = from_group.or_else(|| {
            let inventory = held(&posting.account)?;
            match inventory.currencies().as_slice() {
                [only] => Some(Currency::from(*only)),
                _ => None,
            }
        });
        units.push((i, currency));
    }

    let mut costs = ElidedCosts::default();
    for (i, from_price) in cost_targets {
        // The posting's own commodity as the group: a sale reads the account
        // instead (see `ElidedCosts::reduction_overrides`). Beancount takes
        // the group anyway and refuses a sale it cannot match
        // (compatibility.md, Known Differences 17).
        let commodity: Option<&Currency> = match &txn.postings[i].units {
            Some(IncompleteAmount::Complete(amount)) => Some(&amount.currency),
            Some(IncompleteAmount::CurrencyOnly(currency)) => Some(currency),
            // A number with no currency, or no units at all beside the cost
            // (`Assets:Stock  {}`): the currency resolved above, if any.
            Some(IncompleteAmount::NumberOnly(_)) | None => units
                .iter()
                .find(|(j, _)| *j == i)
                .and_then(|(_, c)| c.as_ref()),
        };
        let from_account = || held_cost_currency(held(&txn.postings[i].account)?);
        let currency = from_price.or(sole_group).cloned().or_else(from_account);
        let own_commodity = sole_group.is_some_and(|g| Some(g) == commodity);
        if from_price.is_none() && own_commodity {
            costs.reduction_overrides.push((i, from_account()));
        }
        if let Some(currency) = currency {
            costs.costs.push((i, currency));
        }
    }

    // A price number without its currency, as beancount fills the price
    // currency of an undetermined posting: the sole group, else the one cost
    // currency the account holds lots in (`Inventory.cost_currencies`).
    let prices = price_targets
        .into_iter()
        .filter_map(|i| {
            let currency = sole_group
                .cloned()
                .or_else(|| held_cost_currency(held(&txn.postings[i].account)?))?;
            Some((i, currency))
        })
        .collect();
    ElidedCurrencies {
        units,
        costs,
        prices,
    }
}

/// The one currency `inventory`'s lots are held at cost in, across every
/// commodity it holds, or `None` for none or several. Beancount's
/// `Inventory.cost_currencies`, which never sees an empty position. Answered
/// from the inventory's index rather than a walk of every lot, which made
/// `{}` sales O(lots) each (#2604).
fn held_cost_currency(inventory: &rustledger_core::Inventory) -> Option<Currency> {
    inventory.sole_cost_currency()
}

/// Which residual an elided posting's unknown will be solved from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnknownGroup {
    /// Solved from this currency's residual. For a posting carrying a per-unit
    /// cost or price this is the COST/PRICE currency, not the units currency
    /// (#1911) — that is the whole reason this cannot be eyeballed from the
    /// posting's units.
    Currency(Currency),
    /// A fully-elided posting (`Assets:Cash` with no amount at all). Which
    /// currency it absorbs is not knowable until the residuals are, so
    /// interpolation assigns it late — and may split it across several
    /// currencies.
    Unassigned,
}

/// The currency group each of `txn`'s elided postings will be solved in.
///
/// **Canonical grouping.** [`interpolate`] solves per this grouping, and
/// `rustledger-validate`'s E3002 check enforces "at most one unknown per group"
/// against it. Both go through the same private `units_weight` classifier in
/// this module, so the rule cannot drift
/// between the pre-booking diagnostic and the solver that actually runs
/// (#1914 — the validator previously grouped by the posting's own units
/// currency, then summed across groups anyway, and rejected two elided
/// postings that were in different currencies entirely).
///
/// Postings with a complete amount are omitted, as are shapes that
/// [`interpolate`] refuses outright ([`InterpolationError::UnsolvableUnits`]):
/// those get a precise message naming the offending annotation, which a
/// generic "too many unknowns" would only obscure.
///
/// Bare price sigils (`@` / `@@` with no amount) are also omitted, even though
/// they ARE unknowns for the same one-per-group rule (#1915). Which group they
/// fall in depends on the residuals, which this function deliberately does not
/// compute — reproducing that here would be a second implementation of the
/// grouping, the drift this function exists to prevent. `interpolate` reports
/// them instead, one phase later.
#[must_use]
pub fn elided_unknown_groups(txn: &Transaction) -> Vec<(usize, UnknownGroup)> {
    let mut inferred_cost_currency: Option<Option<Currency>> = None;
    let mut groups = Vec::new();

    for (i, posting) in txn.postings.iter().enumerate() {
        match &posting.units {
            // Nothing to solve.
            Some(IncompleteAmount::Complete(_)) => {}
            Some(IncompleteAmount::CurrencyOnly(units_currency)) => {
                match units_weight(posting, || {
                    inferred_cost_currency
                        .get_or_insert_with(|| crate::infer_cost_currency_from_postings(txn))
                        .clone()
                }) {
                    UnitsWeight::Units => {
                        groups.push((i, UnknownGroup::Currency(units_currency.clone())));
                    }
                    UnitsWeight::Scaled { currency, .. } => {
                        groups.push((i, UnknownGroup::Currency(currency)));
                    }
                    UnitsWeight::Undetermined { .. } => {}
                }
            }
            // Never an unknown for this rule. The number is written, so such a
            // posting contributes a KNOWN weight once its currency is read off
            // the balance; it does not compete for a residual the way an elided
            // posting does (#1920). Its currency comes from
            // `resolve_elided_units_currencies` (#2465), and one that cannot be
            // resolved is refused there, which again is not this rule's
            // business.
            Some(IncompleteAmount::NumberOnly(_)) => {}
            // No units but a cost or price (`Assets:Cash  @ 1.25 USD`): its
            // units currency comes from the account's balance
            // (`resolve_elided_currencies`, #3413), and its number from the
            // residual its weight lands in, exactly as for `EUR @ 1.25 USD`.
            None if posting.cost.is_some() || posting.price.is_some() => {
                match units_weight(posting, || {
                    inferred_cost_currency
                        .get_or_insert_with(|| crate::infer_cost_currency_from_postings(txn))
                        .clone()
                }) {
                    UnitsWeight::Scaled { currency, .. } => {
                        groups.push((i, UnknownGroup::Currency(currency)));
                    }
                    // Unreachable (a cost or price is there), and refused by
                    // `interpolate` like `Undetermined`: not grouped.
                    UnitsWeight::Units | UnitsWeight::Undetermined { .. } => {}
                }
            }
            None => groups.push((i, UnknownGroup::Unassigned)),
        }
    }

    groups
}

/// Elided postings that compete for one residual, so interpolation cannot
/// solve them: what `rustledger-validate` reports as E3002.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct AmbiguousElision {
    /// The posting the diagnostic belongs on, by index into `txn.postings`.
    ///
    /// Where beancount reports it (`parser/booking_full.py`): with more than
    /// one fully-elided posting ("auto-posting"), its "You may not have more
    /// than one auto-posting per currency" goes on the LAST of them; otherwise
    /// its "Too many missing numbers for currency group" goes on the first
    /// unknown, in posting order, of the crowded group (beancount sorts a
    /// group's postings by index, and a fully-elided posting is one of every
    /// group's unknowns).
    pub posting: usize,
    /// Currency groups holding more than one unknown, with their counts, in
    /// order of first appearance.
    pub crowded: Vec<(Currency, u32)>,
    /// How many elided unknowns the transaction has in all.
    pub unknowns: usize,
    /// Whether one of them is fully elided, so it joins every group.
    pub has_unassigned: bool,
    /// Indices of every elided unknown, in posting order.
    pub postings: Vec<usize>,
}

impl AmbiguousElision {
    /// The posting of `txn` the E3002 is reported on, or `None` when it goes
    /// on the transaction instead: [`Self::posting`] when that posting has a
    /// source location, else the transaction (a synthesized posting has no
    /// line of its own).
    ///
    /// The one placement rule: the validator places the E3002 by it, and the
    /// loader and WASM find that E3002 by it, so they cannot drift (#2998).
    #[must_use]
    pub fn located_posting<'a>(
        &self,
        txn: &'a Transaction,
    ) -> Option<&'a rustledger_core::Spanned<rustledger_core::Posting>> {
        txn.postings.get(self.posting).filter(|p| {
            rustledger_core::is_source_file_id(p.file_id) && p.span != rustledger_core::Span::ZERO
        })
    }
}

/// The E3002 condition on `txn`, or `None` when interpolation can solve every
/// elided posting.
///
/// From the canonical grouping ([`elided_unknown_groups`]): more than one
/// unknown in one currency group, or a fully-elided posting beside any other
/// unknown (it can absorb any residual, so beancount refuses the combination
/// outright).
///
/// Shared by the validator, which reports it, and by every booking surface,
/// which uses [`crate::BookingError::restates_ambiguous_elision`] to leave out
/// the booking failure that is this same refusal in other words (#2998).
#[must_use]
pub fn ambiguous_elision(txn: &Transaction) -> Option<AmbiguousElision> {
    // Every unknown `elided_unknown_groups` returns is a posting counted
    // here, and the condition below needs at least two of them (two in one
    // currency group, or a fully-elided posting beside another). With fewer
    // than two the answer is `None` without building the groups, which is
    // every ordinary transaction: the `Vec` they allocate was ~2% of
    // `rledger check` on a ledger of sales into an elided gains posting. A
    // bound, not a second classifier: the grouping stays the one in
    // `elided_unknown_groups`.
    let candidates = txn
        .postings
        .iter()
        .filter(|p| matches!(p.units, None | Some(IncompleteAmount::CurrencyOnly(_))))
        .count();
    if candidates < 2 {
        return None;
    }
    ambiguous_among(&elided_unknown_groups(txn))
}

/// [`ambiguous_elision`] from the transaction's [`elided_unknown_groups`].
fn ambiguous_among(groups: &[(usize, UnknownGroup)]) -> Option<AmbiguousElision> {
    let mut per_currency: Vec<(Currency, u32, usize)> = Vec::new();
    let mut unassigned: Vec<usize> = Vec::new();
    for (i, group) in groups {
        match group {
            UnknownGroup::Currency(c) => match per_currency.iter_mut().find(|(k, _, _)| k == c) {
                Some(entry) => entry.1 += 1,
                None => per_currency.push((c.clone(), 1, *i)),
            },
            UnknownGroup::Unassigned => unassigned.push(*i),
        }
    }
    let ambiguous = if unassigned.is_empty() {
        per_currency.iter().any(|&(_, n, _)| n > 1)
    } else {
        groups.len() > 1
    };
    if !ambiguous {
        return None;
    }
    let posting = if unassigned.len() > 1 {
        // `unassigned` is in posting order: beancount names the last one.
        *unassigned.last()?
    } else {
        // The first unknown, in posting order, of a crowded group. With one
        // fully-elided posting it joins every group, so every group holding
        // an unknown of its own is crowded and the elided posting is one of
        // its unknowns; without one, only groups of two or more count.
        let threshold = if unassigned.is_empty() { 2 } else { 1 };
        per_currency
            .iter()
            .filter(|&&(_, n, _)| n >= threshold)
            .map(|&(_, _, first)| first)
            .chain(unassigned.first().copied())
            .min()?
    };
    Some(AmbiguousElision {
        posting,
        crowded: per_currency
            .into_iter()
            .filter(|&(_, n, _)| n > 1)
            .map(|(c, n, _)| (c, n))
            .collect(),
        unknowns: groups.len(),
        has_unassigned: !unassigned.is_empty(),
        postings: groups.iter().map(|&(i, _)| i).collect(),
    })
}

/// Interpolate missing amounts in a transaction.
///
/// This function:
/// 1. Identifies postings with missing amounts
/// 2. For each currency, calculates the residual
/// 3. Fills in the missing amount to balance
///
/// # Rules
///
/// - At most one posting per currency can have a missing amount
/// - If a posting has a cost spec with a currency, that currency is used
/// - Otherwise, the posting gets the residual that makes the transaction balance
///
/// # TLA+ Specification
///
/// Implements invariants from `Interpolation.tla` (post-#1030 redesign for
/// N postings + multi-currency + cost-unknowns):
/// - `AtMostOneUnknownPerCurrency`: For each currency group, at most one
///   posting may be "unknown" — either a missing amount (counts toward
///   the units currency) or an empty cost spec like `{}` (counts toward
///   the cost currency, since the cost-basis weight is unresolved until
///   booking-pass lot matching). Returns `MultipleMissing` if violated.
/// - `CompleteImpliesValidated`: Interpolation only completes the
///   transaction when the validation rule holds.
///
/// The spec models the structural validation rule, not the residual
/// arithmetic that produces filled amounts — see `Interpolation.tla`'s
/// header for the scope rationale.
///
/// See: `spec/tla/Interpolation.tla`
///
/// # Example
///
/// ```ignore
/// let txn = Transaction::new(date, "Test")
///     .with_synthesized_posting(Posting::new("Expenses:Food", Amount::new(dec!(50.00), "USD")))
///     .with_synthesized_posting(Posting::auto("Assets:Cash"));
///
/// let result = interpolate(&txn)?;
/// // Assets:Cash now has -50.00 USD
/// ```
pub fn interpolate(transaction: &Transaction) -> Result<InterpolationResult, InterpolationError> {
    let policy = crate::TolerancePolicy::default();
    interpolate_with_tolerances(transaction, &policy.options())
}

/// [`interpolate`], with the ledger's own tolerance knobs.
///
/// The solved number is quantized against the transaction's balance tolerance
/// (see `round_interpolated`), so a ledger that sets
/// `tolerance_multiplier`, `infer_tolerance_from_cost` or
/// `inferred_tolerance_default` must pass them here or interpolation and the
/// balance validator will be reasoning about different tolerances.
///
/// Derives the tolerances from `transaction` itself. If the transaction has
/// already been BOOKED, use [`interpolate_with_tolerance_map`] instead and
/// derive them from the pre-booking form — see that function for why.
///
/// # Errors
/// Same as [`interpolate`].
pub fn interpolate_with_tolerances(
    transaction: &Transaction,
    tolerance_options: &crate::ToleranceOptions<'_>,
) -> Result<InterpolationResult, InterpolationError> {
    let tolerances = crate::interpolation_tolerances(transaction, tolerance_options);
    interpolate_with_interpolation_tolerances(transaction, &tolerances, tolerance_options)
}

/// [`interpolate`], quantizing against a tolerance map the caller supplies.
///
/// Exists because the tolerances must come from the transaction as the USER
/// WROTE IT, which is not always the transaction being interpolated. Beancount
/// computes them in `booking_full.book` from `entry.postings` — the parsed,
/// pre-booking postings, where a `{}` cost spec is still empty — and only then
/// books and interpolates.
///
/// Deriving them from the booked form instead is not a subtle difference. An
/// empty `{}` resolves to the matched lot's per-unit cost, which is routinely a
/// 26+ digit quotient (`total / units`). With `infer_tolerance_from_cost` on,
/// that number multiplies into the tolerance, whose quantum then carries far
/// more than 5 significant digits — so `is_tolerance_user_specified` rejects it
/// and quantization is skipped entirely, leaking the full 26-digit residual
/// into the ledger. On
/// `testdata_source_healthequity_test_matching_journal.beancount` that is the
/// difference between beancount's `-36.730 USD` (pre-booking tolerance 0.0955,
/// quantum 0.191, 3dp) and `-36.73000000000000000000000000`.
///
/// The map is also never rebuilt from the partially-filled result, so a solved
/// number can never feed the tolerance that rounds it.
///
/// # Errors
/// Same as [`interpolate`].
/// Restores the postings interpolation touched, so a failure leaves the
/// transaction exactly as the author wrote it.
///
/// A failed transaction is not discarded — `run_booking` partitions it into
/// `failed` and `finalize` merges it back into `Ledger.directives`, so a user
/// sees it. Leaving a half-interpolated one there would show amounts nobody
/// wrote and booking rejected.
///
/// Saving the touched postings rather than cloning the whole transaction is
/// the point: interpolation fills one or two postings, so this copies one or
/// two, where the clone it replaced copied every posting and allocated a
/// vector to hold them, on every transaction, purely so a rare failure could
/// be undone.
#[derive(Default)]
pub struct Rollback {
    /// `(index, posting as it was)`, first write per index wins.
    saved: smallvec::SmallVec<[(usize, rustledger_core::Spanned<rustledger_core::Posting>); 2]>,
    /// Posting count before the first append, if anything was appended.
    original_len: Option<usize>,
    /// `(index, posting as removed)` for each posting the zero-fill prune
    /// took out, in removal order.
    ///
    /// The prune is the last thing interpolation does, but interpolation is
    /// not the last fallible step: `apply` runs after it, and when `apply`
    /// fails (an inventory sum past `Decimal`'s range) this record undoes a
    /// transaction the prune has already shortened (#3196). A removal shifts
    /// every later index, so [`Self::restore`] re-inserts these first, at the
    /// positions they were taken from, before anything else addresses a
    /// posting by index.
    ///
    /// A `Vec`, not a `SmallVec`: a prune is rare, an empty `Vec` allocates
    /// nothing, and the record stays small (see `PreBooked`).
    removed: Vec<(usize, rustledger_core::Spanned<rustledger_core::Posting>)>,
    /// Whether interpolation wrote nothing and found every currency's
    /// residual exactly zero: see [`Self::residual_zero`].
    residual_zero: bool,
}

impl Rollback {
    /// Whether interpolation left the transaction exactly as it was handed
    /// in (it solved, wrote, appended and removed nothing) and found every
    /// currency's residual to be exactly zero in `rust_decimal`, with none
    /// out of its range and no weight a product `rust_decimal` rounded
    /// (#3460).
    ///
    /// That is the fast tier of the balance check
    /// ([`crate::residual_is_zero`]) on the transaction as it
    /// now stands, found as a by-product: with nothing written,
    /// interpolation's residual IS that sum, posting by posting in the same
    /// order through the same weights (`cost_weight`, and the price product
    /// `|units| × price × signum` or `total × signum` that
    /// `price_weight_generic` computes), each added with the same
    /// `checked_add` from zero. A transaction with a weight unknown to
    /// interpolation (an elided amount, a bare price, a price number with no
    /// currency, an empty `{}` with a known cost currency) is solved or
    /// refused, so it is never `true` here; one whose cost currency cannot be
    /// told contributes nothing to either sum.
    ///
    /// The late validator skips its own `residual_is_zero` for such a
    /// transaction when booking hands it this verdict
    /// ([`crate::BookingRecord`]); in debug builds it still recomputes and
    /// asserts agreement (`validate_transaction_balance`).
    #[must_use]
    pub const fn residual_zero(&self) -> bool {
        self.residual_zero
    }

    /// Whether interpolation has written nothing to the transaction.
    fn is_pristine(&self) -> bool {
        self.saved.is_empty() && self.original_len.is_none() && self.removed.is_empty()
    }

    fn touch(&mut self, txn: &Transaction, idx: usize) {
        if !self.saved.iter().any(|(i, _)| *i == idx) {
            self.saved.push((idx, txn.postings[idx].clone()));
        }
    }

    fn note_push(&mut self, txn: &Transaction) {
        self.original_len.get_or_insert(txn.postings.len());
    }

    /// Removes posting `idx` from `txn`, keeping it and its index so
    /// [`Self::restore`] can put it back. See the `removed` field.
    fn remove(&mut self, txn: &mut Transaction, idx: usize) {
        let posting = txn.postings.remove(idx);
        self.removed.push((idx, posting));
    }

    /// Put `txn` back the way it was before interpolation touched it.
    ///
    /// Call this when a step AFTER interpolation fails — `apply`, in
    /// `book_interpolate_apply`. Interpolation rolls itself back on its own
    /// failure, so a `Rollback` handed to a caller has already been used if
    /// interpolation was the thing that failed.
    pub fn restore(self, txn: &mut Transaction) {
        // Undo in the reverse order of the edits. The prune's removals came
        // last, so they go back first, in reverse removal order: each
        // re-insert lands at the index it was removed from, which leaves the
        // vector the appends and saves below were recorded against (#3196).
        // A removed posting that had been appended comes back too, for the
        // truncate to drop.
        for (idx, posting) in self.removed.into_iter().rev() {
            txn.postings.insert(idx, posting);
        }
        // Then the appended postings, so the indices below address the same
        // postings they were saved from.
        if let Some(len) = self.original_len {
            txn.postings.truncate(len);
        }
        for (idx, posting) in self.saved {
            if let Some(slot) = txn.postings.get_mut(idx) {
                *slot = posting;
            }
        }
    }
}

/// Interpolate `transaction` in place.
///
/// On `Err` the transaction is left exactly as it was passed in; see
/// [`Rollback`].
///
/// # Errors
///
/// Propagates every [`InterpolationError`] the analysis can raise.
pub fn interpolate_in_place<S: std::hash::BuildHasher>(
    transaction: &mut Transaction,
    tolerances: &std::collections::HashMap<Currency, Decimal, S>,
) -> Result<(Vec<usize>, HashMap<Currency, Decimal>), InterpolationError> {
    interpolate_capturing(transaction, tolerances)
        .map(|((filled, residuals), _)| (filled, residuals.into_map()))
}

/// [`interpolate_in_place`] with booking's grid and bound (#2582, #2591):
/// `tolerances` from the transaction as written, `options` the ledger's. Hands
/// back the [`Rollback`] so a caller that does more fallible work afterwards —
/// `apply`, in `book_interpolate_apply` — can put the transaction back if its
/// own step fails.
pub fn interpolate_in_place_undoable_with(
    transaction: &mut Transaction,
    tolerances: &crate::InterpolationTolerances,
    options: &crate::ToleranceOptions<'_>,
) -> Result<Rollback, InterpolationError> {
    interpolate_capturing(
        transaction,
        &BookingTolerances {
            tolerances,
            options,
        },
    )
    .map(|(_, rollback)| rollback)
}

/// [`interpolate_with_tolerance_map`] with booking's grid and bound (#2582,
/// #2591), as [`interpolate_in_place_undoable_with`].
pub fn interpolate_with_interpolation_tolerances(
    transaction: &Transaction,
    tolerances: &crate::InterpolationTolerances,
    options: &crate::ToleranceOptions<'_>,
) -> Result<InterpolationResult, InterpolationError> {
    let mut owned = transaction.clone();
    let (filled_indices, residuals) = interpolate_capturing(
        &mut owned,
        &BookingTolerances {
            tolerances,
            options,
        },
    )
    .map(|(found, _)| found)?;
    Ok(InterpolationResult {
        transaction: owned,
        filled_indices,
        residuals: residuals.into_map(),
    })
}

/// Runs the analysis, restoring `transaction` if it fails.
fn interpolate_capturing(
    transaction: &mut Transaction,
    tolerances: &impl ToleranceLookup,
) -> Result<((Vec<usize>, Residuals), Rollback), InterpolationError> {
    let mut rollback = Rollback::default();
    match interpolate_inner(transaction, tolerances, &mut rollback) {
        Ok(found) => Ok((found, rollback)),
        Err(e) => {
            rollback.restore(transaction);
            Err(e)
        }
    }
}

/// [`interpolate_in_place`] against a copy, for callers that only have a
/// `&Transaction`.
///
/// # Errors
///
/// Propagates every [`InterpolationError`] the analysis can raise.
pub fn interpolate_with_tolerance_map<S: std::hash::BuildHasher>(
    transaction: &Transaction,
    tolerances: &std::collections::HashMap<Currency, Decimal, S>,
) -> Result<InterpolationResult, InterpolationError> {
    let mut owned = transaction.clone();
    let (filled_indices, residuals) = interpolate_in_place(&mut owned, tolerances)?;
    Ok(InterpolationResult {
        transaction: owned,
        filled_indices,
        residuals,
    })
}

/// Booking skips this function for a transaction `is_simple` admits (in
/// `book.rs`): every units number and price written in full, no cost spec.
/// It relies on this function writing nothing to such a transaction and
/// refusing nothing, so that its only output there is the `residual_zero`
/// verdict, which `crate::residual_is_zero` computes instead. A change that
/// makes this write to, or refuse, such a transaction must narrow
/// `is_simple`; its debug-build drift guard runs this on every transaction it
/// admits and fails on any difference.
///
/// Every posting whose units, price or cost number it solves comes back with
/// [`rustledger_core::Posting::solved`] set, which the balance check's
/// tolerance reads (#3414), so no caller has to mark a copy first. A currency
/// it only infers beside a written number (`42.50`, `@ 1.20`) is not a solved
/// number and sets nothing, as beancount marks `__automatic__` only where the
/// number was missing.
fn interpolate_inner(
    transaction: &mut Transaction,
    tolerances: &impl ToleranceLookup,
    rollback: &mut Rollback,
) -> Result<(Vec<usize>, Residuals), InterpolationError> {
    let mut filled_indices = Vec::new();
    // The balance check's tolerances on the booked transaction, computed the
    // first time a quantized amount needs judging (`ToleranceLookup::bound`).
    let mut bound_cache = None;
    // Fills whose RESIDUAL was already exactly zero, as opposed to fills that
    // merely quantized to zero. Beancount treats the two differently and so
    // does the prune at the end of this function — see it for why.
    let mut zero_residual_fills: std::collections::HashSet<usize> =
        std::collections::HashSet::new();

    // Computed up front, from the transaction as it was handed in.
    //
    // This used to be memoized behind a closure that borrowed `transaction`,
    // which was sound while interpolation worked on a clone: the source was
    // pristine whenever the closure first fired, so the answer did not depend
    // on when. Writing through the same reference removes that, and a lazy
    // read would see whatever had already been filled. The scan returns at the
    // first simple posting carrying units, so paying for it eagerly is a few
    // dozen instructions against the ~1,200 the clone cost.
    let inferred_cost_currency = crate::infer_cost_currency_from_postings(transaction);

    // Calculate initial residuals from postings with amounts
    let mut residuals = Residuals::default();
    // Currencies whose running residual left `rust_decimal`'s range (#1863).
    let mut unrepresentable: std::collections::HashSet<Currency> = std::collections::HashSet::new();
    // The currencies a product `Decimal` had to round was summed into
    // (#3460). Empty, and unallocated, for every ordinary transaction.
    let mut rounded: Vec<Currency> = Vec::new();
    let mut missing_by_currency = MissingByCurrency::default();
    let mut unassigned_missing: smallvec::SmallVec<[usize; 2]> = smallvec::SmallVec::new();

    // `tolerances` (computed above from the INPUT transaction) is the rounding
    // grid for every solved number — see `round_interpolated`. It comes from
    // `interpolation_tolerances`, the same computation as the balance
    // validator's `transaction_tolerances`, so interpolation cannot round to a
    // precision the validator would then reject. The two differ only for a
    // tolerance needing more digits than a `Decimal` holds, which the grid
    // rounds to nearest and the check rounds down (#2582).
    //
    // Only NON-INTEGER posting units establish a tolerance, so a currency with
    // no fractional units in the transaction gets none and its residual passes
    // through at whatever scale the arithmetic produced:
    //
    // - #333 (`1 CSU {2800.01 CAD}` + `1 CAD` commission + missing CAD):
    //   no fractional CAD units, so no quantization; the residual keeps the
    //   2dp that `{2800.01}` carried through `cost_amount = units × per_unit`.
    // - #251 (`70.538 ABC {100 USD}` + missing posting): no fractional USD
    //   units; residual = `70.538 × 100 = 7053.800`, preserved naturally.
    // - #1107 (`-1.763 STOCK {}` against a high-precision per_unit): the cash
    //   side `336.73 USD` sets a USD tolerance of 0.005, so the residual
    //   quantizes to 2dp instead of inheriting the lot's derived 26-digit
    //   per_unit precision. Cost-spec scale never reaches the tolerance —
    //   `infer_tolerance_from_cost` is off by default and, when on, feeds
    //   the units quantum rather than the cost's own scale.
    // Per-currency count of postings whose WEIGHT contribution is unknown even
    // though their units are written out. Two shapes qualify:
    //
    // - an empty cost spec (`{}`), whose cost basis is not known until booking
    //   resolves the lot match (issue #1026). Without counting these, rledger
    //   would silently fall back to the price annotation and accept
    //   transactions with more unknowns than the interpolation rule allows.
    // - a bare price sigil (`@` / `@@` with no amount), whose price is solved
    //   from the residual further down (#1915).
    //
    // Each is one unknown for interpolation accounting, added to the
    // per-currency total alongside missing-amount postings.
    let mut weight_unknowns_by_currency: HashMap<Currency, usize> = HashMap::with_capacity(2);

    // Augmenting `{}` postings whose per-unit cost beancount infers from the
    // balance residual (issue #1705): `(posting index, cost currency, units)`.
    // Only empty-`{}`, price-less postings qualify — a reduction's `{}` is
    // already cost-filled by the booking pass (so it never reaches the empty
    // branch below), and a priced `{}` defers to booking-time lot matching.
    // Each is solved post-loop, but only when it is the SOLE unknown in its
    // cost currency group (else the group already errored on the count rule).
    let mut inferable_cost: Vec<(usize, Currency, Decimal)> = Vec::new();

    // Postings carrying a bare price sigil (`@` / `@@` with no amount), whose
    // price is solved from the residual once the currency is known (#1915):
    // `(posting index, units, sigil kind)`. Cost-bearing postings never appear
    // here: a sigil beside a cost is refused before the scan.
    let mut bare_price: Vec<(usize, Amount, rustledger_core::PriceKind)> = Vec::new();

    // Postings priced `@ 1.20` — price number written, price currency elided.
    // Only the currency is inferred; the number is kept verbatim:
    // `(posting index, units, sigil kind, price number)`.
    let mut price_number_known: Vec<(usize, Amount, rustledger_core::PriceKind, Decimal)> =
        Vec::new();
    // Postings written as a number with the currency elided (`120.00`), whose
    // units currency is read off the balance while the number itself is kept
    // verbatim (#1920): `(posting index, number)`. Distinct from
    // `unassigned_missing`, which has no number either and is SOLVED from the
    // residual; conflating the two overwrote the author's number.
    let mut number_only: Vec<(usize, Decimal)> = Vec::new();

    // Units-missing postings whose weight is `units × multiplier` in some other
    // currency (a per-unit cost or price): `index -> (units currency, factor)`.
    // Their entry in `missing_by_currency` is keyed by the WEIGHT currency, so
    // the fill step needs this to divide back out and to name the commodity it
    // writes (#1911). Empty for every posting that weighs at its own units,
    // which is the overwhelming majority — `HashMap::new` does not allocate.
    let mut scaled_missing: HashMap<usize, (Currency, Decimal)> = HashMap::new();

    // A price whose number is to be computed, beside a cost: refused, as
    // beancount refuses it (`booking_full.interpolate_group`, "Cannot infer
    // price for postings with units held at cost"). A price number without
    // a currency (`@ 12`) is data and takes the cost's currency (#3047).
    if let Some(posting) = transaction.postings.iter().find(|p| {
        p.cost.is_some()
            && p.price.as_ref().is_some_and(|price| {
                !matches!(
                    price.amount,
                    Some(IncompleteAmount::Complete(_) | IncompleteAmount::NumberOnly(_))
                )
            })
    }) {
        return Err(InterpolationError::PriceBesideCost {
            account: posting.account.clone(),
        });
    }

    for (i, posting) in transaction.postings.iter().enumerate() {
        match &posting.units {
            Some(IncompleteAmount::Complete(amount)) => {
                // Determine the "weight" of this posting for balance purposes.
                // The cost weight goes through the shared `cost_weight` engine —
                // the SAME `CostNumber` ladder `calculate_residual` uses — so
                // interpolation and the balance residual can no longer disagree
                // (the rule: cost beats price; else price; else units).
                let Ok((cost_contribution, product_rounded)) =
                    crate::cost_weight_noting_rounding(posting, amount, || {
                        inferred_cost_currency.clone()
                    })
                else {
                    // This posting's weight is out of range. Mark the
                    // currency the weight WOULD have been denominated in —
                    // marking `amount.currency` instead would leave the
                    // cost currency's residual quietly short by this
                    // posting while looking representable (#1863).
                    let weight_currency =
                        crate::cost_currency_of(posting, || inferred_cost_currency.clone())
                            .unwrap_or_else(|| amount.currency.clone());
                    unrepresentable.insert(weight_currency);
                    // `continue`, NOT `None`: falling through would reach
                    // the `posting.cost.is_some()` branch and be counted as
                    // an empty-`{}` cost unknown, turning an arithmetic
                    // problem into a spurious #1026 "multiple unknowns".
                    continue;
                };

                if let Some((currency, cost_amount)) = cost_contribution {
                    // Cost-based posting: weight is in the cost currency.
                    // A cost spec's own scale never reaches the rounding grid
                    // — see the `tolerances` comment above for why (Python
                    // beancount with default `infer_tolerance_from_cost =
                    // false`).
                    if product_rounded {
                        note_rounding(&mut rounded, &currency);
                    }
                    accumulate_residual(
                        &mut residuals,
                        &mut unrepresentable,
                        &currency,
                        cost_amount,
                    );
                } else if posting.cost.is_some() {
                    // Cost spec exists but has no determinable cost number (e.g.,
                    // an empty `{}` spec where the lot's cost will be filled by
                    // booking-time lot matching). The WEIGHT of this posting is
                    // the cost basis × units, NOT the price × units — so we must
                    // not fall through to the price branch below and use price
                    // as a substitute (that's what happened pre-#1026 fix and
                    // produced silent acceptance of unsolvable transactions).
                    //
                    // Track this as one unknown for the cost currency. The
                    // post-loop check then enforces the "at most one unknown
                    // per currency group" rule that bean-check enforces.
                    let cost_currency =
                        crate::cost_currency_of(posting, || inferred_cost_currency.clone());
                    if let Some(curr) = cost_currency {
                        *weight_unknowns_by_currency.entry(curr.clone()).or_default() += 1;
                        // An empty `{}` reaching here is an augmentation (a
                        // reduction's `{}` is filled by the booking pass
                        // first). Beancount infers its per-unit cost from the
                        // residual — INCLUDING when a price annotation is
                        // present, and even when the two disagree (verified
                        // against bean-check 3.2.3: `{} @ 0.90` with a 0.95
                        // residual books {0.95}; the price feeds implicit
                        // price directives only). #1705 edges e07/e16.
                        //
                        // The cost currency must be unambiguous when the spec
                        // does not name one: with candidates from more than
                        // one non-cost posting, beancount fails to categorize
                        // the posting (edge e15).
                        if posting
                            .cost
                            .as_deref()
                            .is_some_and(|c| c.currency.is_none())
                        {
                            // Candidates are currencies of COMPLETE cost-less
                            // postings, excluding any currency that already
                            // has its own missing-amount posting: that group
                            // owns its unknown, so the {} cannot also belong
                            // to it (the per-group at-most-one rule) — which
                            // is what disambiguates "cost-unknown in USD +
                            // missing amount in EUR" (fine, disjoint groups)
                            // from two complete foreign currencies (e15,
                            // beancount: "Failed to categorize").
                            let mut complete: Vec<String> = Vec::new();
                            let mut incomplete: Vec<String> = Vec::new();
                            for p in &transaction.postings {
                                if p.cost.is_some() {
                                    continue;
                                }
                                let curr_of = crate::price_currency_of(p).or_else(|| {
                                    p.units.as_ref().and_then(|u| match u {
                                        IncompleteAmount::Complete(a) => Some(a.currency.clone()),
                                        IncompleteAmount::CurrencyOnly(c) => Some(c.clone()),
                                        IncompleteAmount::NumberOnly(_) => None,
                                    })
                                });
                                let complete_units =
                                    matches!(p.units.as_ref(), Some(IncompleteAmount::Complete(_)));
                                if let Some(c) = curr_of {
                                    if complete_units {
                                        complete.push(c.as_str().to_owned());
                                    } else {
                                        incomplete.push(c.as_str().to_owned());
                                    }
                                }
                            }
                            // A fully-unassigned missing posting (no currency
                            // context at all) makes the whole transaction
                            // reject via the post-scan unassigned+cost-unknown
                            // check with a more specific diagnosis — defer to
                            // it rather than reporting ambiguity.
                            let has_unassigned = transaction.postings.iter().any(|p| {
                                p.cost.is_none()
                                    && crate::price_currency_of(p).is_none()
                                    && !matches!(
                                        p.units.as_ref(),
                                        Some(
                                            IncompleteAmount::Complete(_)
                                                | IncompleteAmount::CurrencyOnly(_)
                                        )
                                    )
                            });
                            let mut candidates: Vec<String> = complete
                                .into_iter()
                                .filter(|c| !incomplete.contains(c))
                                .collect();
                            candidates.sort_unstable();
                            candidates.dedup();
                            if !has_unassigned && candidates.len() > 1 {
                                return Err(InterpolationError::AmbiguousInferredCostCurrency {
                                    candidates: candidates.join(", "),
                                });
                            }
                        }
                        inferable_cost.push((i, curr, amount.number));
                    }
                } else if let Some(price) = &posting.price {
                    // Price annotation: converts units to price currency.
                    // Scale tracking: per-unit prices are multipliers, so we
                    // do NOT track their scale. Total prices are explicit
                    // amounts, so we DO track theirs (non-integer scale
                    // only — an integer `@@ 1 USD` shouldn't quantize an
                    // elided same-currency residual to whole units).
                    if let Some(price_amt) =
                        price.amount.as_ref().and_then(IncompleteAmount::as_amount)
                    {
                        let (curr, signed) = match price.kind {
                            rustledger_core::PriceKind::Unit => (
                                price_amt.currency.clone(),
                                if let Some(v) = amount.number.abs().checked_mul(price_amt.number) {
                                    // `* signum` is exact: signum is -1, 0 or
                                    // 1, and `-Decimal::MIN == Decimal::MAX`
                                    // is representable, so only the price
                                    // product above can leave the range.
                                    let signed = v * amount.number.signum();
                                    // A product `Decimal` rounded (#3460):
                                    // the scale an exact one keeps is the
                                    // tell, as in `checked_mul_exact`.
                                    if v.scale() < amount.number.scale() + price_amt.number.scale()
                                    {
                                        let exact = crate::to_big(amount.number)
                                            * crate::to_big(price_amt.number);
                                        if exact != crate::to_big(signed) {
                                            note_rounding(&mut rounded, &price_amt.currency);
                                        }
                                    }
                                    signed
                                } else {
                                    unrepresentable.insert(price_amt.currency.clone());
                                    continue;
                                },
                            ),
                            rustledger_core::PriceKind::Total => {
                                // A total-price annotation deliberately does
                                // NOT establish this currency's rounding grid.
                                // Beancount infers tolerance from posting
                                // UNITS only, so `3 STK @@ 10.00 USD` leaves
                                // USD without a tolerance and the residual
                                // unquantized. The old scale-based rule read
                                // the `10.00` here and rounded to 2dp.
                                (
                                    price_amt.currency.clone(),
                                    // Exact for the same reason as the
                                    // per-unit branch: multiplying by a signum
                                    // cannot leave the range.
                                    price_amt.number * amount.number.signum(),
                                )
                            }
                        };
                        accumulate_residual(&mut residuals, &mut unrepresentable, &curr, signed);
                    } else if let Some(IncompleteAmount::NumberOnly(price_number)) =
                        price.amount.as_ref()
                    {
                        // `@ 1.20` — the price NUMBER is written and only its
                        // currency is elided. The number is data, so keep it and
                        // infer just the currency, exactly as the units path does
                        // for a bare `120.00`. Treating this as a sigil overwrote
                        // the author's rate with whatever balanced the books.
                        // Only a cost-less posting gets here; the same
                        // `@ 1.20` beside a cost takes the cost's currency in
                        // `complete_price_currencies_from_cost` (#3047).
                        price_number_known.push((i, amount.clone(), price.kind, *price_number));
                    } else {
                        // A bare `@` / `@@` sigil, or `@ USD`: the NUMBER is to be
                        // computed, so this posting's weight is unknown rather than
                        // "the units" (#1915). Contributing the units here would
                        // both answer the request with silence and let an
                        // unbalanced transaction look balanced.
                        //
                        // Reached only when the posting has no cost spec: a sigil
                        // beside a cost is refused before the scan.
                        bare_price.push((i, amount.clone(), price.kind));
                    }
                } else {
                    // Simple posting: weight is just the units
                    accumulate_residual(
                        &mut residuals,
                        &mut unrepresentable,
                        &amount.currency,
                        amount.number,
                    );
                }
            }
            Some(IncompleteAmount::CurrencyOnly(units_currency)) => {
                // Currency known, number to be interpolated. The number comes
                // from the residual of whichever currency this posting's WEIGHT
                // lands in — the units currency only when no cost or price
                // redenominates it (#1911).
                match units_weight(posting, || inferred_cost_currency.clone()) {
                    UnitsWeight::Units => {
                        missing_by_currency.push(units_currency.clone(), i);
                    }
                    UnitsWeight::Scaled {
                        currency,
                        multiplier,
                    } => {
                        scaled_missing.insert(i, (units_currency.clone(), multiplier));
                        missing_by_currency.push(currency, i);
                    }
                    UnitsWeight::Undetermined { reason } => {
                        // Unconditionally unsolvable: the multiplier is a
                        // property of this posting alone, so no other posting
                        // can rescue it and there is nothing to gain by
                        // deferring the report.
                        return Err(InterpolationError::UnsolvableUnits {
                            account: posting.account.clone(),
                            reason,
                        });
                    }
                }
            }
            Some(IncompleteAmount::NumberOnly(number)) => {
                // The number is written and only the currency is elided, so the
                // author's number must survive: it is data, not something to
                // solve for (#1920).
                //
                // A cost or price names ITS OWN currency, never the commodity
                // being counted: `10 {300.00 USD}` is ten of something, and
                // nothing in the transaction says what. Only the account's
                // running balance can, which this function does not have: the
                // booking engine resolves those from it before calling in
                // (#2465, `resolve_elided_units_currencies`), so one reaching
                // here is unresolvable and refused, as beancount refuses it
                // ("Could not resolve units currency").
                if posting.cost.is_some() || posting.price.is_some() {
                    return Err(InterpolationError::CannotInferCurrency {
                        account: posting.account.clone(),
                    });
                }
                number_only.push((i, *number));
            }
            None => {
                // No units at all. A cost spec names the COST currency, never
                // the commodity being bought, so there is nothing to denominate
                // a solved number in. Filling the cost currency here fabricated
                // a lot: a bare `{300.00 USD}` became `600.00 USD {300.00 USD}`
                // and the resulting imbalance was reported as an invented
                // `179400.0000 USD`. Only the account's balance can name the
                // commodity, as beancount reads it there: the booking engine
                // resolves it before calling in (`resolve_elided_currencies`,
                // #3413), so one reaching here has no balance to read, and
                // beancount refuses it when the balance does not name one
                // ("Could not resolve units currency").
                if posting.cost.is_some() {
                    return Err(InterpolationError::UnsolvableUnits {
                        account: posting.account.clone(),
                        reason: "a cost spec names the cost currency, not the commodity being \
                                 bought, so there is no currency to write the solved number in; \
                                 state the commodity (e.g. `HOOL {300.00 USD}`)",
                    });
                }
                // A price, likewise, names its own currency (`@ 1.25 USD`),
                // not the units': solving the number in the price currency
                // booked `-500 USD @ 1.25 USD` where beancount books
                // `-400.000 EUR @ 1.25 USD` from the account's EUR (#3413).
                // The LSP's inlay hints, which call this with no balances, so
                // show no hint for such a posting where they showed that wrong
                // `-500 USD` (`rustledger-lsp/src/handlers/inlay_hints.rs`).
                if posting.price.is_some() {
                    return Err(InterpolationError::CannotInferCurrency {
                        account: posting.account.clone(),
                    });
                }
                // Can't determine currency yet
                unassigned_missing.push(i);
            }
        }
    }

    // An out-of-range residual (#1863) is fatal ONLY if this transaction has
    // something to interpolate: the solved amount is written into the posting
    // and thereafter indistinguishable from user input, so it must never be
    // derived from a total we could not compute. With nothing to solve, we
    // return normally and the balance validator recomputes the residual in
    // `BigDecimal` and reports the exact imbalance — strictly more useful than
    // failing here, and what Python beancount prints.
    if !unrepresentable.is_empty()
        && (!missing_by_currency.is_empty()
            || !weight_unknowns_by_currency.is_empty()
            || !unassigned_missing.is_empty())
    {
        // Deterministic choice of currency for the message.
        let mut names: Vec<&Currency> = unrepresentable.iter().collect();
        names.sort_by(|a, b| a.as_str().cmp(b.as_str()));
        return Err(InterpolationError::Unrepresentable {
            currency: (*names.first().expect("non-empty")).clone(),
        });
    }
    // Nothing was solved, so hand back no residual for those currencies rather
    // than the partial sum we stopped accumulating — a wrong number in a
    // public field is exactly the failure mode this fix exists to remove.
    for currency in &unrepresentable {
        residuals.remove(currency);
    }

    // Resolve which currency each bare price sigil answers in, and register it
    // as an unknown there BEFORE the count rule below — a posting whose price
    // is still to be computed contributes an unknown weight to that currency
    // exactly as an empty `{}` cost spec does (#1915).
    // Give each number-with-no-currency posting its currency, keeping the
    // number the author wrote (#1920). The currency comes from
    // `resolve_elided_units_currencies`, beancount's rule (#2465). With no
    // running balances here only its first step applies: the one currency
    // group the other postings fall in. The booking engine resolves these
    // against the accounts' balances before calling in, so on that path none
    // is left by now.
    //
    // Runs BEFORE the bare-price resolution below, because these postings
    // contribute a KNOWN weight and a sigil should see the residual that is
    // actually left over once they have. Resolved before the first write
    // below, so it reads the transaction as handed in.
    let number_only_currencies = if number_only.is_empty() {
        Vec::new()
    } else {
        resolve_elided_units_currencies(transaction, |_| None)?
    };
    for (idx, number) in number_only {
        let currency = number_only_currencies
            .iter()
            .find(|(i, _)| *i == idx)
            .map(|(_, currency)| currency.clone())
            .ok_or_else(|| InterpolationError::CannotInferCurrency {
                account: transaction.postings[idx].account.clone(),
            })?;
        rollback.touch(transaction, idx);
        transaction.postings[idx].units =
            Some(IncompleteAmount::Complete(Amount::new(number, &currency)));
        filled_indices.push(idx);
        // The blanket unrepresentable gate ran further up, so guard here too:
        // an overflow at this point would otherwise leave a partial residual in
        // a public field while we have already written units into the posting.
        accumulate_residual(&mut residuals, &mut unrepresentable, &currency, number);
        if unrepresentable.contains(&currency) {
            return Err(InterpolationError::Unrepresentable { currency });
        }
    }

    // Give each `@ 1.20` its price currency, keeping the number. Runs BEFORE the
    // bare-sigil resolution below, because these postings contribute a KNOWN
    // weight once denominated and a sigil should see what is actually left over.
    for (idx, units, kind, price_number) in price_number_known {
        let Some(currency) = bare_price_currency(transaction, idx, &residuals) else {
            return Err(InterpolationError::AmbiguousBarePriceCurrency {
                account: transaction.postings[idx].account.clone(),
            });
        };
        let Some(weight) = crate::price_weight(units.number, price_number, kind) else {
            return Err(InterpolationError::Unrepresentable { currency });
        };
        // A product `Decimal` rounded (#3460), noted as the scan notes one
        // with its currency written, so an elided leg solved from a residual
        // that is zero only by that rounding is judged the same way
        // (`refuse_underflowed_residual`). `price_weight` succeeded, so a
        // `None` here is the rounding, not an overflow. An `@@` total weighs
        // `total × signum`, which is exact.
        if matches!(kind, rustledger_core::PriceKind::Unit)
            && rustledger_core::checked_mul_exact(units.number.abs(), price_number).is_none()
        {
            note_rounding(&mut rounded, &currency);
        }
        rollback.touch(transaction, idx);
        let annotation = rustledger_core::PriceAnnotation {
            kind,
            amount: Some(IncompleteAmount::Complete(Amount::new(
                price_number,
                &currency,
            ))),
        };
        match transaction.postings[idx].price.as_mut() {
            Some(slot) => **slot = annotation,
            None => transaction.postings[idx].price = Some(Box::new(annotation)),
        }
        accumulate_residual(&mut residuals, &mut unrepresentable, &currency, weight);
        if unrepresentable.contains(&currency) {
            return Err(InterpolationError::Unrepresentable { currency });
        }
    }

    let mut bare_price_solved: Vec<(usize, Amount, rustledger_core::PriceKind, Currency)> =
        Vec::with_capacity(bare_price.len());
    for (idx, units, kind) in bare_price {
        let Some(currency) = bare_price_currency(transaction, idx, &residuals) else {
            return Err(InterpolationError::AmbiguousBarePriceCurrency {
                account: transaction.postings[idx].account.clone(),
            });
        };
        *weight_unknowns_by_currency
            .entry(currency.clone())
            .or_default() += 1;
        bare_price_solved.push((idx, units, kind, currency));
    }

    // Check for multiple unknowns in the same currency group. An "unknown"
    // is a missing-amount posting, a posting with an empty cost spec (whose
    // cost-basis weight is unknown until booking resolves the lot match), or
    // a posting whose price is still to be computed from a bare sigil.
    // Bean-check enforces "at most one unknown per currency group" — see
    // issue #1026.
    //
    // Iterate currencies in sorted order so the error message is
    // deterministic for the same input. HashMap iteration order is
    // unspecified, so picking "the first failing currency" without
    // sorting would produce non-reproducible test output.
    let mut currencies_with_unknowns: Vec<&Currency> = missing_by_currency
        .keys()
        .chain(weight_unknowns_by_currency.keys())
        .collect();
    currencies_with_unknowns.sort_by(|a, b| a.as_str().cmp(b.as_str()));
    currencies_with_unknowns.dedup();
    for currency in currencies_with_unknowns {
        let missing_count = missing_by_currency.count(currency);
        let weight_unknown_count = weight_unknowns_by_currency
            .get(currency)
            .copied()
            .unwrap_or(0);
        let total = missing_count + weight_unknown_count;
        if total > 1 {
            return Err(InterpolationError::MultipleMissing {
                currency: currency.clone(),
                count: total,
            });
        }
    }

    // Same rule extended to "would-be" landing currencies for unassigned
    // missing postings: an unassigned-missing posting absorbs residuals
    // across all non-zero currencies at fill time, so it could land in
    // any currency including one with a cost-unknown.
    //
    // Empirically verified against bean-check (issue #1026): bean-check
    // rejects ANY combination of unassigned-missing + cost-unknown, even
    // when the unassigned would semantically prefer a different currency.
    // The reason is that an unassigned posting's currency assignment is
    // determined post-hoc from non-zero residuals, and cost-unknowns
    // contribute an unknown amount to their currency's residual — so the
    // landing currency could always be the cost-unknown's currency. To
    // require the user to make the absorber's currency explicit, reject.
    //
    // Pick the lexicographically-smallest cost-unknown currency for the
    // error so the message is reproducible across runs.
    if !unassigned_missing.is_empty() {
        let mut weight_unknown_keys: Vec<&Currency> = weight_unknowns_by_currency.keys().collect();
        weight_unknown_keys.sort_by(|a, b| a.as_str().cmp(b.as_str()));
        if let Some(curr) = weight_unknown_keys.first() {
            let count = weight_unknowns_by_currency.get(*curr).copied().unwrap_or(0);
            return Err(InterpolationError::MultipleMissing {
                currency: (*curr).clone(),
                count: count + unassigned_missing.len(),
            });
        }
    }

    // Infer the per-unit cost of augmenting `{}` postings from the residual
    // (issue #1705). Beancount books first, then interpolates the single
    // remaining unknown; an augmenting lot written `1000 USD {}` with one
    // balancing cash leg has its cost inferred from that leg (`-900 EUR` →
    // 0.90 EUR/unit). rledger left such a lot with no cost basis, which also
    // broke later reductions of it (the `{}` reduction could no longer match a
    // cost-bearing lot, surfacing as a spurious "2 unknowns" error).
    //
    // Runs BEFORE missing-amount filling so a filled cost balances its
    // currency before any elided amount absorbs that currency's residual. Each
    // entry is guaranteed the sole unknown in its cost currency group: the
    // count-rule check above rejected any group with >1 unknown, and the
    // unassigned-missing check rejected any unassigned + cost-unknown combo.
    for (idx, currency, units_number) in inferable_cost {
        if units_number.is_zero() {
            continue; // BookedCost is undefined for zero units.
        }
        let residual = residuals.get(&currency).unwrap_or(Decimal::ZERO);
        refuse_underflowed_residual(
            &rounded,
            &currency,
            residual,
            || crate::python_residual(transaction, &currency, &inferred_cost_currency),
            SolvedFrom::Division,
        )?;
        // The posting's cost weight must cancel the residual. For
        // `PerUnitFromTotal` the weight is `total * signum(units)`, so pick
        // `total = -residual * signum(units)` and `per_unit = total / |units|`.
        let signum = units_number.signum();
        let total = -residual * signum;
        // Divided as beancount's `interpolate_group` divides it
        // (`(weight - total) / units.number`, `py_div`, #2652): Python's
        // ideal exponent, so `900 / 1000` is `0.9` (not `rust_decimal`'s
        // `0.90`) and `25.00 / 10` is `2.50` (the `normalize()` this used
        // before stripped it to `2.5`), and 28 significant digits for an
        // inexact quotient. The solved cost is rendered with that scale
        // (`cost_number`). The VALUE is beancount's, within the rounding
        // `BookedCost`'s `per_unit x |units| == total` invariant allows.
        // Checked, like the six divisions in `book.rs` and `cost.rs` (#2327).
        // This one was MISSED by that sweep: it grepped those two files for
        // `/ units...abs()` and this path is in a third, so the pattern could
        // not have found it. The widened booking fuzzer (#2340) reached it on
        // its first run, which is the whole argument for widening it.
        // `None` at either end of the range: a quotient below one cannot
        // overflow, so there it is the underflow, named for what it is
        // (#2689); past `MAX` it is the overflow.
        let per_unit = rustledger_core::py_div(total, units_number.abs()).ok_or_else(|| {
            if !total.is_zero() && total.abs() < units_number.abs() {
                InterpolationError::PerUnitCostUnderflow {
                    currency: currency.clone(),
                    total,
                    units: units_number.abs(),
                }
            } else {
                InterpolationError::Unrepresentable {
                    currency: currency.clone(),
                }
            }
        })?;
        if per_unit < Decimal::ZERO {
            // Beancount: "Cost is negative" — a lot cannot be acquired at a
            // negative cost (#1705 edge e14).
            return Err(InterpolationError::NegativeInferredCost { currency, per_unit });
        }

        // `try_new`, not `new`: a division that SUCCEEDS can still yield a
        // per-unit that cannot reproduce the total, so checked arithmetic
        // alone does not establish `BookedCost`'s invariant. With `units`
        // near `Decimal::MAX` the quotient UNDERFLOWS — `-2.55 / 7.9e28` is
        // ~-3.2e-29, below `rust_decimal`'s 1e-28 minimum — so `checked_div`
        // returns `Some(0)`, `0 * 7.9e28` is 0, not -2.55, and `new`'s
        // debug-assert fires. Checked ops guard the top of the range only;
        // the constructor guards both ends (#2340). Computed BEFORE the
        // posting is touched so the rejected case leaves it unmodified.
        let booked = BookedCost::try_new(per_unit, total, units_number).map_err(|_| {
            InterpolationError::Unrepresentable {
                currency: currency.clone(),
            }
        })?;

        // `touch` BEFORE the `take`, not after. `Rollback::touch` clones the
        // posting as it finds it and the first touch for an index wins, so
        // snapshotting after the cost has already been taken records a
        // posting with NO cost -- and `restore` then hands back
        // `10 SHARES` where the author wrote `10 SHARES {EUR}`. A failed
        // transaction is not discarded (`run_booking` sets it aside and
        // `finalize` merges it back), so that erasure is shown to the user.
        // Reachable whenever an earlier inference succeeds and a later one
        // fails; the `{{T}}`-underflow rejection added above is one such
        // later failure.
        rollback.touch(transaction, idx);
        let existing = transaction.postings[idx]
            .cost
            .take()
            .map_or_else(CostSpec::empty, |boxed| *boxed);
        transaction.postings[idx].cost = Some(Box::new(CostSpec {
            number: Some(CostNumber::PerUnitFromTotal(booked)),
            currency: Some(currency.clone()),
            date: existing.date.or(Some(transaction.date)),
            label: existing.label,
            merge: existing.merge,
        }));
        transaction.postings[idx]
            .solved
            .insert(rustledger_core::SolvedNumbers::COST);
        // Fold the now-known cost weight into the residual so downstream
        // missing-amount solving sees a balanced cost currency.
        *residuals.slot(&currency) += total * signum;
    }

    // Answer each bare price sigil from the residual it has to cancel (#1915).
    //
    // Runs beside the `{}` cost inference above and for the same reason: the
    // solved weight has to land in the residual before any elided amount
    // absorbs that currency. Each entry is guaranteed the sole unknown in its
    // currency — the count rule rejected any group with more.
    //
    // `@` weighs `units × price` and `@@` weighs `total × signum(units)`, so
    // invert each accordingly. NOT what Python beancount computes: it solves
    // the MAGNITUDE, `|residual| / |units|`, which happens to balance only when
    // the other side is opposite-signed. On `IncompleteInputs.PriceMissing`
    // (`100.00 USD @` against a POSITIVE `120.00 CAD`) it fills `@1.2 CAD` and
    // then reports the 240 CAD imbalance it just created. The value that would
    // balance there is -1.2, and a negative price is not a price, so the honest
    // answer is to refuse and say why.
    for (idx, units, kind, currency) in bare_price_solved {
        let residual = residuals.get(&currency).unwrap_or(Decimal::ZERO);
        refuse_underflowed_residual(
            &rounded,
            &currency,
            residual,
            || crate::python_residual(transaction, &currency, &inferred_cost_currency),
            SolvedFrom::Division,
        )?;

        if units.number.is_zero() {
            // Zero units weigh nothing at any price, so the balance says
            // nothing about this price. Harmless when the books already
            // balance; otherwise the sigil cannot be the thing that fixes them.
            if residual.is_zero() {
                continue;
            }
            // The currency IS known here; what fails is the arithmetic, so do
            // not send the user off to write a price currency they already
            // have (or that would not help).
            return Err(InterpolationError::UnsolvablePrice {
                account: transaction.postings[idx].account.clone(),
                reason: "the posting has zero units, so no price gives it any weight, \
                         and the transaction does not balance without one",
            });
        }

        // Nothing to cancel in this currency, so the balance determines nothing
        // and the honest answer is to leave the sigil unanswered. Reachable when
        // the author DECLARED a price currency (`@ CAD`) that no other posting
        // touches: writing the `@ 0 CAD` the arithmetic implies would put a
        // fabricated rate in the ledger, and the real problem — the currency
        // that actually fails to balance — is reported by the balance validator,
        // which still runs because the units here are complete.
        if residual.is_zero() {
            continue;
        }

        let (solved, weight) = match kind {
            rustledger_core::PriceKind::Unit => {
                // beancount's `abs(weight / units.number)` at Python's scale
                // when the quotient is exact (`10` over 4 units is `2.5`, not
                // `rust_decimal`'s `2.50`, #2652), but NOT at its precision
                // when it is inexact. A deliberate divergence: this price,
                // unlike a `{{T}}` cost or an `@@` total, is the only figure
                // the posting's weight is computed from, and Python's 28
                // significant digits are too few for it to balance the
                // transaction it was solved from. `3 X @ USD` against
                // `-10 USD` gives beancount `3.333333333333333333333333333`,
                // whose weight leaves a residual of `1E-27` that beancount
                // then reports as an unbalanced transaction of its own making.
                // `rust_decimal`'s extra digit keeps the residual within
                // tolerance. The sign is kept so a negative price is reported
                // below. (`interpolate_group` in beancount's `booking_full`.)
                let Some(price) =
                    rustledger_core::checked_div_python_scale(-residual, units.number)
                else {
                    return Err(InterpolationError::Unrepresentable { currency });
                };
                let Some(weight) = crate::price_weight(units.number, price, kind) else {
                    return Err(InterpolationError::Unrepresentable { currency });
                };
                (price, weight)
            }
            rustledger_core::PriceKind::Total => {
                // `weight = total × signum(units)`, and signum is ±1 here, so
                // multiplying inverts it exactly.
                let total = -residual * units.number.signum();
                let Some(weight) = crate::price_weight(units.number, total, kind) else {
                    return Err(InterpolationError::Unrepresentable { currency });
                };
                (total, weight)
            }
        };

        if solved < Decimal::ZERO {
            return Err(InterpolationError::NegativeInferredPrice {
                account: transaction.postings[idx].account.clone(),
                currency,
                price: solved,
            });
        }

        rollback.touch(transaction, idx);
        let annotation = rustledger_core::PriceAnnotation {
            kind,
            amount: Some(IncompleteAmount::Complete(Amount::new(solved, &currency))),
        };
        match transaction.postings[idx].price.as_mut() {
            Some(slot) => **slot = annotation,
            None => transaction.postings[idx].price = Some(Box::new(annotation)),
        }
        transaction.postings[idx]
            .solved
            .insert(rustledger_core::SolvedNumbers::PRICE);
        *residuals.slot(&currency) += weight;
    }

    // Fill in known-currency missing postings
    for (weight_currency, indices) in missing_by_currency.into_iter_pairs() {
        let idx = indices[0];
        let residual = residuals.get(&weight_currency).unwrap_or(Decimal::ZERO);
        let solved = match scaled_missing.get(&idx) {
            Some((units_currency, multiplier)) => SolvedFrom::Quantized {
                grid: tolerances.grid(units_currency),
                multiplier: *multiplier,
            },
            None => SolvedFrom::Quantized {
                grid: tolerances.grid(&weight_currency),
                multiplier: Decimal::ONE,
            },
        };
        refuse_underflowed_residual(
            &rounded,
            &weight_currency,
            residual,
            || crate::python_residual(transaction, &weight_currency, &inferred_cost_currency),
            solved,
        )?;

        // `scaled_missing` is empty unless a cost or price redenominates this
        // posting's weight, so the common path below is the original one: the
        // residual is the number, in the currency it was keyed under.
        let Some((units_currency, multiplier)) = scaled_missing.remove(&idx) else {
            let interpolated = round_interpolated_bounded(
                residual,
                tolerances.grid(&weight_currency),
                |quantized| {
                    within(
                        residual.checked_add(quantized),
                        tolerances.bound(&weight_currency, transaction, &mut bound_cache),
                    )
                },
            );
            if residual.is_zero() {
                zero_residual_fills.insert(idx);
            }
            rollback.touch(transaction, idx);
            transaction.postings[idx].units = Some(IncompleteAmount::Complete(Amount::new(
                interpolated,
                &weight_currency,
            )));
            transaction.postings[idx]
                .solved
                .insert(rustledger_core::SolvedNumbers::UNITS);
            filled_indices.push(idx);
            // Reflect the actual interpolated amount (rounding may have moved it).
            *residuals.slot(&weight_currency) += interpolated;
            continue;
        };

        // `weight = units × multiplier`, so invert: the number is the weight
        // currency's residual divided by the factor, but quantized against the
        // UNITS currency's observed scale — that is the currency it is written
        // in. Beancount agrees on both halves: `HOOL {300.00 USD}` against
        // `-600.00 USD` yields a bare `2 HOOL`, and gains a `.00` only once
        // some other posting establishes a HOOL scale.
        //
        // Divided as beancount divides it (`weight / price.number`, or by the
        // per-unit cost, in `booking_full.interpolate_group`), with `py_div`:
        // Python's 28 significant digits, half to even (#3452). Every other
        // per-unit number booking derives by division already does (#2652);
        // this one was missed. The digit matters when the grid rounds next:
        // `859.65 / 0.2666666666666666666666666667` is
        // `3223.687499999999999999999999597…`, which beancount's 28 digits
        // make the tie `3223.687500000000000000000000` and the `0.001` grid
        // then books as `3223.688`, where `rust_decimal`'s 29th digit kept it
        // below the tie and booked `3223.687`. Unlike the interpolated `@`
        // price above, which keeps the extra digit on purpose, a solved units
        // number is not left unbalanced by the 28th digit: with a grid it is
        // quantized anyway, and without one the exact balance check allows a
        // solved number half its own last place (#3421). `None` covers
        // division by zero, overflow, and a nonzero quotient a `Decimal`
        // could hold only as zero.
        let Some(quotient) = rustledger_core::py_div(residual, multiplier) else {
            return Err(InterpolationError::Unrepresentable {
                currency: weight_currency,
            });
        };
        let interpolated =
            round_interpolated_bounded(quotient, tolerances.grid(&units_currency), |quantized| {
                // The residual lands in the price or cost currency, scaled.
                within(
                    quantized
                        .checked_mul(multiplier)
                        .and_then(|weight| residual.checked_add(weight)),
                    tolerances.bound(&weight_currency, transaction, &mut bound_cache),
                )
            });
        if quotient.is_zero() {
            zero_residual_fills.insert(idx);
        }

        rollback.touch(transaction, idx);
        transaction.postings[idx].units = Some(IncompleteAmount::Complete(Amount::new(
            interpolated,
            &units_currency,
        )));
        transaction.postings[idx]
            .solved
            .insert(rustledger_core::SolvedNumbers::UNITS);
        filled_indices.push(idx);

        // Fold back the WEIGHT the posting now contributes — the solved number
        // scaled back up, not the number itself.
        let Some(weight) = interpolated.checked_mul(multiplier) else {
            return Err(InterpolationError::Unrepresentable {
                currency: weight_currency,
            });
        };
        *residuals.slot(&weight_currency) += weight;
    }

    // A lone elided posting left with no residual and no currency to fill
    // it in; beancount drops it (see where it is set).
    let mut absorbs_nothing: Option<usize> = None;

    // Handle unassigned missing postings
    // Each one absorbs one or more currencies' residuals
    if !unassigned_missing.is_empty() {
        // A residual zero only by rounding may not be zero in beancount
        // (#3460). Every such currency is checked, not only those this
        // posting takes here: beancount appends an elided posting to EVERY
        // currency group (`categorize_by_currency`) and fills it in each
        // whose residual is not zero, so beside `1 EUR` it fills both `-1
        // EUR` and `-1E-29 USD` (bean-check 3.2.3). The check itself is
        // per currency, against beancount's residual there (#3623).
        for currency in &rounded {
            refuse_underflowed_residual(
                &rounded,
                currency,
                residuals.get(currency).unwrap_or(Decimal::ZERO),
                || crate::python_residual(transaction, currency, &inferred_cost_currency),
                SolvedFrom::Quantized {
                    grid: tolerances.grid(currency),
                    multiplier: Decimal::ONE,
                },
            )?;
        }
        // Get currencies with non-zero residuals
        let non_zero_residuals: Vec<(Currency, Decimal)> = residuals
            .iter()
            .filter(|&(_, v)| !v.is_zero())
            .map(|(k, v)| (k.clone(), *v))
            .collect();

        // Special case: single missing posting with multiple currencies
        // This is multi-currency interpolation - split into multiple postings
        if unassigned_missing.len() == 1 && non_zero_residuals.len() > 1 {
            let idx = unassigned_missing[0];
            // Copied, not borrowed, and taken BEFORE the fill below. The
            // extra postings are built from the posting as the author wrote
            // it; reading it after `postings[idx]` has been filled would give
            // each of them the first currency's units.
            let original_posting = transaction.postings[idx].clone();

            // Fill the first currency into the original posting
            let (first_currency, first_residual) = &non_zero_residuals[0];
            let interpolated = round_interpolated_bounded(
                *first_residual,
                tolerances.grid(first_currency),
                |quantized| {
                    within(
                        first_residual.checked_add(quantized),
                        tolerances.bound(first_currency, transaction, &mut bound_cache),
                    )
                },
            );
            if first_residual.is_zero() {
                zero_residual_fills.insert(idx);
            }
            rollback.touch(transaction, idx);
            transaction.postings[idx].units = Some(IncompleteAmount::Complete(Amount::new(
                interpolated,
                first_currency,
            )));
            transaction.postings[idx]
                .solved
                .insert(rustledger_core::SolvedNumbers::UNITS);
            filled_indices.push(idx);
            *residuals.slot(first_currency) += interpolated;

            // Add new postings for remaining currencies
            for (currency, residual) in non_zero_residuals.iter().skip(1) {
                let mut new_posting = original_posting.clone();
                let interpolated =
                    round_interpolated_bounded(*residual, tolerances.grid(currency), |quantized| {
                        within(
                            residual.checked_add(quantized),
                            tolerances.bound(currency, transaction, &mut bound_cache),
                        )
                    });
                if residual.is_zero() {
                    zero_residual_fills.insert(transaction.postings.len());
                }
                new_posting.units = Some(IncompleteAmount::Complete(Amount::new(
                    interpolated,
                    currency,
                )));
                new_posting
                    .solved
                    .insert(rustledger_core::SolvedNumbers::UNITS);
                rollback.note_push(transaction);
                transaction.postings.push(new_posting);
                filled_indices.push(transaction.postings.len() - 1);
                *residuals.slot(currency) += interpolated;
            }
        } else {
            // Check for ambiguous elision: more unassigned missing postings than
            // available residual currencies means multiple postings would all be
            // assigned to the same currency, which is ambiguous and an error.
            if unassigned_missing.len() > non_zero_residuals.len() && !non_zero_residuals.is_empty()
            {
                let (currency, _) = &non_zero_residuals[0];
                return Err(InterpolationError::MultipleMissing {
                    currency: currency.clone(),
                    count: unassigned_missing.len(),
                });
            }

            // Standard case: assign one currency per missing posting
            for (i, idx) in unassigned_missing.iter().enumerate() {
                if i < non_zero_residuals.len() {
                    let (currency, residual) = &non_zero_residuals[i];
                    let interpolated = round_interpolated_bounded(
                        *residual,
                        tolerances.grid(currency),
                        |quantized| {
                            within(
                                residual.checked_add(quantized),
                                tolerances.bound(currency, transaction, &mut bound_cache),
                            )
                        },
                    );
                    if residual.is_zero() {
                        zero_residual_fills.insert(*idx);
                    }
                    rollback.touch(transaction, *idx);
                    transaction.postings[*idx].units = Some(IncompleteAmount::Complete(
                        Amount::new(interpolated, currency),
                    ));
                    transaction.postings[*idx]
                        .solved
                        .insert(rustledger_core::SolvedNumbers::UNITS);
                    filled_indices.push(*idx);
                    *residuals.slot(currency) += interpolated;
                } else if !non_zero_residuals.is_empty() {
                    // Use the first currency
                    let (currency, _) = &non_zero_residuals[0];
                    rollback.touch(transaction, *idx);
                    transaction.postings[*idx].units =
                        Some(IncompleteAmount::Complete(Amount::zero(currency)));
                    transaction.postings[*idx]
                        .solved
                        .insert(rustledger_core::SolvedNumbers::UNITS);
                    filled_indices.push(*idx);
                    zero_residual_fills.insert(*idx);
                } else if let Some(currency) = inferred_cost_currency.clone() {
                    // No residuals but we can infer currency from cost basis
                    // This handles balanced cost-basis transactions like:
                    //   Assets:Crypto  100 USDC {1.0 USD}
                    //   Assets:Cash   -100 USD
                    //   Income:Trading  ; <- infer 0 USD from cost basis
                    rollback.touch(transaction, *idx);
                    transaction.postings[*idx].units =
                        Some(IncompleteAmount::Complete(Amount::zero(&currency)));
                    transaction.postings[*idx]
                        .solved
                        .insert(rustledger_core::SolvedNumbers::UNITS);
                    filled_indices.push(*idx);
                    zero_residual_fills.insert(*idx);
                } else if transaction.postings.len() == 1 {
                    // The transaction's only posting, elided
                    // (`2024-01-02 * "x"` / `  Assets:A`): there is nothing
                    // for it to absorb. Beancount fills an elided posting
                    // with one posting per currency of the residual, so an
                    // empty residual yields none and the posting is dropped,
                    // silently: the same rule as the zero-residual prune
                    // below, which we already match. Refusing it with
                    // "cannot infer currency" reported an error bean-check
                    // does not. Removed by that prune.
                    //
                    // Only the lone posting. Beside another posting, an
                    // empty residual here can mean that posting's weight is
                    // not known (a `{}` reduction booking could not match,
                    // which beancount refuses as "Failed to categorize
                    // posting"), and two elided postings with no currency
                    // are ambiguous ("more than one auto-posting per
                    // currency"); both stay refused.
                    absorbs_nothing = Some(*idx);
                } else {
                    return Err(InterpolationError::CannotInferCurrency {
                        account: transaction.postings[*idx].account.clone(),
                    });
                }
            }
        }
    }

    complete_price_currencies_from_cost(transaction, inferred_cost_currency.as_ref(), rollback);

    // Prune postings filled from an ALREADY-ZERO residual. Beancount drops
    // exactly these — they contribute nothing to the balance and would just
    // clutter BQL / JSON / format output.
    //
    // A fill that merely QUANTIZED to zero is deliberately kept, because
    // beancount keeps it. The two are easy to conflate and behave differently:
    //
    //   Assets:A  5.00 USD / Assets:B -5.00 USD / Assets:C
    //     -> residual 0, beancount emits NO `Assets:C` posting
    //
    //   Assets:A  1.6696817 USD / Assets:B -1.67 USD / Assets:C
    //     -> residual 0.0003183, beancount emits `Assets:C  0.00 USD`
    //
    // Pruning the second shape is what made #2034's fix regress
    // `distinct-account` / `count-by-currency` / `count-by-year-month` on the
    // capital-gains fixture: the numbers agreed with bean-query but the row
    // count did not, because we had dropped a posting beancount keeps.
    //
    // The historical concern (#877) was that pre-validation pruning
    // hid `E1001 Account X was never opened` errors on elided
    // postings to unopened accounts. The loader pipeline now runs an
    // EARLY validation phase before booking (see
    // `rustledger_validate::Phase::Early` and the "Python Compatibility
    // Policy" section in AGENTS.md), so account-presence checks fire
    // BEFORE we reach this prune step. That's a deliberate divergence
    // from Python — Python silently accepts these references; rledger
    // catches them. Tested by `test_zero_interpolated_posting_keeps_e1001_*`
    // in `rustledger-loader`.
    //
    // Iterate in reverse so indices stay valid as we remove.
    let mut indices_to_remove: Vec<usize> = filled_indices
        .iter()
        .filter(|&&idx| zero_residual_fills.contains(&idx))
        .filter(|&&idx| {
            transaction.postings.get(idx).is_some_and(|p| {
                p.units
                    .as_ref()
                    .and_then(|u| u.as_amount())
                    .is_some_and(|a| a.number.is_zero())
            })
        })
        .copied()
        .chain(absorbs_nothing)
        .collect();
    indices_to_remove.sort_unstable_by(|a, b| b.cmp(a));

    for idx in &indices_to_remove {
        rollback.remove(transaction, *idx);
    }

    // Drop the removed indices from filled_indices and shift the
    // surviving ones down to reflect the new posting positions.
    let final_filled_indices: Vec<usize> = filled_indices
        .into_iter()
        .filter(|idx| !indices_to_remove.contains(idx))
        .map(|idx| {
            let adjustment = indices_to_remove.iter().filter(|&&r| r < idx).count();
            idx - adjustment
        })
        .collect();

    // The balance check's fast tier, found on the way (`Rollback::residual_zero`).
    // `unrepresentable` must be empty: its currencies were dropped from
    // `residuals` above, so an all-zero `residuals` says nothing about them.
    rollback.residual_zero = rollback.is_pristine()
        && unrepresentable.is_empty()
        // A rounded product (#3460): `residual_is_zero` cannot call such a
        // residual zero, so neither may this.
        && rounded.is_empty()
        && residuals.iter().all(|(_, r)| r.is_zero());

    // Return the residuals we've been tracking incrementally
    // (no need to recalculate - we've updated residuals as we filled amounts)
    Ok((final_filled_indices, residuals))
}

/// Give a price written without a currency (`@ 7`, `@@ 14`) on a posting at
/// cost the cost's currency, keeping the number (#3047).
///
/// Beancount's rule, from `booking_full.categorize_by_currency`: `price_currency
/// is MISSING and cost_currency is a str` fills the price from the cost. It is
/// the rule [`currency_slots`] applies when categorizing, which only ever READ
/// it: the booked posting kept a bare `NumberOnly` price, so every consumer of
/// the price annotation (BQL's `price` column, `implicit_prices`,
/// [`crate::price_weight`]) saw no price at all. A cost whose own currency is
/// elided (`{5} @ 7`) takes the currency booking or interpolation gave the
/// cost, as beancount's `replace_currencies` writes the group currency into
/// both.
///
/// Runs after every fill, so it reads the cost currency as booked, through
/// the canonical [`crate::cost_currency_of`]. The cost-less `@ 1.20` is a
/// different case, solved against the residual above (`price_number_known`):
/// there the price IS the weight, whereas cost beats price, so completing the
/// price here never changes the balance.
fn complete_price_currencies_from_cost(
    transaction: &mut Transaction,
    inferred_cost_currency: Option<&Currency>,
    rollback: &mut Rollback,
) {
    for idx in 0..transaction.postings.len() {
        let posting = &transaction.postings[idx];
        let Some(IncompleteAmount::NumberOnly(number)) =
            posting.price.as_deref().and_then(|p| p.amount.as_ref())
        else {
            continue;
        };
        let number = *number;
        // `None` without a cost spec, so a cost-less posting is never touched.
        let Some(currency) = crate::cost_currency_of(posting, || inferred_cost_currency.cloned())
        else {
            continue;
        };
        rollback.touch(transaction, idx);
        if let Some(price) = transaction.postings[idx].price.as_deref_mut() {
            price.amount = Some(IncompleteAmount::Complete(Amount::new(number, currency)));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;
    use rustledger_core::{NaiveDate, Posting};

    fn date(year: i32, month: u32, day: u32) -> NaiveDate {
        rustledger_core::naive_date(year, month, day).unwrap()
    }

    /// Helper to get the complete amount from a posting.
    fn get_amount(posting: &rustledger_core::Posting) -> Option<&Amount> {
        posting.units.as_ref().and_then(|u| u.as_amount())
    }

    #[test]
    fn test_interpolate_simple() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).unwrap();

        assert_eq!(result.filled_indices, vec![1]);

        let filled = &result.transaction.postings[1];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(amount.number, dec!(-50.00));
        assert_eq!(amount.currency, "USD");
    }

    #[test]
    fn test_interpolate_multiple_postings() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(30.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Expenses:Drink",
                Amount::new(dec!(20.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).unwrap();

        let filled = &result.transaction.postings[2];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(amount.number, dec!(-50.00));
    }

    #[test]
    fn test_interpolate_no_missing() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-50.00), "USD"),
            ));

        let result = interpolate(&txn).unwrap();

        assert!(result.filled_indices.is_empty());
    }

    #[test]
    fn test_interpolate_multiple_currencies() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Expenses:Travel",
                Amount::new(dec!(100.00), "EUR"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Cash:USD",
                Amount::new(dec!(-50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Cash:EUR"));

        let result = interpolate(&txn).unwrap();

        let filled = &result.transaction.postings[3];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(amount.number, dec!(-100.00));
        assert_eq!(amount.currency, "EUR");
    }

    #[test]
    fn test_interpolate_error_multiple_missing_same_currency() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Cash"))
            .with_synthesized_posting(Posting::auto("Assets:Bank"));

        // Multiple unassigned missing postings with a single residual currency
        // is ambiguous and should return MultipleMissing error.
        let result = interpolate(&txn);
        assert!(
            matches!(result, Err(InterpolationError::MultipleMissing { .. })),
            "expected MultipleMissing error, got: {result:?}"
        );
    }

    #[test]
    fn test_interpolate_multiple_missing_different_currencies_ok() {
        // Two elided postings but two residual currencies - each gets one
        let txn = Transaction::new(date(2024, 1, 15), "Multi-currency")
            .with_synthesized_posting(Posting::new("Assets:USD", Amount::new(dec!(100.00), "USD")))
            .with_synthesized_posting(Posting::new("Assets:EUR", Amount::new(dec!(85.00), "EUR")))
            .with_synthesized_posting(Posting::auto("Liabilities:CreditCard"))
            .with_synthesized_posting(Posting::auto("Equity:Exchange"));

        // Two unassigned missing, two non-zero residuals - this is unambiguous
        let result = interpolate(&txn);
        assert!(
            result.is_ok(),
            "expected success for different-currency elision, got: {result:?}"
        );
    }

    #[test]
    fn test_interpolate_with_per_unit_cost() {
        // 2015-10-02 *
        //   Assets:Stock   10 HOOL {100.00 USD}
        //   Assets:Cash
        //
        // Expected: Assets:Cash should be interpolated to -1000.00 USD
        let txn = Transaction::new(date(2015, 10, 2), "Buy stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "HOOL")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(100.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // Check that the cash posting was filled
        assert_eq!(result.filled_indices, vec![1]);

        // Check the interpolated amount
        let filled = &result.transaction.postings[1];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(
            amount.currency, "USD",
            "should be USD (cost currency), not HOOL"
        );
        assert_eq!(
            amount.number,
            dec!(-1000.00),
            "should be -1000 USD (10 * 100)"
        );

        // Verify the transaction balances
        let residual = result
            .residuals
            .get("USD")
            .copied()
            .unwrap_or(Decimal::ZERO);
        assert!(
            residual.abs() < dec!(0.01),
            "USD residual should be ~0, got {residual}"
        );
        // There should be NO HOOL residual
        assert!(
            !result.residuals.contains_key("HOOL"),
            "should not have HOOL residual"
        );
    }

    /// Agreement fitness function: interpolation and balance-checking now share
    /// the `cost_weight` engine, so after interpolation the *independent* public
    /// [`crate::calculate_residual`] must see the result as balanced — across
    /// cost AND price weights. If interpolation computed a posting using a
    /// different weight than the residual does, this would surface a non-zero
    /// residual.
    #[test]
    fn test_interpolated_weights_agree_with_calculate_residual() {
        // Total-cost stock + unit-priced FX leg, both weighing in USD; the auto
        // cash posting must absorb the USD residual exactly.
        let txn = Transaction::new(date(2015, 10, 2), "Mixed cost and price")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "HOOL")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total {
                            value: dec!(1500.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(
                Posting::new("Assets:EUR", Amount::new(dec!(-200.00), "EUR")).with_price(
                    rustledger_core::PriceAnnotation::unit(Amount::new(dec!(1.10), "USD")),
                ),
            )
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // The independent residual engine (sharing cost_weight) sees balance.
        for (currency, value) in
            crate::calculate_residual(&result.transaction).expect("fixture fits in Decimal")
        {
            assert!(
                value.abs() < dec!(0.0001),
                "interpolated result not balanced per calculate_residual: {value} {currency}"
            );
        }
    }

    #[test]
    fn test_interpolate_with_total_cost() {
        // 2015-10-02 *
        //   Assets:Stock   10 HOOL {{1000.00 USD}}
        //   Assets:Cash
        //
        // Expected: Assets:Cash should be interpolated to -1000.00 USD
        let txn = Transaction::new(date(2015, 10, 2), "Buy stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "HOOL")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total {
                            value: dec!(1000.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        let filled = &result.transaction.postings[1];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(amount.currency, "USD");
        assert_eq!(amount.number, dec!(-1000.00));
    }

    #[test]
    fn test_interpolate_stock_purchase_with_commission() {
        // From beancount starter.beancount:
        // 2013-02-03 * "Bought some stock"
        //   Assets:Stock         8 HOOL {701.20 USD}
        //   Expenses:Commission  7.95 USD
        //   Assets:Cash
        //
        // Expected: Cash = -(8 * 701.20 + 7.95) = -5617.55 USD
        let txn = Transaction::new(date(2013, 2, 3), "Bought some stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(8), "HOOL")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(701.20),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Expenses:Commission",
                Amount::new(dec!(7.95), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        let filled = &result.transaction.postings[2];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(amount.currency, "USD");
        // 8 * 701.20 = 5609.60, plus 7.95 commission = 5617.55
        assert_eq!(amount.number, dec!(-5617.55));
    }

    #[test]
    fn test_interpolate_stock_sale_with_cost_and_price() {
        // Selling stock at a different price than cost basis
        // 2015-10-02 *
        //   Assets:Stock   -10 HOOL {100.00 USD} @ 120.00 USD
        //   Assets:Cash
        //   Income:Gains
        //
        // The sale is at cost (for booking), but price is 120 USD
        // Weight: -10 * 100 = -1000 USD (at cost)
        // Cash should receive: 10 * 120 = 1200 USD (at price)
        // Gains: -200 USD
        let txn = Transaction::new(date(2015, 10, 2), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-10), "HOOL"))
                    .with_cost(
                        rustledger_core::CostSpec::empty()
                            .with_number(rustledger_core::CostNumber::PerUnit {
                                value: dec!(100.00),
                            })
                            .with_currency("USD"),
                    )
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(120.00),
                        "USD",
                    ))),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(1200.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Income:Gains"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        let filled = &result.transaction.postings[2];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(amount.currency, "USD");
        // Gains = cost - proceeds = 1000 - 1200 = -200 (income is negative)
        assert_eq!(amount.number, dec!(-200.00));
    }

    #[test]
    fn test_interpolate_balanced_with_cost_no_interpolation_needed() {
        // When all amounts are provided, no interpolation needed
        // 2015-10-02 *
        //   Assets:Stock   10 HOOL {100.00 USD}
        //   Assets:Cash   -1000.00 USD
        let txn = Transaction::new(date(2015, 10, 2), "Buy stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "HOOL")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(100.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-1000.00), "USD"),
            ));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // No postings should be filled
        assert!(result.filled_indices.is_empty());

        // Transaction should balance
        let residual = result
            .residuals
            .get("USD")
            .copied()
            .unwrap_or(Decimal::ZERO);
        assert!(residual.abs() < dec!(0.01));
    }

    #[test]
    fn test_interpolate_negative_cost_units_sale() {
        // Selling stock (negative units) with cost
        // 2015-10-02 *
        //   Assets:Stock   -5 HOOL {100.00 USD}
        //   Assets:Cash
        //
        // Expected: Cash = 500.00 USD (proceeds from sale at cost)
        let txn = Transaction::new(date(2015, 10, 2), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-5), "HOOL")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(100.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        let filled = &result.transaction.postings[1];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(amount.currency, "USD");
        assert_eq!(amount.number, dec!(500.00)); // Positive (receiving cash)
    }

    // =========================================================================
    // Multi-currency interpolation tests
    // =========================================================================

    #[test]
    fn test_interpolate_multi_currency_single_elided() {
        // Test case from basic.beancount:
        // 2008-04-02 * "Gilbert paid back for iPhone"
        //   Assets:Cash                            440.00 CAD
        //   Assets:AccountsReceivable             -431.92 USD
        //   Assets:Cash
        //
        // Expected: The elided Assets:Cash becomes TWO postings:
        //   Assets:Cash: -440.00 CAD
        //   Assets:Cash: 431.92 USD
        let txn = Transaction::new(date(2008, 4, 2), "Gilbert paid back for iPhone")
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(440.00), "CAD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:AccountsReceivable",
                Amount::new(dec!(-431.92), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // Should now have 4 postings (original 3 + 1 added for second currency)
        assert_eq!(
            result.transaction.postings.len(),
            4,
            "should split elided posting into 2"
        );

        // Check that all residuals are zero
        for (currency, residual) in &result.residuals {
            assert!(
                residual.abs() < dec!(0.01),
                "{currency} residual should be ~0, got {residual}"
            );
        }

        // Verify the amounts (order may vary based on HashMap iteration)
        let mut found_cad = false;
        let mut found_usd = false;
        for posting in &result.transaction.postings {
            if let Some(amount) = get_amount(posting)
                && posting.account.as_str() == "Assets:Cash"
            {
                if amount.currency == "CAD" && amount.number == dec!(-440.00) {
                    found_cad = true;
                } else if amount.currency == "USD" && amount.number == dec!(431.92) {
                    found_usd = true;
                }
            }
        }
        assert!(found_cad, "should have -440.00 CAD posting");
        assert!(found_usd, "should have 431.92 USD posting");
    }

    /// A failure after a write must leave the transaction as the author wrote
    /// it.
    ///
    /// This is the invariant `Rollback` exists for, and it is not hypothetical:
    /// the number-only branch writes `units` and only then folds the value
    /// into the residual, so an overflow there fails with a posting already
    /// filled. A failed transaction is not discarded — `run_booking` sets it
    /// aside and `finalize` merges it back into `Ledger.directives` — so
    /// leaving the fill in place would show the user an amount nobody wrote.
    ///
    /// Before this was in-place the property came free from interpolating a
    /// clone and dropping it. Now it has to be maintained, so it is asserted.
    #[test]
    fn a_failure_after_a_write_leaves_the_transaction_untouched() {
        use rustledger_core::IncompleteAmount;

        // MAX + 1 overflows, and the second posting's units are written
        // before the addition that discovers it.
        let mut txn = Transaction::new(date(2024, 1, 15), "overflow")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(Decimal::MAX, "USD")))
            .with_synthesized_posting(Posting {
                units: Some(IncompleteAmount::NumberOnly(dec!(1))),
                ..Posting::auto("Assets:B")
            });
        let before = txn.clone();

        let tolerances: std::collections::HashMap<Currency, Decimal> =
            std::collections::HashMap::new();
        let err =
            interpolate_in_place(&mut txn, &tolerances).expect_err("MAX + 1 must not interpolate");

        assert!(
            matches!(err, InterpolationError::Unrepresentable { .. }),
            "expected the overflow to be reported, got {err:?}"
        );
        assert_eq!(
            txn, before,
            "a transaction that failed to interpolate must read exactly as it \
             was passed in - it is merged back into the ledger and shown"
        );
    }

    /// A failure on the SECOND inferred cost must not erase the first one.
    ///
    /// The inferred-cost write took the existing spec out of the posting and
    /// only then asked `Rollback` to snapshot it, so the snapshot recorded a
    /// posting with no cost and `restore` handed back `10 SHARES` where the
    /// author wrote `10 SHARES {EUR}`. Failed transactions are merged back
    /// into the ledger and displayed, so the user saw a cost they never
    /// removed silently vanish.
    ///
    /// This is the same invariant as
    /// `a_failure_after_a_write_leaves_the_transaction_untouched`, on the
    /// path that test does not reach.
    #[test]
    fn a_failed_second_inference_does_not_erase_the_first_postings_cost() {
        use rustledger_core::CostSpec;

        let mut txn = Transaction::new(date(2024, 1, 15), "second inference fails")
            .with_synthesized_posting(
                Posting::new("Assets:Shares", Amount::new(dec!(10), "SHARES"))
                    .with_cost(CostSpec::empty().with_currency("EUR")),
            )
            .with_synthesized_posting(Posting::new("Assets:CashE", Amount::new(dec!(-900), "EUR")))
            .with_synthesized_posting(
                Posting::new("Assets:Bonds", Amount::new(Decimal::MAX, "BONDS"))
                    .with_cost(CostSpec::empty().with_currency("USD")),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:CashU",
                Amount::new(dec!(-2.55), "USD"),
            ));
        let before = txn.clone();

        let tolerances: std::collections::HashMap<Currency, Decimal> =
            std::collections::HashMap::new();
        let err = interpolate_in_place(&mut txn, &tolerances)
            .expect_err("the USD group's cost underflows and must be reported");
        assert!(
            matches!(err, InterpolationError::PerUnitCostUnderflow { .. }),
            "expected the underflow to be reported, got {err:?}"
        );
        assert_eq!(
            txn, before,
            "a transaction that failed to interpolate must read exactly as it \
             was passed in - the first posting's cost currency is not ours to \
             drop"
        );
    }

    /// A cost solved from a residual can UNDERFLOW, and a division that
    /// succeeded does not prove its result is usable.
    ///
    /// `total / |units|` with `units` at `Decimal::MAX` gives a quotient
    /// below `rust_decimal`'s 1e-28 minimum, so `checked_div` returns
    /// `Some(0)` — no overflow to catch — and that per-unit no longer
    /// reproduces the total: `0 * 7.9e28` is `0`, not `2.55`.
    /// `BookedCost::new` debug-asserts exactly that invariant, so the engine
    /// has to construct through `try_new` and report instead of asserting.
    ///
    /// Found by the widened booking fuzzer (#2340); the crash input is kept
    /// at `fuzz/regressions/fuzz_booking/booked-cost-underflow-2344`.
    #[test]
    fn an_inferred_cost_that_underflows_to_zero_is_reported_not_asserted() {
        use rustledger_core::CostSpec;

        let txn = Transaction::new(date(2024, 1, 15), "underflowing inferred cost")
            .with_synthesized_posting(
                Posting::new("Assets:Shares", Amount::new(Decimal::MAX, "SHARES"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-2.55), "USD")));

        let err = interpolate(&txn)
            .expect_err("a per-unit that cannot reproduce its total must not be booked");
        // Named for its cause, not as an amount out of range (#2689).
        assert!(
            matches!(
                err,
                InterpolationError::PerUnitCostUnderflow { ref currency, total, units }
                    if currency.as_str() == "USD" && total == dec!(2.55) && units == Decimal::MAX
            ),
            "expected the underflow to be reported, got {err:?}"
        );
        assert!(!err.to_string().contains("range"), "{err}");
    }

    /// The elided posting absorbs currencies in the order the transaction
    /// introduces them.
    ///
    /// This is what `Residuals` being ordered buys. The `HashMap` it replaced
    /// used `RandomState`, seeded per process, so the split below emitted its
    /// postings in a different currency order on each run — `report balances`
    /// on a two-currency ledger produced two different outputs across 30 runs
    /// before this change and one after. Amounts always agreed, which is why
    /// `test_interpolate_multi_currency_three_currencies` above never caught
    /// it: it asserts the posting COUNT and that residuals are ~zero, and
    /// deliberately says nothing about which currency landed where.
    #[test]
    fn multi_currency_absorption_follows_source_order() {
        let txn = Transaction::new(date(2024, 1, 15), "order")
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(100), "USD")))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(200), "EUR")))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(300), "GBP")))
            .with_synthesized_posting(Posting::auto("Equity:Opening"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // Postings 0..3 are the ones written; 3.. are what the elided posting
        // became.
        let absorbed: Vec<&str> = result.transaction.postings[3..]
            .iter()
            .map(|p| {
                get_amount(p)
                    .expect("every absorbed posting is filled")
                    .currency
                    .as_str()
            })
            .collect();
        assert_eq!(
            absorbed,
            ["USD", "EUR", "GBP"],
            "absorbed currencies must follow the order the transaction \
             introduces them, not a hash order that varies per process"
        );
    }

    #[test]
    fn test_interpolate_multi_currency_three_currencies() {
        // Three currencies with one elided posting
        let txn = Transaction::new(date(2024, 1, 15), "Multi-currency test")
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(100), "USD")))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(200), "EUR")))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(300), "GBP")))
            .with_synthesized_posting(Posting::auto("Equity:Opening"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // Should now have 6 postings (original 4 + 2 added)
        assert_eq!(result.transaction.postings.len(), 6);

        // All residuals should be zero
        for (currency, residual) in &result.residuals {
            assert!(
                residual.abs() < dec!(0.01),
                "{currency} residual should be ~0, got {residual}"
            );
        }
    }

    // =========================================================================
    // Cost currency inference tests (issue #203)
    // =========================================================================

    /// Test interpolation with cost currency inferred from other postings.
    /// This is the exact case from issue #203.
    #[test]
    fn test_interpolate_cost_currency_inferred_from_other_posting() {
        // 2026-01-01 * "Opening balance"
        //   Assets:Vanguard:IRA:Trad:VFIFX  10 VFIFX {100}
        //   Equity:Opening-Balances
        //
        // The cost currency should be inferred, and the elided posting should
        // be filled with -1000 USD.
        let txn = Transaction::new(date(2026, 1, 1), "Opening balance")
            .with_synthesized_posting(
                Posting::new(
                    "Assets:Vanguard:IRA:Trad:VFIFX",
                    Amount::new(dec!(10), "VFIFX"),
                )
                .with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(100) }),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Equity:Opening-Balances",
                Amount::new(dec!(-1000), "USD"),
            ));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // Transaction should balance
        let residual = result
            .residuals
            .get("USD")
            .copied()
            .unwrap_or(Decimal::ZERO);
        assert!(
            residual.abs() < dec!(0.01),
            "USD residual should be ~0, got {residual}"
        );
    }

    /// Test interpolation where the cash posting is elided.
    #[test]
    fn test_interpolate_cost_currency_inferred_elided_cash() {
        // Like issue #203 but with elided cash posting:
        // 2026-01-01 * "Opening balance"
        //   Assets:Vanguard:IRA:Trad:VFIFX  10 VFIFX {100}
        //   Equity:Opening-Balances  -1000 USD
        //
        // Both postings are complete, should just balance.
        let txn = Transaction::new(date(2026, 1, 1), "Opening balance")
            .with_synthesized_posting(
                Posting::new(
                    "Assets:Vanguard:IRA:Trad:VFIFX",
                    Amount::new(dec!(10), "VFIFX"),
                )
                .with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(100) }),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Equity:Opening-Balances",
                Amount::new(dec!(-1000), "USD"),
            ));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // No postings filled since both are complete
        assert!(result.filled_indices.is_empty());

        // Should balance
        let residual = result
            .residuals
            .get("USD")
            .copied()
            .unwrap_or(Decimal::ZERO);
        assert!(
            residual.abs() < dec!(0.01),
            "USD residual should be ~0, got {residual}"
        );
    }

    // =========================================================================
    // Interpolation rounding tests (issue #268)
    // =========================================================================

    /// Test that interpolated amounts are rounded to match the precision of other amounts.
    /// This matches Python beancount's behavior where interpolated amounts use the same
    /// quantum (decimal places) as other amounts in the same currency.
    ///
    /// Issue: <https://github.com/rustledger/rustledger/issues/268>
    #[test]
    fn test_interpolate_rounds_to_quantum() {
        // From issue #268:
        // 2026-01-02 * "..."
        //   Assets:Cash
        //   Assets:Abc                    12.3340 ABC {140.02 USD, 2025-01-01}
        //   Expenses:Abc                    -0.01 USD
        //
        // Cost: 12.3340 * 140.02 = 1727.006680 USD
        // Python rounds Cash to -1727.00 (2 decimal places from -0.01 USD)
        // Residual: 1727.006680 - 0.01 - 1727.00 = -0.003320 USD (within 0.005 tolerance)
        let txn = Transaction::new(date(2026, 1, 2), "Test")
            .with_synthesized_posting(Posting::auto("Assets:Cash"))
            .with_synthesized_posting(
                Posting::new("Assets:Abc", Amount::new(dec!(12.3340), "ABC")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(140.02),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Expenses:Abc",
                Amount::new(dec!(-0.01), "USD"),
            ));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // Check that Cash was filled
        assert_eq!(result.filled_indices, vec![0]);

        // The interpolated amount should be rounded to 2 decimal places
        // (matching the -0.01 USD in Expenses:Abc)
        let filled = &result.transaction.postings[0];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(amount.currency, "USD");
        assert_eq!(
            amount.number,
            dec!(-1727.00),
            "should be -1727.00 USD (rounded to 2 decimal places)"
        );

        // The residual should be non-zero but small (within tolerance)
        let residual = result
            .residuals
            .get("USD")
            .copied()
            .unwrap_or(Decimal::ZERO);
        assert_eq!(
            residual,
            dec!(-0.003320),
            "residual should be -0.003320 USD"
        );
    }

    /// #2034: the residual beancount absorbs and we used to keep.
    ///
    /// A `-0.04241 UNIT {39.37 USD}` disposal weighs `-1.6696817 USD` against
    /// a `1.67 USD` fee, leaving `0.0003183`. The old carve-out fired exactly
    /// here — `round_dp(2)` gives zero, so it kept full precision and wrote
    /// `-0.0003183` into the capital-gains account. Beancount quantizes to
    /// `-0.00` and lets the 0.0003183 sit inside USD's 0.005 tolerance.
    #[test]
    fn interpolate_absorbs_capital_gains_rounding_residual() {
        let txn = Transaction::new(date(2013, 9, 5), "TRANSFER - MATCH - Investment Expense")
            .with_synthesized_posting(Posting::new(
                "Assets:Vanguard",
                Amount::new(dec!(-1.6696817), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Expenses:Fees:Vanguard",
                Amount::new(dec!(1.67), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Income:Vanguard:CapitalGains"));

        let r = interpolate(&txn).expect("interpolation should succeed");

        // Quantized to 0.00 and KEPT — beancount writes `-0.00 USD` here, and
        // only an already-zero residual gets pruned. Pre-fix this was
        // `-0.0003183`.
        let gains = r
            .transaction
            .postings
            .iter()
            .find(|p| p.account.as_str().contains("CapitalGains"))
            .and_then(|p| get_amount(p))
            .expect("the gains posting survives; only zero RESIDUALS are pruned");
        assert_eq!(gains.number, dec!(0));
        assert_eq!(gains.currency, Currency::from("USD"));

        let residual = r.residuals.get("USD").copied().unwrap_or(Decimal::ZERO);
        assert_eq!(residual, dec!(0.0003183));
        assert!(
            residual.abs() <= dec!(0.005),
            "must stay inside USD's tolerance or the validator would raise E3001"
        );
    }

    /// A zero tolerance must disable quantization, not mean "round to 0 dp".
    ///
    /// Beancount guards with a truthiness test (`if tolerance:`), so a
    /// tolerance of exactly zero skips `quantize` entirely. Porting that as
    /// `if let Some(t)` instead would compute `(0 * 2).normalize() == 0`,
    /// read its exponent as 0, and `round_dp(0)` the fill — reviving #274's
    /// "0.049 becomes 0" on any ledger that sets the multiplier to zero.
    #[test]
    fn zero_tolerance_skips_quantization() {
        assert_eq!(
            round_interpolated(dec!(-0.049), Some(Decimal::ZERO)),
            dec!(0.049),
            "a zero tolerance must pass the value through untouched"
        );
        assert_eq!(
            round_interpolated(dec!(-0.049), None),
            dec!(0.049),
            "an absent tolerance behaves the same way"
        );
        // Sanity: a real tolerance at this scale does quantize.
        assert_eq!(
            round_interpolated(dec!(-0.049), Some(dec!(0.005))),
            dec!(0.05)
        );
    }

    /// The invariant the whole rule exists to guarantee: quantizing a solved
    /// number never pushes the leftover residual past the tolerance the
    /// balance validator will measure it against.
    ///
    /// `quantize` rounds to the EXPONENT of `2t`, and for a normalized
    /// `d = D x 10^e` with integer `D >= 1` we have `10^e <= d`, so the
    /// half-ulp is `1/2 x 10^e <= 1/2 x 2t = t`. That bound is what makes
    /// beancount's literal `2` safe at every `tolerance_multiplier` — and it
    /// is the reason the alternative reading of blais's TODO (use
    /// `1 / tolerance_multiplier`, reconstructing the raw quantum `q` whose
    /// half-ulp is `q/2` against a tolerance of only `q x multiplier`) is
    /// NOT adopted: it breaks this for every multiplier below 0.5.
    ///
    /// The sweep has to straddle the grid. An earlier version probed only
    /// residuals far below it, where everything rounds to zero and the
    /// leftover is trivially small — it survived a mutation that rounded a
    /// full decimal position too coarse. The step below is finer than the
    /// tightest grid in play (0.0001) and the range spans several multiples
    /// of the widest (0.01), so exact midpoints are sampled.
    /// `option "inferred_tolerance_default"` must actually reach the
    /// interpolated value.
    ///
    /// It parsed, threaded into `TolerancePolicy`, reached
    /// `transaction_tolerances` (which returns `{USD: 0.01}` here) and passed
    /// every guard in `round_interpolated` — and then changed nothing,
    /// because `quantize_to_exponent` used `round_dp`, which rounds DOWN to
    /// at most `dp` places and never pads up. `(-100).round_dp(2)` is `-100`.
    /// So the whole option was silently inert end to end.
    ///
    /// beancount 3.2.3 on this ledger fills `-100.00`; without the option it
    /// fills `-100`, and both tools agree in that case. Asserts on
    /// `to_string()` because `Decimal`'s `==` cannot see the scale that is
    /// the entire subject.
    #[test]
    fn an_inferred_tolerance_default_quantizes_the_interpolated_amount() {
        let txn = Transaction::new(rustledger_core::naive_date(2018, 1, 1).unwrap(), "t")
            .with_flag('*')
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(100), "USD")))
            .with_synthesized_posting(Posting::auto("Equity:O"));

        let fill = |policy: &crate::TolerancePolicy| {
            let result = crate::interpolate_with_tolerances(&txn, &policy.options())
                .expect("fixture interpolates");
            result
                .transaction
                .postings
                .iter()
                .find(|p| p.value.account == "Equity:O")
                .and_then(|p| p.value.amount())
                .expect("the elided posting is filled")
                .number
                .to_string()
        };

        let mut with_default = crate::TolerancePolicy::default();
        with_default.defaults.insert("USD".to_string(), dec!(0.01));
        assert_eq!(
            fill(&with_default),
            "-100.00",
            "the option must land the fill on the 0.01 grid",
        );

        // Without it, no tolerance applies to a scale-0 amount and the fill
        // keeps its natural scale — bean-query agrees here too.
        assert_eq!(fill(&crate::TolerancePolicy::default()), "-100");
    }

    /// A residual that rounds ONTO zero keeps its sign, as Python does.
    ///
    /// The grid lands `-0.004` on zero, and `round_dp` drops the sign there —
    /// so a hand-rolled `round_dp` + `rescale` filled `0.00` where beancount
    /// fills `-0.00`. Verified against beancount 3.2.3 on the same ledger.
    /// Quantized-to-zero fills are deliberately kept (the prune below only
    /// removes EXACTLY-zero residuals), so this is visible output, not an
    /// internal detail. Copilot's catch on #2052 — and the reason this path
    /// calls `rustledger_core::round_dp_python` rather than re-deriving it.
    #[test]
    fn a_residual_rounding_onto_zero_keeps_its_sign() {
        let txn = Transaction::new(rustledger_core::naive_date(2018, 1, 1).unwrap(), "t")
            .with_flag('*')
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(100.004), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-100.000), "USD")))
            .with_synthesized_posting(Posting::auto("Equity:O"));

        let mut policy = crate::TolerancePolicy::default();
        policy.defaults.insert("USD".to_string(), dec!(0.01));
        let result =
            crate::interpolate_with_tolerances(&txn, &policy.options()).expect("interpolates");

        let filled = result
            .transaction
            .postings
            .iter()
            .find(|p| p.value.account == "Equity:O")
            .and_then(|p| p.value.amount())
            .expect("the elided posting is filled")
            .number;

        assert_eq!(
            filled.to_string(),
            "-0.00",
            "a negative residual that rounds onto zero must keep its sign",
        );
    }

    #[test]
    fn rounding_error_never_exceeds_tolerance() {
        let quantum = dec!(0.01);
        for multiplier in [dec!(0.5), dec!(0.3), dec!(0.1), dec!(0.05), dec!(0.01)] {
            let tolerance = quantum * multiplier;
            for step in 0..=500_i64 {
                let residual = Decimal::new(step, 4);
                let filled = round_interpolated(residual, Some(tolerance));
                let leftover = residual + filled;
                assert!(
                    leftover.abs() <= tolerance,
                    "multiplier {multiplier}: residual {residual} -> fill {filled} \
                     leaves {leftover}, past tolerance {tolerance}"
                );
            }
        }
    }

    /// A quantum with 5+ significant digits is not "user specified", so
    /// beancount declines to quantize against it. Mirrors
    /// `is_tolerance_user_specified`.
    #[test]
    fn machine_derived_quantum_skips_quantization() {
        // 2 * 0.000061725 = 0.00012345 -> five digits -> no quantization.
        let tolerance = dec!(0.000061725);
        assert_eq!(
            round_interpolated(dec!(-0.123456789), Some(tolerance)),
            dec!(0.123456789)
        );
    }

    /// `normalized_parts` reproduces Python's `Decimal.normalize()`, including
    /// the positive exponent `rust_decimal` cannot represent.
    #[test]
    fn normalized_parts_matches_python_normalize() {
        // Python: Decimal('0.01').normalize() -> 0.01, digits (1,), exp -2
        assert_eq!(normalized_parts(dec!(0.01)), (1, -2));
        // Decimal('0.006').normalize() -> 0.006, digits (6,), exp -3
        assert_eq!(normalized_parts(dec!(0.006)), (1, -3));
        // Decimal('0.0002469').normalize() -> digits (2,4,6,9), exp -7
        assert_eq!(normalized_parts(dec!(0.0002469)), (4, -7));
        // Decimal('1').normalize() -> 1, digits (1,), exp 0
        assert_eq!(normalized_parts(dec!(1)), (1, 0));
        // Decimal('10000').normalize() -> 1E+4, digits (1,), exp 4.
        // rust_decimal keeps this as mantissa 10000 / scale 0, so the
        // trailing-zero stripping is what recovers Python's answer.
        assert_eq!(normalized_parts(dec!(10000)), (1, 4));
        assert_eq!(normalized_parts(Decimal::ZERO), (1, 0));
    }

    /// Mixed scales in one currency round to the COARSEST, not the finest.
    ///
    /// This test used to assert the reverse — that `0.1 USD` (scale 1) and
    /// `0.001 USD` (scale 3) interpolate at scale 3, giving `-0.101`. That
    /// was a divergence. Beancount's tolerance is the MAX over each posting's
    /// `quantum x multiplier`, so the coarse `0.1` leg sets USD's tolerance
    /// to 0.05 and the rounding grid to 0.1; beancount 3.2.3 fills
    /// `Assets:Cash` with `-0.1 USD` on this exact ledger, 0 errors.
    ///
    /// Taking the finest scale is the strictly worse choice: it preserves
    /// digits the transaction never claimed and, in #2034's shape, preserved
    /// a residual beancount had already absorbed.
    #[test]
    fn test_interpolate_rounds_to_coarsest_tolerance() {
        let txn = Transaction::new(date(2024, 1, 15), "Test")
            .with_synthesized_posting(Posting::new("Expenses:A", Amount::new(dec!(0.1), "USD")))
            .with_synthesized_posting(Posting::new("Expenses:B", Amount::new(dec!(0.001), "USD")))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        let filled = &result.transaction.postings[2];
        let amount = get_amount(filled).expect("should have amount");

        assert_eq!(amount.number, dec!(-0.1), "coarsest grid (0.1), not 0.001");
        assert_eq!(amount.number.scale(), 1);

        // The 0.001 left behind is inside the 0.05 tolerance, so the balance
        // validator accepts it — which is what makes the coarse rounding safe.
        let residual = result
            .residuals
            .get("USD")
            .copied()
            .unwrap_or(Decimal::ZERO);
        assert_eq!(residual, dec!(0.001));
        assert!(residual.abs() <= dec!(0.05));
    }

    /// Test that cost spec scale is used when other postings have lower scale.
    ///
    /// Issue: <https://github.com/rustledger/rustledger/issues/333>
    ///
    /// When a transaction has:
    /// - A cost spec with decimal places (e.g., {2800.01 CAD})
    /// - Other postings with fewer decimal places (e.g., 1 CAD)
    ///
    /// The interpolated amount should use the cost spec's scale, not the
    /// lower scale from other postings.
    #[test]
    fn test_interpolate_cost_scale_preserved() {
        // From issue #333:
        // 2026-01-19 * "Buy stock"
        //   Assets:Stock  1 CSU { 2800.01 CAD }
        //   Expenses:Commission  1 CAD
        //   Assets:Cash
        //
        // Cost: 1 * 2800.01 = 2800.01 CAD (scale 2)
        // Commission: 1 CAD (scale 0)
        // Without fix: Cash rounds to -2801.00 (scale 0), leaving 0.01 residual
        // With fix: Cash is -2801.01 (scale 2), transaction balances
        let txn = Transaction::new(date(2026, 1, 19), "Buy stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(1), "CSU")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(2800.01),
                        })
                        .with_currency("CAD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Expenses:Commission",
                Amount::new(dec!(1), "CAD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        // Check that Cash was filled
        assert_eq!(result.filled_indices, vec![2]);

        // The interpolated amount should be -2801.01 (scale 2 from cost spec)
        let filled = &result.transaction.postings[2];
        let amount = get_amount(filled).expect("should have amount");
        assert_eq!(amount.currency, "CAD");
        assert_eq!(
            amount.number,
            dec!(-2801.01),
            "should be -2801.01 CAD (preserving cost spec precision)"
        );

        // Transaction should balance (no residual)
        let residual = result
            .residuals
            .get("CAD")
            .copied()
            .unwrap_or(Decimal::ZERO);
        assert!(
            residual.is_zero(),
            "CAD residual should be 0, got {residual}"
        );
    }

    // =========================================================================
    // Currency inference from cost basis tests
    // =========================================================================

    /// Test that zero-amount postings are removed when transaction balances perfectly.
    /// Zero-amount interpolated postings are pruned by booking.
    ///
    /// When a transaction with cost basis balances to zero (cost equals
    /// cash), the elided counterpart fills with 0 and gets dropped from
    /// the booked output — matches Python beancount's display behavior.
    /// The #877 invariant (catching E1001 on the elided posting's
    /// account) is preserved by running the loader's early-phase
    /// account validator BEFORE booking; see `rustledger-validate`'s
    /// `Phase::Early` and `test_zero_interpolated_posting_keeps_e1001_on_unopened_account`
    /// in `rustledger-loader/tests/loader_test.rs` for the
    /// end-to-end coverage.
    ///
    /// Example:
    /// ```beancount
    /// Assets:Crypto    100 USDC {1.0 USD, 2022-04-16}
    /// Assets:Cash     -100 USD
    /// Income:Trading   ; <- fills to 0 USD, pruned
    /// ```
    #[test]
    fn test_interpolate_balanced_cost_prunes_zero_posting() {
        let txn = Transaction::new(date(2022, 4, 16), "Trade")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(100), "USDC")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(1.0) })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-100), "USD")))
            .with_synthesized_posting(Posting::auto("Income:Trading"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        assert!(
            result.filled_indices.is_empty(),
            "zero-amount filled posting should have been pruned"
        );
        assert_eq!(
            result.transaction.postings.len(),
            2,
            "Income:Trading filled to 0 USD should be pruned"
        );
        assert!(
            !result
                .transaction
                .postings
                .iter()
                .any(|p| p.account.as_str() == "Income:Trading"),
            "Income:Trading should not be in postings after pruning"
        );
    }

    /// Zero-cost basis: empty posting fills to 0 and is pruned.
    ///
    /// Example:
    /// ```beancount
    /// Assets:Crypto    100 TOKEN {0 USD}
    /// Income:Bonus     ; <- fills to 0 USD, pruned
    /// ```
    #[test]
    fn test_interpolate_zero_cost_prunes_zero_posting() {
        let txn = Transaction::new(date(2022, 4, 16), "Free tokens")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(100), "TOKEN")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(0) })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::auto("Income:Bonus"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        assert!(
            result.filled_indices.is_empty(),
            "zero-amount filled posting should have been pruned"
        );
        assert_eq!(result.transaction.postings.len(), 1);
    }

    /// Zero total cost: empty posting fills to 0 and is pruned.
    ///
    /// Example:
    /// ```beancount
    /// Assets:Crypto    100 TOKEN {{0 USD}}
    /// Income:Bonus     ; <- fills to 0 USD, pruned
    /// ```
    #[test]
    fn test_interpolate_zero_total_cost_prunes_zero_posting() {
        let txn = Transaction::new(date(2022, 4, 16), "Free tokens")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(100), "TOKEN")).with_cost(
                    rustledger_core::CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total { value: dec!(0) })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::auto("Income:Bonus"));

        let result = interpolate(&txn).expect("interpolation should succeed");

        assert!(
            result.filled_indices.is_empty(),
            "zero-amount filled posting should have been pruned"
        );
        assert_eq!(result.transaction.postings.len(), 1);
    }

    // ─── Issue #1026: empty cost spec + missing posting in same group ───
    //
    // bean-check rejects with "Too many missing numbers for currency
    // group 'CCY'" when a transaction has both:
    //   1. A posting with empty cost spec `{}` (cost-basis weight unknown
    //      until booking-pass lot matching).
    //   2. Another posting in the same currency group missing its amount.
    //
    // Pre-fix, rledger silently used the price annotation as the
    // posting's weight when cost was unknown, producing a balanced
    // residual and accepting the transaction.

    /// Minimal repro from #1026's body: position with `{} @ price` plus
    /// missing-amount Income:PnL must error.
    #[test]
    fn test_interpolate_empty_cost_spec_with_missing_amount_errors() {
        use rustledger_core::CostSpec;

        let txn = Transaction::new(date(2022, 1, 12), "sell what was never bought")
            .with_synthesized_posting(
                Posting::new(
                    "Assets:Htsec:Positions",
                    Amount::new(dec!(-13000.00), "SH513050"),
                )
                .with_cost(CostSpec::empty()) // empty `{}` — unknown cost
                .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                    dec!(1.300),
                    "CNY",
                ))),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Htsec:Cash",
                Amount::new(dec!(16900.00), "CNY"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Htsec:Cash",
                Amount::new(dec!(-0.85), "CNY"),
            ))
            .with_synthesized_posting(Posting::new(
                "Expenses:Htsec:Commission",
                Amount::new(dec!(0.85), "CNY"),
            ))
            .with_synthesized_posting(Posting::auto("Income:Htsec:PnL"));

        let result = interpolate(&txn);
        assert!(
            matches!(result, Err(InterpolationError::MultipleMissing { .. })),
            "expected MultipleMissing error from empty cost spec + missing posting; got {result:?}"
        );
        if let Err(InterpolationError::MultipleMissing { currency, count }) = result {
            assert_eq!(currency.as_str(), "CNY");
            assert!(
                count >= 2,
                "expected count >= 2 unknowns in CNY group, got {count}"
            );
        }
    }

    /// Empty cost spec by itself (no other missing posting) is OK — the
    /// booking pass will resolve the lot match. Pre- and post-fix should
    /// agree.
    #[test]
    fn test_interpolate_empty_cost_spec_alone_ok() {
        use rustledger_core::CostSpec;

        let txn = Transaction::new(date(2022, 1, 12), "Sell HOOL")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-10), "HOOL"))
                    .with_cost(CostSpec::empty())
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(150),
                        "USD",
                    ))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(1500), "USD")));

        let result = interpolate(&txn);
        assert!(
            result.is_ok(),
            "single empty cost spec with no missing postings should succeed; got {result:?}"
        );
    }

    /// Two empty cost specs in the same currency group: two cost-unknowns
    /// in one group, no missing-amount postings needed → still errors.
    #[test]
    fn test_interpolate_two_empty_cost_specs_same_currency_errors() {
        use rustledger_core::CostSpec;

        let txn = Transaction::new(date(2022, 1, 12), "Two unknown-cost sells")
            .with_synthesized_posting(
                Posting::new("Assets:StockA", Amount::new(dec!(-10), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(150),
                        "USD",
                    ))),
            )
            .with_synthesized_posting(
                Posting::new("Assets:StockB", Amount::new(dec!(-5), "GOOG"))
                    .with_cost(CostSpec::empty())
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(2000),
                        "USD",
                    ))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(11500), "USD")));

        let result = interpolate(&txn);
        assert!(
            matches!(result, Err(InterpolationError::MultipleMissing { .. })),
            "two empty cost specs in same currency should error; got {result:?}"
        );
    }

    /// Issue #1705: an augmenting `{}` posting with one balancing leg has
    /// its per-unit cost inferred from the residual (like beancount), not
    /// left with an empty cost basis. `1000 USD {}` + `-900 EUR` → the lot
    /// is booked at 0.9 EUR/unit.
    ///
    /// Also pins the quotient's SCALE. `rust_decimal` picks a non-minimal
    /// scale for an exact quotient — `900 / 1000` is `0.90`, not `0.9` —
    /// where Python's decimal reduces an exact result, so bean-query reports
    /// `cost_number` as `0.9`. The extra zero claims a significant digit the
    /// quotient does not have, and it is written into the posting.
    ///
    /// The scale assertion is load-bearing: `Decimal`'s `PartialEq` ignores
    /// scale, so this test read `dec!(0.90)` and passed either way. A value
    /// comparison alone cannot see this regression.
    #[test]
    fn test_interpolate_augmenting_empty_cost_inferred_from_residual() {
        use rustledger_core::{CostNumber, CostSpec};

        let txn = Transaction::new(date(2024, 1, 2), "buy USD")
            .with_synthesized_posting(
                Posting::new("Assets:Broker", Amount::new(dec!(1000), "USD"))
                    .with_cost(CostSpec::empty()), // augmenting `{}` — no price
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-900), "EUR")));

        let result = interpolate(&txn).expect("augmenting `{}` should interpolate its cost");
        let cost = result.transaction.postings[0]
            .cost
            .as_ref()
            .expect("cost spec should be present");
        assert_eq!(cost.currency.as_deref(), Some("EUR"));
        match cost.number {
            Some(CostNumber::PerUnitFromTotal(b)) => {
                assert_eq!(b.per_unit, dec!(0.9), "per-unit cost");
                assert_eq!(
                    b.per_unit.scale(),
                    1,
                    "minimal scale — got {} (scale {})",
                    b.per_unit,
                    b.per_unit.scale()
                );
                // What reaches `cost_number` in BQL output.
                assert_eq!(b.per_unit.to_string(), "0.9");
                assert_eq!(b.total, dec!(900), "preserved total");
            }
            other => panic!("expected PerUnitFromTotal, got {other:?}"),
        }
        // Cost currency now balances.
        assert_eq!(
            result
                .residuals
                .get("EUR")
                .copied()
                .unwrap_or(Decimal::ZERO),
            Decimal::ZERO
        );
    }

    /// Cost-unknown in one currency + missing-amount posting in a
    /// DIFFERENT currency: should succeed. The two unknowns belong to
    /// disjoint currency groups, so the rule is satisfied per-group.
    /// Verifies the rule check is per-currency, not global.
    #[test]
    fn test_interpolate_empty_cost_spec_with_missing_in_different_currency_ok() {
        use rustledger_core::CostSpec;

        let txn = Transaction::new(date(2022, 1, 12), "Sale + currency-known absorber")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-10), "HOOL"))
                    .with_cost(CostSpec::empty()) // cost-unknown in USD
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(150),
                        "USD",
                    ))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(1500), "USD")))
            .with_synthesized_posting(Posting::new("Expenses:Fee", Amount::new(dec!(5), "EUR")))
            .with_synthesized_posting(Posting {
                // Missing amount, currency known via CurrencyOnly: lands in EUR.
                units: Some(IncompleteAmount::CurrencyOnly("EUR".into())),
                ..Posting::auto("Income:Misc")
            });

        let result = interpolate(&txn);
        assert!(
            result.is_ok(),
            "cost-unknown in USD + missing-amount in EUR should succeed (disjoint groups); \
             got {result:?}"
        );
    }

    /// Issue #1107: an interpolated residual must not inherit the high
    /// scale of a derived per-unit cost (which can be 26+ digits from
    /// `total / units` division). Python beancount quantizes the
    /// residual to currency precision derived from explicit posting
    /// units, not cost spec scales.
    ///
    /// Repro: a sell with explicit high-precision per-unit cost. Pre-fix,
    /// the cost scale (5) merged into `max_scale_by_currency[USD]`,
    /// rounding the residual to 5dp (`-36.72498`). Post-fix, only the
    /// `336.73 USD` cash side contributes to USD precision (scale=2), so
    /// the residual is `-36.72` (matches bean-query exactly).
    #[test]
    fn test_interpolate_residual_ignores_cost_spec_scale() {
        use rustledger_core::CostSpec;

        let cost_spec = CostSpec {
            number: Some(rustledger_core::CostNumber::PerUnit {
                value: dec!(170.16734),
            }),
            currency: Some(Currency::from("USD")),
            date: None,
            label: None,
            merge: false,
        };

        let txn = Transaction::new(date(2016, 2, 12), "Sell")
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(336.73), "USD"),
            ))
            .with_synthesized_posting(
                Posting::new("Assets:Brokerage", Amount::new(dec!(-1.763), "STOCK"))
                    .with_cost(cost_spec)
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(191.00),
                        "USD",
                    ))),
            )
            .with_synthesized_posting(Posting::auto("Income:Capital-Gains"));

        let result = interpolate(&txn).expect("interpolation should succeed");
        let filled = &result.transaction.postings[2];
        let amount = get_amount(filled).expect("Income should have amount");

        assert_eq!(
            amount.currency.as_str(),
            "USD",
            "residual currency should be USD"
        );
        assert_eq!(
            amount.number.scale(),
            2,
            "residual scale must be 2 (USD precision from `336.73 USD`), \
             not 5 (from cost spec). Pre-fix this was 5. (#1107)"
        );
        assert_eq!(
            amount.number,
            dec!(-36.72),
            "residual value should match bean-query exactly (#1107). \
             Was -36.72498 before fix."
        );
    }

    /// End-to-end #1107 repro through the booking pass — this is the
    /// path that actually surfaces in real ledgers, where the booking
    /// engine derives a 26+ digit per-unit cost from `{{total}} / units`
    /// (or lot-matches a `{}` sell against such a derived cost) and
    /// previously propagated that scale into the interpolated residual.
    ///
    /// Concretely models the healthequity fixture pattern: buy with
    /// `{{total}}` total cost, sell with `{}` lot-match. After booking,
    /// the sell's filled `CostSpec` carries the high-scale `per_unit` from
    /// the division — and interpolation must STILL round the missing
    /// Income residual to USD's 2dp (no posting-unit-scale cost-scale
    /// contamination).
    #[test]
    fn test_interpolate_residual_after_booking_total_cost_division() {
        use crate::book::BookingEngine;
        use rustledger_core::{Cost, CostSpec, IncompleteAmount, PriceAnnotation};

        // Buy: 1.763 STOCK {{300.00 USD}} → booking derives
        // per_unit = 300.00 / 1.763 = ~170.16449... at 26-digit scale.
        let buy = Transaction::new(date(2016, 1, 1), "Buy")
            .with_synthesized_posting(
                Posting::new("Assets:Brokerage", Amount::new(dec!(1.763), "STOCK")).with_cost(
                    CostSpec {
                        number: Some(rustledger_core::CostNumber::Total {
                            value: dec!(300.00),
                        }),
                        currency: Some(Currency::from("USD")),
                        date: None,
                        label: None,
                        merge: false,
                    },
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-300.00), "USD"),
            ));

        // Sell: -1.763 STOCK {} @ 191.00 USD — empty cost spec; booking
        // lot-matches against the previous buy, filling the high-scale
        // derived per_unit. Income is missing, must be interpolated.
        let sell = Transaction::new(date(2016, 2, 12), "Sell")
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(336.73), "USD"),
            ))
            .with_synthesized_posting(
                Posting::new("Assets:Brokerage", Amount::new(dec!(-1.763), "STOCK"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(191.00), "USD"))),
            )
            .with_synthesized_posting(Posting::auto("Income:Capital-Gains"));

        let mut engine = BookingEngine::new();
        engine.apply(&buy).expect("fixture fits in Decimal");

        // book_and_interpolate handles the empty `{}` lot match AND
        // runs interpolation on the booked transaction. The Income
        // residual must end up at USD's 2dp scale — pre-fix this
        // inherited the lot's derived 26-digit per_unit scale.
        let result = engine
            .book_and_interpolate(&sell)
            .expect("booking+interpolation should succeed");

        let income = &result.transaction.postings[2];
        let amount = get_amount(income).expect("Income should have an amount after interpolation");

        assert_eq!(amount.currency.as_str(), "USD");
        assert!(
            amount.number.scale() <= 2,
            "residual scale must be ≤ 2 (USD's tracked precision), \
             not inherited from the lot's high-scale derived per_unit. \
             Got scale={} number={}",
            amount.number.scale(),
            amount.number
        );

        // Use `_ = Cost::new` to keep the import live without an
        // unrelated unused-import warning if the test grows.
        let _ = Cost::new(dec!(1), "USD");
        let _: Option<IncompleteAmount> = None;
    }

    /// UNASSIGNED missing posting (no currency context) instead of a
    /// currency-known one. bean-check rejects this because the
    /// unassigned could absorb residuals across all currencies including
    /// the cost-unknown's; the rejection is conservative-by-design.
    /// Pins the empirically-verified bean-check parity (#1026 review).
    #[test]
    fn test_interpolate_empty_cost_spec_with_unassigned_in_different_currency_errors() {
        use rustledger_core::CostSpec;

        let txn = Transaction::new(date(2022, 1, 12), "Sale + unassigned absorber")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-10), "HOOL"))
                    .with_cost(CostSpec::empty())
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(150),
                        "USD",
                    ))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(1500), "USD")))
            .with_synthesized_posting(Posting::new("Expenses:Fee", Amount::new(dec!(5), "EUR")))
            .with_synthesized_posting(Posting::auto("Income:Misc"));

        let result = interpolate(&txn);
        assert!(
            matches!(result, Err(InterpolationError::MultipleMissing { .. })),
            "cost-unknown + unassigned-missing must error even when in different \
             currencies (bean-check parity); got {result:?}"
        );
    }

    // ---- #1309 cluster 2: residual / price arithmetic ----------------
    // Exact-value assertions on the residual math so the surviving
    // mutants (cost/price `*`, residual `+=`, the multi-currency split
    // guard and index math) are killed.

    #[test]
    fn interpolate_unit_price_is_units_times_price() {
        // 10 STK @ 3 USD → the elided cash leg is -30 USD.
        let txn = Transaction::new(date(2024, 1, 1), "Buy")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "STK")).with_price(
                    rustledger_core::PriceAnnotation::unit(Amount::new(dec!(3), "USD")),
                ),
            )
            .with_synthesized_posting(Posting::auto("Assets:Cash"));
        let r = interpolate(&txn).expect("interpolation should succeed");
        let cash = get_amount(&r.transaction.postings[1]).expect("filled");
        assert_eq!(cash.currency, "USD");
        assert_eq!(cash.number, dec!(-30)); // kills `abs * price` and `* signum -> +`
    }

    #[test]
    fn interpolate_total_price_is_total() {
        // 10 STK @@ 30 USD → elided cash -30 USD.
        let txn = Transaction::new(date(2024, 1, 1), "Buy")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(10), "STK")).with_price(
                    rustledger_core::PriceAnnotation::total(Amount::new(dec!(30), "USD")),
                ),
            )
            .with_synthesized_posting(Posting::auto("Assets:Cash"));
        let r = interpolate(&txn).expect("interpolation should succeed");
        let cash = get_amount(&r.transaction.postings[1]).expect("filled");
        assert_eq!(cash.number, dec!(-30)); // kills total-price `* signum -> +`
        assert_eq!(cash.currency, "USD"); // right magnitude in the right currency
    }

    #[test]
    fn interpolate_three_posting_residual_sum() {
        // 100 USD + 25 USD + elided → cash -125 USD.
        let txn = Transaction::new(date(2024, 1, 1), "Split")
            .with_synthesized_posting(Posting::new("Expenses:A", Amount::new(dec!(100), "USD")))
            .with_synthesized_posting(Posting::new("Expenses:B", Amount::new(dec!(25), "USD")))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));
        let r = interpolate(&txn).expect("interpolation should succeed");
        let cash = get_amount(&r.transaction.postings[2]).expect("filled");
        assert_eq!(cash.number, dec!(-125)); // kills residual `+= -> -=`/`*=`
    }

    #[test]
    fn interpolate_single_elided_splits_two_currencies() {
        // One auto posting absorbs two currency residuals → two filled
        // postings (-100 USD, -50 EUR). Exercises the multi-currency
        // split path's guard and `len() - 1` index push.
        let txn = Transaction::new(date(2024, 1, 1), "FX")
            .with_synthesized_posting(Posting::new("Assets:USD", Amount::new(dec!(100), "USD")))
            .with_synthesized_posting(Posting::new("Assets:EUR", Amount::new(dec!(50), "EUR")))
            .with_synthesized_posting(Posting::auto("Equity:Balance"));
        let r = interpolate(&txn).expect("interpolation should succeed");
        let filled: Vec<Amount> = r
            .filled_indices
            .iter()
            .map(|&i| {
                get_amount(&r.transaction.postings[i])
                    .expect("filled")
                    .clone()
            })
            .collect();
        assert_eq!(filled.len(), 2, "one elided posting should split into two");
        assert!(
            filled
                .iter()
                .any(|a| a.currency == "USD" && a.number == dec!(-100))
        );
        assert!(
            filled
                .iter()
                .any(|a| a.currency == "EUR" && a.number == dec!(-50))
        );
    }

    #[test]
    fn interpolate_post_fill_residual_returns_to_zero() {
        // After filling the elided leg, the tracked residual must return
        // to zero (kills the post-fill `residual += interpolated` mutants:
        // `-=` → 2R, `*=` → R·interpolated).
        let txn = Transaction::new(date(2024, 1, 1), "Split")
            .with_synthesized_posting(Posting::new("Expenses:A", Amount::new(dec!(100), "USD")))
            .with_synthesized_posting(Posting::new("Expenses:B", Amount::new(dec!(25), "USD")))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));
        let r = interpolate(&txn).expect("interpolation should succeed");
        assert_eq!(
            r.residuals.get("USD").copied(),
            Some(dec!(0)),
            "residual must be exactly zero after the elided leg is filled"
        );
    }

    #[test]
    fn interpolate_quantizes_subcent_residual_to_tolerance() {
        // Explicit USD legs net to zero; a 0.001 USD per-unit price
        // contribution leaves a sub-cent residual.
        //
        // This test used to assert the opposite — that the -0.001 fill kept
        // full precision — on the reasoning that rounding it to 0.00 "would
        // silently leave the txn unbalanced". That premise was wrong under
        // beancount's tolerance model, and asserting it pinned a divergence:
        // the two `1.00 USD` legs give USD a tolerance of 0.005, and a 0.001
        // leftover is comfortably inside it. Beancount 3.2.3 on the same
        // ledger fills `Assets:Cash` with `-0.00 USD` and reports 0 errors.
        //
        // We agree with beancount on both halves: the fill is 0.00 rather
        // than -0.001, and the posting SURVIVES. Only a fill whose residual
        // was already zero is pruned; this one merely quantized to zero, so
        // it is kept, exactly as beancount keeps its `-0.00 USD`.
        let txn = Transaction::new(date(2024, 1, 1), "subcent")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(1.00), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-1.00), "USD")))
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(1), "STK")).with_price(
                    rustledger_core::PriceAnnotation::unit(Amount::new(dec!(0.001), "USD")),
                ),
            )
            .with_synthesized_posting(Posting::auto("Assets:Cash"));
        let r = interpolate(&txn).expect("interpolation should succeed");

        let usd_fill = r
            .filled_indices
            .iter()
            .filter_map(|&i| get_amount(&r.transaction.postings[i]))
            .find(|a| a.currency == "USD")
            .expect("a USD fill, quantized to zero but kept");
        assert_eq!(
            usd_fill.number,
            dec!(0),
            "quantized to zero rather than keeping -0.001"
        );

        let residual = r.residuals.get("USD").copied().unwrap_or(Decimal::ZERO);
        assert_eq!(residual, dec!(0.001), "the un-absorbed sub-cent remainder");

        // The point of the whole rule: whatever is left over is inside the
        // tolerance the balance validator will measure it against.
        let policy = crate::TolerancePolicy::default();
        let tolerance = crate::transaction_tolerances(&txn, &policy.options())
            .get(&Currency::from("USD"))
            .copied()
            .expect("USD has a tolerance");
        assert_eq!(tolerance, dec!(0.005));
        assert!(
            residual.abs() <= tolerance,
            "rounding must never push the residual past the tolerance: \
             {residual} vs {tolerance}"
        );
    }

    #[test]
    fn interpolate_currency_only_fill_zeroes_residual() {
        // A CurrencyOnly elided leg (`Assets:Cash USD`, number missing)
        // is filled via the known-currency path; the post-fill residual
        // must return to zero (kills that path's `residual += interpolated`).
        let txn = Transaction::new(date(2024, 1, 1), "currency-only")
            .with_synthesized_posting(Posting::new("Expenses:X", Amount::new(dec!(100), "USD")))
            .with_synthesized_posting(Posting::with_incomplete(
                "Assets:Cash",
                IncompleteAmount::CurrencyOnly("USD".into()),
            ));
        let r = interpolate(&txn).expect("interpolation should succeed");
        let cash = get_amount(&r.transaction.postings[1]).expect("filled");
        assert_eq!(cash.number, dec!(-100));
        assert_eq!(r.residuals.get("USD").copied(), Some(dec!(0)));
    }

    /// A transaction whose only posting is elided has nothing for it to
    /// absorb: no residual and no currency anywhere. Beancount 3.2.3 accepts
    /// it and drops the posting (`load_file` gives the transaction with
    /// `postings=[]`), as it drops any elided posting filled from an empty
    /// residual; rledger refused it with "cannot infer currency".
    #[test]
    fn test_interpolate_lone_elided_posting_is_dropped() {
        let txn = Transaction::new(date(2024, 1, 2), "x")
            .with_synthesized_posting(Posting::auto("Assets:A"));
        let r = interpolate(&txn).expect("beancount accepts a lone elided posting");
        assert!(r.transaction.postings.is_empty(), "{:?}", r.transaction);
        assert!(r.filled_indices.is_empty());
    }

    /// Two elided postings with no currency between them stay refused:
    /// beancount refuses them too ("You may not have more than one
    /// auto-posting per currency"). Only the lone posting is dropped.
    #[test]
    fn test_interpolate_two_elided_postings_without_currency_are_refused() {
        let txn = Transaction::new(date(2024, 1, 2), "x")
            .with_synthesized_posting(Posting::auto("Assets:A"))
            .with_synthesized_posting(Posting::auto("Assets:B"));
        match interpolate(&txn) {
            Err(InterpolationError::CannotInferCurrency { account }) => {
                assert_eq!(account.as_str(), "Assets:A");
            }
            other => panic!("expected CannotInferCurrency, got {other:?}"),
        }
    }

    #[test]
    fn interpolate_number_only_with_a_price_is_refused() {
        // A NumberOnly leg (`-100`, currency missing) carrying `@ 1 USD`.
        //
        // This used to assert that the leg contributed `-100` to the USD
        // residual, treating the PRICE currency as the units currency. It is
        // not: `-100 @ 1 USD` is minus one hundred of something, and nothing
        // in the transaction says what. Python beancount refuses the same
        // input with "Could not resolve units currency" (#1920).
        //
        // The unit multiplier of 1 is what made the old behavior look
        // harmless here; at any other price the residual was wrong as well.
        let txn = Transaction::new(date(2024, 1, 1), "number-only")
            .with_synthesized_posting(Posting::new("Expenses:X", Amount::new(dec!(100), "USD")))
            .with_synthesized_posting(
                Posting::with_incomplete("Assets:Cash", IncompleteAmount::NumberOnly(dec!(-100)))
                    .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                        dec!(1),
                        "USD",
                    ))),
            );
        match interpolate(&txn) {
            Err(InterpolationError::CannotInferCurrency { account }) => {
                assert_eq!(account.as_str(), "Assets:Cash");
            }
            other => panic!("expected CannotInferCurrency, got {other:?}"),
        }
    }

    // ---- #1911: solving a missing units NUMBER when the units CURRENCY is
    // known but a cost or price redenominates the posting's weight ----

    /// `Assets:A  HOOL {300.00 USD}` — units currency written, number elided.
    fn units_currency_only(account: &str, currency: &str) -> Posting {
        Posting {
            units: Some(IncompleteAmount::CurrencyOnly(currency.into())),
            ..Posting::auto(account)
        }
    }

    fn per_unit_cost(value: Decimal, currency: &str) -> CostSpec {
        CostSpec::empty()
            .with_number(CostNumber::PerUnit { value })
            .with_currency(currency)
    }

    /// The `IncompleteInputs.UnitsMissingNumberWithCost` vector: the number is
    /// `residual / cost_per_unit`, written in the UNITS currency.
    #[test]
    fn interpolates_units_number_from_per_unit_cost() {
        let txn = Transaction::new(date(2010, 5, 28), "Buy")
            .with_synthesized_posting(
                units_currency_only("Assets:Account1", "HOOL")
                    .with_cost(per_unit_cost(dec!(300.00), "USD")),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Account2",
                Amount::new(dec!(-600.00), "USD"),
            ));

        let result = interpolate(&txn).expect("solvable: 600.00 / 300.00");

        assert_eq!(result.filled_indices, vec![0]);
        let filled = get_amount(&result.transaction.postings[0]).expect("filled");
        assert_eq!(filled.number, dec!(2), "600.00 / 300.00");
        assert_eq!(
            filled.currency, "HOOL",
            "denominated in the posting's own commodity, NOT the cost currency"
        );
        assert_eq!(
            result.residuals.get("USD").copied(),
            Some(Decimal::ZERO),
            "the solved units must weigh 600.00 USD and cancel the cash leg"
        );
    }

    /// The inverse must actually invert the canonical forward weight function.
    /// This is the drift guard: if `cost_number_weight` changes how a per-unit
    /// cost weighs, solving by division silently stops agreeing with it, and
    /// nothing else in the suite would notice.
    #[test]
    fn solved_units_reproduce_the_canonical_cost_weight() {
        for (per_unit, cash) in [
            (dec!(300.00), dec!(-600.00)),
            (dec!(1.25), dec!(-100.00)),
            // Negative cash: solved to negative units.
            (dec!(300.00), dec!(600.00)),
        ] {
            let txn = Transaction::new(date(2010, 5, 28), "Buy")
                .with_synthesized_posting(
                    units_currency_only("Assets:Stock", "HOOL")
                        .with_cost(per_unit_cost(per_unit, "USD")),
                )
                .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(cash, "USD")));

            let result = interpolate(&txn).expect("solvable");
            let solved = get_amount(&result.transaction.postings[0]).expect("filled");
            let cost = result.transaction.postings[0]
                .cost
                .as_ref()
                .and_then(|c| c.number.as_ref())
                .expect("cost number");

            let weight = crate::cost_number_weight(solved.number, cost).expect("in range");
            assert_eq!(
                weight, -cash,
                "canonical weight of the solved units must cancel the cash leg \
                 (per_unit={per_unit}, cash={cash})"
            );
        }
    }

    /// A per-unit PRICE scales the weight the same way a per-unit cost does,
    /// so the same inversion applies.
    #[test]
    fn interpolates_units_number_from_per_unit_price() {
        let txn = Transaction::new(date(2010, 5, 28), "Buy")
            .with_synthesized_posting(units_currency_only("Assets:Account1", "HOOL").with_price(
                rustledger_core::PriceAnnotation::unit(Amount::new(dec!(300.00), "USD")),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Account2",
                Amount::new(dec!(-600.00), "USD"),
            ));

        let result = interpolate(&txn).expect("solvable: 600.00 / 300.00");
        let filled = get_amount(&result.transaction.postings[0]).expect("filled");
        assert_eq!(filled.number, dec!(2));
        assert_eq!(filled.currency, "HOOL");
        assert_eq!(result.residuals.get("USD").copied(), Some(Decimal::ZERO));
    }

    /// The quotient is quantized against the UNITS currency's observed scale,
    /// not the cost currency's — the currency it is actually written in.
    ///
    /// Only the VALUE is asserted. Python beancount stores a scale here (`2.00`
    /// where it stores a bare `2` without the extra HOOL posting) because it
    /// quantizes at booking time; rledger stores the value and pads at render
    /// via `DisplayContext`, so `rledger` also SHOWS `2.00` while holding `2`.
    /// That is the presentation-versus-value split of ADR-0008 and #1909, not a
    /// divergence: `2 == 2.00` as a quantity.
    #[test]
    fn solved_units_quantize_to_the_units_currency_scale() {
        let txn = Transaction::new(date(2010, 5, 28), "Buy")
            .with_synthesized_posting(
                units_currency_only("Assets:Account1", "HOOL")
                    .with_cost(per_unit_cost(dec!(300.00), "USD")),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Account2",
                Amount::new(dec!(-600.00), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Assets:Other",
                Amount::new(dec!(5.00), "HOOL"),
            ));

        let result = interpolate(&txn).expect("solvable");
        let filled = get_amount(&result.transaction.postings[0]).expect("filled");
        assert_eq!(filled.number, dec!(2), "600.00 / 300.00, written in HOOL");
        assert_eq!(filled.currency, "HOOL");
        assert_eq!(
            result.residuals.get("USD").copied(),
            Some(Decimal::ZERO),
            "USD still cancels"
        );
        assert_eq!(
            result.residuals.get("HOOL").copied(),
            Some(dec!(5.00)),
            "the cost-carrying posting must NOT absorb the HOOL residual: it \
             weighs in USD only. Before #1911 it solved to -5.00 HOOL here — \
             a lot with the wrong sign AND magnitude."
        );
    }

    /// A cost-carrying posting weighs in the cost currency, so a residual in
    /// its own units currency is none of its business. Previously this filled
    /// `-10.00 HOOL {300.00 USD}`, fabricating a 3000 USD lot from thin air.
    #[test]
    fn cost_posting_does_not_absorb_its_units_currency_residual() {
        let txn = Transaction::new(date(2010, 5, 28), "Buy")
            .with_synthesized_posting(Posting::new(
                "Assets:Account1",
                Amount::new(dec!(10.00), "HOOL"),
            ))
            .with_synthesized_posting(
                units_currency_only("Assets:Account2", "HOOL")
                    .with_cost(per_unit_cost(dec!(300.00), "USD")),
            );

        let result = interpolate(&txn).expect("solves to zero, then fails to balance later");
        assert_eq!(
            result.transaction.postings.len(),
            1,
            "no USD residual to solve from, so the posting solves to zero units \
             and is pruned by the zero-prune step — beancount drops it too"
        );
        assert_eq!(
            result.residuals.get("HOOL").copied(),
            Some(dec!(10.00)),
            "the 10.00 HOOL imbalance survives to be reported"
        );
    }

    /// Every shape whose weight does not vary with the units number must be
    /// REFUSED, never silently left unfilled: `validate_transaction_balance`
    /// skips a transaction containing an unfilled posting, so a silent skip
    /// would accept an unbalanced transaction outright.
    #[test]
    fn refuses_units_whose_weight_does_not_vary_with_them() {
        let cash = Posting::new("Assets:Cash", Amount::new(dec!(-600.00), "USD"));

        let total_cost = CostSpec::empty()
            .with_number(CostNumber::Total {
                value: dec!(600.00),
            })
            .with_currency("USD");
        let zero_cost = per_unit_cost(dec!(0.00), "USD");
        let compound = CostSpec::empty()
            .with_number(CostNumber::Compound {
                per_unit: dec!(300.00),
                total: dec!(5.00),
            })
            .with_currency("USD");
        let empty_spec = CostSpec::empty().with_currency("USD");

        let cases: Vec<(&str, Posting)> = vec![
            (
                "total cost",
                units_currency_only("Assets:S", "HOOL").with_cost(total_cost),
            ),
            (
                "zero per-unit cost",
                units_currency_only("Assets:S", "HOOL").with_cost(zero_cost),
            ),
            (
                "compound cost",
                units_currency_only("Assets:S", "HOOL").with_cost(compound),
            ),
            (
                "empty cost spec",
                units_currency_only("Assets:S", "HOOL").with_cost(empty_spec),
            ),
            (
                "total price",
                units_currency_only("Assets:S", "HOOL").with_price(
                    rustledger_core::PriceAnnotation::total(Amount::new(dec!(600.00), "USD")),
                ),
            ),
            (
                "zero per-unit price",
                units_currency_only("Assets:S", "HOOL").with_price(
                    rustledger_core::PriceAnnotation::unit(Amount::new(dec!(0.00), "USD")),
                ),
            ),
            (
                "cost spec but no units currency at all",
                Posting::auto("Assets:S").with_cost(per_unit_cost(dec!(300.00), "USD")),
            ),
        ];

        for (label, posting) in cases {
            let txn = Transaction::new(date(2010, 5, 28), "Buy")
                .with_synthesized_posting(posting)
                .with_synthesized_posting(cash.clone());

            match interpolate(&txn) {
                Err(InterpolationError::UnsolvableUnits { account, reason }) => {
                    assert_eq!(account.as_str(), "Assets:S", "{label}");
                    assert!(!reason.is_empty(), "{label}: reason must explain why");
                }
                Err(other) => panic!("{label}: expected UnsolvableUnits, got {other}"),
                Ok(result) => panic!(
                    "{label}: expected a refusal, but interpolation returned {:?}. \
                     An unfilled posting that does NOT error is silently accepted \
                     by validate_transaction_balance.",
                    result
                        .transaction
                        .postings
                        .iter()
                        .map(|p| p.units.clone())
                        .collect::<Vec<_>>()
                ),
            }
        }
    }

    /// Two solvable unknowns landing in the SAME weight currency stay ambiguous.
    /// The cost posting is counted against USD (where its weight lands), not
    /// HOOL, so it collides with the plain elided USD posting exactly as
    /// beancount's `InterpolationError` does.
    #[test]
    fn two_unknowns_in_the_same_weight_currency_are_ambiguous() {
        let txn = Transaction::new(date(2010, 5, 28), "Buy")
            .with_synthesized_posting(
                units_currency_only("Assets:Stock", "HOOL")
                    .with_cost(per_unit_cost(dec!(300.00), "USD")),
            )
            .with_synthesized_posting(units_currency_only("Assets:Cash", "USD"))
            .with_synthesized_posting(Posting::new(
                "Assets:Other",
                Amount::new(dec!(-600.00), "USD"),
            ));

        match interpolate(&txn) {
            Err(InterpolationError::MultipleMissing { currency, count }) => {
                assert_eq!(
                    currency,
                    Currency::from("USD"),
                    "counted where the weights land"
                );
                assert_eq!(count, 2);
            }
            other => panic!("expected MultipleMissing in USD, got {other:?}"),
        }
    }

    // ---- #1914: the canonical grouping the E3002 validator enforces ----

    /// The grouping is not eyeballable from the posting: a per-unit cost
    /// redenominates the weight, so `HOOL {300.00 USD}` is an unknown in USD.
    #[test]
    fn elided_groups_use_the_weight_currency_not_the_units_currency() {
        let txn = Transaction::new(date(2010, 5, 28), "Buy")
            .with_synthesized_posting(
                units_currency_only("Assets:Stock", "HOOL")
                    .with_cost(per_unit_cost(dec!(300.00), "USD")),
            )
            .with_synthesized_posting(units_currency_only("Assets:Euro", "EUR"))
            .with_synthesized_posting(Posting::new("Assets:C", Amount::new(dec!(-600.00), "USD")))
            .with_synthesized_posting(Posting::new("Assets:D", Amount::new(dec!(-50.00), "EUR")));

        let groups = elided_unknown_groups(&txn);
        assert_eq!(
            groups,
            vec![
                (0, UnknownGroup::Currency("USD".into())),
                (1, UnknownGroup::Currency("EUR".into())),
            ],
            "the cost posting belongs to USD (where its weight lands), not HOOL"
        );
    }

    /// A fully-elided posting cannot be placed until the residuals are known.
    /// A `NumberOnly` posting with a currency in reach is not an unknown at all.
    #[test]
    fn elided_groups_classify_bare_and_number_only_postings() {
        let mut number_only = Posting::auto("Assets:WithCost");
        number_only.units = Some(IncompleteAmount::NumberOnly(dec!(10)));
        let number_only = number_only.with_cost(per_unit_cost(dec!(300.00), "USD"));

        let mut naked_number = Posting::auto("Assets:Naked");
        naked_number.units = Some(IncompleteAmount::NumberOnly(dec!(10)));

        let txn = Transaction::new(date(2010, 5, 28), "Mixed")
            .with_synthesized_posting(Posting::auto("Assets:Bare"))
            .with_synthesized_posting(number_only)
            .with_synthesized_posting(naked_number)
            .with_synthesized_posting(Posting::new("Assets:C", Amount::new(dec!(-600.00), "USD")));

        let groups = elided_unknown_groups(&txn);
        assert_eq!(
            groups,
            vec![(0, UnknownGroup::Unassigned)],
            "only the fully-bare posting is an unknown. Index 1 and index 2 are \
             NumberOnly: their number is written, so once a currency is read off \
             the balance they contribute a KNOWN weight rather than competing for \
             a residual (#1920). Index 3 is complete."
        );
    }

    /// Drift guard. If this grouping ever disagrees with the one `interpolate`
    /// actually solves by, the E3002 validator starts rejecting transactions
    /// the solver would have handled — which is exactly bug #1914. Two unknowns
    /// the grouping calls same-currency MUST make `interpolate` say so too, and
    /// two it calls disjoint MUST interpolate cleanly.
    #[test]
    fn elided_groups_agree_with_what_interpolate_solves() {
        let same = Transaction::new(date(2010, 5, 28), "Same group")
            .with_synthesized_posting(
                units_currency_only("Assets:Stock", "HOOL")
                    .with_cost(per_unit_cost(dec!(300.00), "USD")),
            )
            .with_synthesized_posting(units_currency_only("Assets:Cash", "USD"))
            .with_synthesized_posting(Posting::new("Assets:C", Amount::new(dec!(-600.00), "USD")));

        let groups = elided_unknown_groups(&same);
        let usd = UnknownGroup::Currency("USD".into());
        assert_eq!(
            groups.iter().filter(|(_, g)| *g == usd).count(),
            2,
            "grouping must see both unknowns in USD"
        );
        match interpolate(&same) {
            Err(InterpolationError::MultipleMissing { currency, count }) => {
                assert_eq!(
                    currency,
                    Currency::from("USD"),
                    "same currency the grouping named"
                );
                assert_eq!(count, 2);
            }
            other => panic!("grouping says ambiguous in USD; interpolate says {other:?}"),
        }

        let disjoint = Transaction::new(date(2010, 5, 28), "Disjoint groups")
            .with_synthesized_posting(
                units_currency_only("Assets:Stock", "HOOL")
                    .with_cost(per_unit_cost(dec!(300.00), "USD")),
            )
            .with_synthesized_posting(units_currency_only("Assets:Euro", "EUR"))
            .with_synthesized_posting(Posting::new("Assets:C", Amount::new(dec!(-600.00), "USD")))
            .with_synthesized_posting(Posting::new("Assets:D", Amount::new(dec!(-50.00), "EUR")));

        let groups = elided_unknown_groups(&disjoint);
        let mut seen: Vec<_> = groups.iter().map(|(_, g)| g.clone()).collect();
        seen.dedup();
        assert_eq!(seen.len(), 2, "grouping must see two distinct groups");
        let result = interpolate(&disjoint).expect("disjoint groups interpolate cleanly");
        assert_eq!(
            get_amount(&result.transaction.postings[0]).map(|a| a.number),
            Some(dec!(2)),
            "600.00 / 300.00"
        );
        assert_eq!(
            get_amount(&result.transaction.postings[1]).map(|a| a.number),
            Some(dec!(50.00))
        );
    }

    // ---- #1915: a bare price sigil (`@` / `@@`) is a request to COMPUTE the
    // price, not an absent price ----

    fn bare_unit_price(account: &str, number: Decimal, currency: &str) -> Posting {
        Posting::new(account, Amount::new(number, currency))
            .with_price(rustledger_core::PriceAnnotation::unit_empty())
    }

    fn solved_price(posting: &Posting) -> Option<(Decimal, Currency, rustledger_core::PriceKind)> {
        let price = posting.price.as_deref()?;
        let amount = price
            .amount
            .as_ref()
            .and_then(IncompleteAmount::as_amount)?;
        Some((amount.number, amount.currency.clone(), price.kind))
    }

    /// `100.00 USD @` against `-50.00 EUR` has exactly one answer: 0.5 EUR.
    #[test]
    fn solves_a_bare_unit_price_from_the_residual() {
        let txn = Transaction::new(date(2010, 5, 28), "Convert")
            .with_synthesized_posting(bare_unit_price("Assets:A", dec!(100.00), "USD"))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-50.00), "EUR")));

        let result = interpolate(&txn).expect("solvable");
        let (number, currency, kind) =
            solved_price(&result.transaction.postings[0]).expect("price filled");
        assert_eq!(number, dec!(0.5));
        assert_eq!(currency, Currency::from("EUR"));
        assert_eq!(
            kind,
            rustledger_core::PriceKind::Unit,
            "stays a per-unit `@`"
        );
        assert_eq!(
            result.residuals.get("EUR").copied(),
            Some(Decimal::ZERO),
            "the solved price must make the transaction balance"
        );
    }

    /// A `@@` sigil is answered with a TOTAL, and stays a `@@`. Python
    /// beancount normalizes this to a per-unit price; keeping the form the
    /// author chose is the ADR-0008 position, and the weight is identical.
    #[test]
    fn solves_a_bare_total_price_and_keeps_the_total_form() {
        let txn = Transaction::new(date(2010, 5, 28), "Convert")
            .with_synthesized_posting(
                Posting::new("Assets:A", Amount::new(dec!(100.00), "USD"))
                    .with_price(rustledger_core::PriceAnnotation::total_empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-50.00), "EUR")));

        let result = interpolate(&txn).expect("solvable");
        let (number, currency, kind) =
            solved_price(&result.transaction.postings[0]).expect("price filled");
        assert_eq!(number, dec!(50.00), "the TOTAL, not the 0.5 per-unit rate");
        assert_eq!(currency, Currency::from("EUR"));
        assert_eq!(kind, rustledger_core::PriceKind::Total);
        assert_eq!(result.residuals.get("EUR").copied(), Some(Decimal::ZERO));
    }

    /// The sign convention, which is where Python beancount goes wrong. It
    /// solves the MAGNITUDE (`|residual| / |units|`), so on
    /// `IncompleteInputs.PriceMissing` it fills `@1.2 CAD` against a POSITIVE
    /// `120.00 CAD` and then reports the 240 CAD imbalance it just created.
    /// The value that balances is -1.2, and a negative price is not a price,
    /// so refuse and say so.
    #[test]
    fn refuses_a_bare_price_that_would_have_to_be_negative() {
        let txn = Transaction::new(date(2010, 5, 28), "PriceMissing vector")
            .with_synthesized_posting(bare_unit_price("Assets:Account1", dec!(100.00), "USD"))
            .with_synthesized_posting(Posting::new(
                "Assets:Account2",
                Amount::new(dec!(120.00), "CAD"),
            ));

        match interpolate(&txn) {
            Err(InterpolationError::NegativeInferredPrice {
                account,
                currency,
                price,
            }) => {
                assert_eq!(account.as_str(), "Assets:Account1");
                assert_eq!(currency, Currency::from("CAD"));
                assert_eq!(price, dec!(-1.2));
            }
            other => panic!("expected NegativeInferredPrice, got {other:?}"),
        }
    }

    /// The sigil competes for a residual, so it is an unknown for the
    /// one-per-currency-group rule — the whole point of #1915.
    #[test]
    fn a_bare_price_counts_as_an_unknown_in_its_group() {
        let mut elided = Posting::auto("Assets:Cash");
        elided.units = Some(IncompleteAmount::CurrencyOnly("USD".into()));

        let txn = Transaction::new(date(2010, 5, 28), "Two unknowns in USD")
            .with_synthesized_posting(bare_unit_price("Assets:A", dec!(100.00), "USD"))
            .with_synthesized_posting(elided);

        match interpolate(&txn) {
            Err(InterpolationError::MultipleMissing { currency, count }) => {
                assert_eq!(currency, Currency::from("USD"));
                assert_eq!(count, 2, "the elided posting AND the bare price");
            }
            other => panic!("expected MultipleMissing in USD, got {other:?}"),
        }
    }

    /// The group is the other postings' WEIGHT currency, not their units
    /// currency: `? CAD @ 1.2 USD` weighs in USD, so a bare sigil facing it
    /// resolves in USD and collides there. Reading CAD off the units would put
    /// the two unknowns in different groups and hide the ambiguity — which is
    /// exactly what an earlier draft of this fix did.
    #[test]
    fn a_bare_price_resolves_against_weight_currencies_not_units_currencies() {
        let mut priced_elided = Posting::auto("Assets:Account2");
        priced_elided.units = Some(IncompleteAmount::CurrencyOnly("CAD".into()));
        let priced_elided = priced_elided.with_price(rustledger_core::PriceAnnotation::unit(
            Amount::new(dec!(1.2), "USD"),
        ));

        let txn = Transaction::new(date(2010, 5, 28), "UnitsMissingNumberWithPrice vector")
            .with_synthesized_posting(priced_elided)
            .with_synthesized_posting(bare_unit_price("Assets:Account1", dec!(100.00), "USD"));

        match interpolate(&txn) {
            Err(InterpolationError::MultipleMissing { currency, count }) => {
                assert_eq!(currency, Currency::from("USD"), "not CAD");
                assert_eq!(count, 2);
            }
            other => panic!("expected MultipleMissing in USD, got {other:?}"),
        }
    }

    /// A price to compute beside a cost is refused, as beancount refuses it
    /// ("Cannot infer price for postings with units held at cost"): the cost
    /// decides the weight, so the balance cannot give the price. It was
    /// inert (#1919).
    #[test]
    fn refuses_a_bare_price_beside_a_cost() {
        let txn = Transaction::new(date(2010, 5, 28), "Buy with a bare price")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(2), "HOOL"))
                    .with_cost(per_unit_cost(dec!(300.00), "USD"))
                    .with_price(rustledger_core::PriceAnnotation::unit_empty()),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-600.00), "USD"),
            ));

        match interpolate(&txn) {
            Err(InterpolationError::PriceBesideCost { account }) => {
                assert_eq!(account.as_str(), "Assets:Stock");
            }
            other => panic!("expected PriceBesideCost, got {other:?}"),
        }
        // A price NUMBER beside a cost is data, not a request (#3047).
        let numbered = Transaction::new(date(2010, 5, 28), "Buy with a price number")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(2), "HOOL"))
                    .with_cost(per_unit_cost(dec!(300.00), "USD"))
                    .with_price(rustledger_core::PriceAnnotation {
                        kind: rustledger_core::PriceKind::Unit,
                        amount: Some(IncompleteAmount::NumberOnly(dec!(310))),
                    }),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-600.00), "USD"),
            ));
        assert!(interpolate(&numbered).is_ok());
    }

    /// Both the units number and the price missing is two unknowns on one
    /// posting; one residual cannot determine both.
    #[test]
    fn refuses_a_bare_price_on_a_units_missing_posting() {
        let mut both_missing = Posting::auto("Assets:A");
        both_missing.units = Some(IncompleteAmount::CurrencyOnly("USD".into()));
        let both_missing = both_missing.with_price(rustledger_core::PriceAnnotation::unit_empty());

        let txn = Transaction::new(date(2010, 5, 28), "Two unknowns, one posting")
            .with_synthesized_posting(both_missing)
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-100.00), "USD")));

        match interpolate(&txn) {
            Err(InterpolationError::UnsolvableUnits { account, .. }) => {
                assert_eq!(account.as_str(), "Assets:A");
            }
            other => panic!("expected UnsolvableUnits, got {other:?}"),
        }
    }

    /// `@ USD` — the form beancount's own parser docs call "recommended" —
    /// states the answer's currency and leaves only the number to compute. The
    /// declared currency must WIN over inference: `100.00 USD @ CAD` against
    /// `-50.00 EUR` must not be written back as `@ 0.50 EUR`, substituting a
    /// currency the author never wrote.
    #[test]
    fn a_declared_price_currency_is_not_overridden_by_inference() {
        let declared = |currency: &str| {
            Posting::new("Assets:A", Amount::new(dec!(100.00), "USD")).with_price(
                rustledger_core::PriceAnnotation {
                    kind: rustledger_core::PriceKind::Unit,
                    amount: Some(IncompleteAmount::CurrencyOnly(currency.into())),
                },
            )
        };

        // Declared currency agrees with the residual: solve the number in it.
        let agrees = Transaction::new(date(2010, 5, 28), "Declared EUR")
            .with_synthesized_posting(declared("EUR"))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-50.00), "EUR")));
        let result = interpolate(&agrees).expect("solvable");
        let (number, currency, _) =
            solved_price(&result.transaction.postings[0]).expect("price filled");
        assert_eq!(number, dec!(0.5));
        assert_eq!(currency, Currency::from("EUR"));

        // Declared currency has nothing to cancel. The arithmetic would give
        // `@ 0 CAD`; writing that would put a rate in the ledger that the author
        // never chose and the balance never implied, so leave it unanswered and
        // let the balance validator report the currency that actually fails.
        let conflicts = Transaction::new(date(2010, 5, 28), "Declared CAD")
            .with_synthesized_posting(declared("CAD"))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-50.00), "EUR")));
        let result = interpolate(&conflicts).expect("no interpolation error");
        assert!(
            solved_price(&result.transaction.postings[0]).is_none(),
            "must not invent a rate in a currency the balance says nothing about"
        );
        assert_eq!(
            result.residuals.get("EUR").copied(),
            Some(dec!(-50.00)),
            "the real imbalance survives to be reported"
        );
    }

    /// The fallback candidate list must use each posting's WEIGHT currency,
    /// which for a cost-bearing posting is the COST currency. `HOOL {300.00
    /// USD}` offers USD, never HOOL.
    ///
    /// Reading the commodity off its units instead put this sigil in a HOOL
    /// group and the cost posting in a USD one, so two unknowns that genuinely
    /// compete looked disjoint and the transaction was reported as a bare
    /// imbalance rather than as over-constrained. Caught in review of #1919.
    #[test]
    fn bare_price_fallback_uses_cost_currency_not_units_currency() {
        let mut elided_at_cost = Posting::auto("Assets:B");
        elided_at_cost.units = Some(IncompleteAmount::CurrencyOnly("HOOL".into()));
        let elided_at_cost = elided_at_cost.with_cost(per_unit_cost(dec!(300.00), "USD"));

        // Every other posting is itself an unknown, so all residuals are zero
        // and the fallback path is the one that runs.
        let txn = Transaction::new(date(2010, 5, 28), "Both weigh in USD")
            .with_synthesized_posting(bare_unit_price("Assets:A", dec!(100.00), "USD"))
            .with_synthesized_posting(elided_at_cost);

        match interpolate(&txn) {
            Err(InterpolationError::MultipleMissing { currency, count }) => {
                assert_eq!(currency, Currency::from("USD"), "not HOOL");
                assert_eq!(count, 2, "the bare sigil AND the cost posting's units");
            }
            other => panic!("expected MultipleMissing in USD, got {other:?}"),
        }
    }

    /// A zero-units posting carrying a bare sigil has a KNOWN currency; what
    /// fails is that no price gives zero units any weight. The error must say
    /// that, not send the author off to write a price currency they already
    /// have. (Python beancount raises `decimal.DivisionByZero` on this input,
    /// unguarded, where its sibling cost branch checks `units.number != ZERO`.)
    #[test]
    fn refuses_a_bare_price_on_zero_units_without_blaming_the_currency() {
        let txn = Transaction::new(date(2010, 5, 28), "Zero units")
            .with_synthesized_posting(bare_unit_price("Assets:A", dec!(0.00), "USD"))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-50.00), "EUR")));

        match interpolate(&txn) {
            Err(InterpolationError::UnsolvablePrice { account, reason }) => {
                assert_eq!(account.as_str(), "Assets:A");
                assert!(reason.contains("zero units"), "got: {reason}");
            }
            other => panic!("expected UnsolvablePrice, got {other:?}"),
        }
    }

    /// Zero units AND a balanced book: the sigil is simply unanswerable and
    /// harmless, so leave it rather than erroring.
    #[test]
    fn leaves_a_bare_price_on_zero_units_alone_when_the_books_balance() {
        let txn = Transaction::new(date(2010, 5, 28), "Zero units, balanced")
            .with_synthesized_posting(bare_unit_price("Assets:A", dec!(0.00), "USD"))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(0.00), "EUR")));

        let result = interpolate(&txn).expect("harmless");
        assert!(solved_price(&result.transaction.postings[0]).is_none());
    }

    /// `@ 1.20` writes the price NUMBER and elides only its currency. The
    /// number is data: infer the currency, keep the number.
    ///
    /// Treating it as a sigil overwrote the author's rate with whatever
    /// balanced the books (`1.20` became `1.00`), and diverged from
    /// `calculate_residual`, which has its own test pinning that an incomplete
    /// price with a number does NOT get re-solved. Caught in review of #1919.
    #[test]
    fn price_number_without_a_currency_keeps_its_number() {
        let priced = |number: Decimal| {
            Posting::new("Assets:A", Amount::new(dec!(100.00), "USD")).with_price(
                rustledger_core::PriceAnnotation::unit_incomplete(IncompleteAmount::NumberOnly(
                    number,
                )),
            )
        };

        // Does not balance: 100.00 x 1.20 = 120.00 against -100.00.
        let off = Transaction::new(date(2010, 5, 28), "rate written, currency elided")
            .with_synthesized_posting(priced(dec!(1.20)))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-100.00), "USD")));
        let result = interpolate(&off).expect("currency is inferable");
        let (number, currency, _) =
            solved_price(&result.transaction.postings[0]).expect("price completed");
        assert_eq!(number, dec!(1.20), "the author's rate, not a re-solved one");
        assert_eq!(currency, Currency::from("USD"));
        assert_eq!(
            result.residuals.get("USD").copied(),
            Some(dec!(20.0000)),
            "the imbalance the author's own rate implies must survive to be reported"
        );

        // And when the rate does balance, it is simply accepted.
        let ok = Transaction::new(date(2010, 5, 28), "rate written, balances")
            .with_synthesized_posting(priced(dec!(1.20)))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-120.00), "USD")));
        let result = interpolate(&ok).expect("currency is inferable");
        assert_eq!(
            solved_price(&result.transaction.postings[0]).map(|(n, _, _)| n),
            Some(dec!(1.20))
        );
        assert_eq!(result.residuals.get("USD").copied(), Some(Decimal::ZERO));
    }

    /// `@ 6` beside a cost takes the COST's currency, not the residual's
    /// (#3047): beancount's `categorize_by_currency` fills a missing price
    /// currency from the cost currency. Covers a written cost currency, one
    /// interpolation infers (`{5}`), and elided units solved from the cost.
    #[test]
    fn test_interpolate_price_number_beside_a_cost_takes_the_cost_currency() {
        let priced = |units: IncompleteAmount, cost: CostSpec, number: Decimal| {
            let mut posting = Posting::new("Assets:S", Amount::new(dec!(0), "STK"));
            posting.units = Some(units);
            posting
                .with_cost(cost)
                .with_price(rustledger_core::PriceAnnotation::unit_incomplete(
                    IncompleteAmount::NumberOnly(number),
                ))
        };
        let cases = [
            // Written cost currency, other leg in the same one.
            (
                IncompleteAmount::Complete(Amount::new(dec!(2), "STK")),
                per_unit_cost(dec!(5), "EUR"),
                Posting::new("Assets:C", Amount::new(dec!(-10), "EUR")),
                "EUR",
            ),
            // Cost currency elided; interpolation infers USD from the cash leg.
            (
                IncompleteAmount::Complete(Amount::new(dec!(2), "STK")),
                CostSpec::empty().with_number(CostNumber::PerUnit { value: dec!(5) }),
                Posting::new("Assets:C", Amount::new(dec!(-10), "USD")),
                "USD",
            ),
            // Units number elided, solved from the cost.
            (
                IncompleteAmount::CurrencyOnly("STK".into()),
                per_unit_cost(dec!(5), "USD"),
                Posting::new("Assets:C", Amount::new(dec!(-10), "USD")),
                "USD",
            ),
        ];
        for (units, cost, cash, currency) in cases {
            let txn = Transaction::new(date(2020, 2, 1), "priced at cost")
                .with_synthesized_posting(priced(units, cost, dec!(6)))
                .with_synthesized_posting(cash);
            let result = interpolate(&txn).expect("interpolates");
            assert_eq!(
                solved_price(&result.transaction.postings[0]),
                Some((
                    dec!(6),
                    Currency::from(currency),
                    rustledger_core::PriceKind::Unit
                )),
                "{currency}"
            );
            // Cost beats price: the completed price does not move the balance.
            assert!(result.residuals.values().all(Decimal::is_zero));
        }
    }

    /// The fallback candidate scan must see a price currency written WITHOUT a
    /// number (`@ USD`). `crate::price_currency_of` reads only a complete price
    /// amount, so using it made a posting priced `@ USD` offer its units
    /// currency instead, splitting two unknowns that genuinely compete.
    /// Caught in review of #1919.
    #[test]
    fn bare_price_fallback_sees_a_currency_only_price() {
        let bare = bare_unit_price("Assets:A", dec!(100.00), "EUR");
        let at_usd = Posting::new("Assets:B", Amount::new(dec!(200.00), "CAD")).with_price(
            rustledger_core::PriceAnnotation::unit_incomplete(IncompleteAmount::CurrencyOnly(
                "USD".into(),
            )),
        );

        // Both prices are still to be computed, so every residual is zero and
        // the fallback path is the one that runs.
        let txn = Transaction::new(date(2010, 5, 28), "both weigh in USD")
            .with_synthesized_posting(bare)
            .with_synthesized_posting(at_usd);

        match interpolate(&txn) {
            Err(InterpolationError::MultipleMissing { currency, count }) => {
                assert_eq!(currency, Currency::from("USD"), "not CAD, and not EUR");
                assert_eq!(count, 2);
            }
            other => panic!("expected MultipleMissing in USD, got {other:?}"),
        }
    }

    // ---- #1920: a units number written without a currency ----

    fn number_only(account: &str, number: Decimal) -> Posting {
        Posting::with_incomplete(account, IncompleteAmount::NumberOnly(number))
    }

    /// The author's number is DATA, not something to solve for. Only the
    /// currency is read off the balance.
    ///
    /// Previously such a posting joined `unassigned_missing` and was filled
    /// from the residual, so `120.00` against `-999.00 USD` was booked as
    /// `999.00 USD`: the number the author typed was replaced by whatever made
    /// the books balance, and `check` reported success.
    #[test]
    fn number_only_keeps_its_number_and_only_gains_a_currency() {
        let txn = Transaction::new(date(2010, 5, 28), "currency omitted")
            .with_synthesized_posting(number_only("Assets:A", dec!(120.00)))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-999.00), "USD")));

        let result = interpolate(&txn).expect("currency is inferable");
        let filled = get_amount(&result.transaction.postings[0]).expect("filled");
        assert_eq!(
            filled.number,
            dec!(120.00),
            "the author's number, not 999.00"
        );
        assert_eq!(filled.currency, "USD");
        assert_eq!(
            result.residuals.get("USD").copied(),
            Some(dec!(-879.00)),
            "the imbalance must survive to be reported, not be papered over"
        );
    }

    /// The same shape when it does balance: accepted, number intact. This is
    /// what Python beancount does too.
    #[test]
    fn number_only_balances_when_the_number_is_right() {
        let txn = Transaction::new(date(2010, 5, 28), "currency omitted, balanced")
            .with_synthesized_posting(number_only("Assets:A", dec!(120.00)))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-120.00), "USD")));

        let result = interpolate(&txn).expect("currency is inferable");
        let filled = get_amount(&result.transaction.postings[0]).expect("filled");
        assert_eq!(filled.number, dec!(120.00));
        assert_eq!(filled.currency, "USD");
        assert_eq!(result.residuals.get("USD").copied(), Some(Decimal::ZERO));
    }

    /// A cost or price names ITS OWN currency, never the commodity being
    /// counted, so with either present the units currency is unknowable.
    /// Beancount agrees ("Could not resolve units currency").
    ///
    /// Before this, both shapes left the posting unfilled AND unreported, so
    /// `validate_transaction_balance` took its documented early return and an
    /// arbitrarily unbalanced transaction passed silently.
    #[test]
    fn number_only_with_a_cost_or_price_is_refused() {
        let cash = Posting::new("Assets:B", Amount::new(dec!(-999.00), "USD"));

        let with_price = number_only("Assets:A", dec!(120.00)).with_price(
            rustledger_core::PriceAnnotation::unit(Amount::new(dec!(1.2), "USD")),
        );
        let with_cost =
            number_only("Assets:A", dec!(10)).with_cost(per_unit_cost(dec!(300.00), "USD"));

        for (label, posting) in [("price", with_price), ("cost", with_cost)] {
            let txn = Transaction::new(date(2010, 5, 28), "unknowable commodity")
                .with_synthesized_posting(posting)
                .with_synthesized_posting(cash.clone());
            match interpolate(&txn) {
                Err(InterpolationError::CannotInferCurrency { account }) => {
                    assert_eq!(account.as_str(), "Assets:A", "{label}");
                }
                other => panic!("{label}: expected CannotInferCurrency, got {other:?}"),
            }
        }
    }

    /// No single currency to read off means no answer. Refuse rather than pick.
    #[test]
    fn number_only_is_refused_when_the_currency_is_ambiguous() {
        let txn = Transaction::new(date(2010, 5, 28), "two candidate currencies")
            .with_synthesized_posting(number_only("Assets:A", dec!(120.00)))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-50.00), "USD")))
            .with_synthesized_posting(Posting::new("Assets:C", Amount::new(dec!(-70.00), "EUR")));

        match interpolate(&txn) {
            Err(InterpolationError::CannotInferCurrency { account }) => {
                assert_eq!(account.as_str(), "Assets:A");
            }
            other => panic!("expected CannotInferCurrency, got {other:?}"),
        }
    }
    /// The residual is not where the currency comes from (#2465). The other
    /// postings span USD and EUR and only EUR is out of balance; the rule
    /// this replaced read `5.00` as EUR. Beancount's rule finds two currency
    /// groups, has no balance to fall back on, and refuses ("Failed to
    /// categorize posting 4").
    #[test]
    fn number_only_does_not_read_the_residual_currency() {
        let txn = Transaction::new(date(2026, 10, 1), "residual in one currency only")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(100), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-100), "USD")))
            .with_synthesized_posting(Posting::new("Assets:C", Amount::new(dec!(-5), "EUR")))
            .with_synthesized_posting(number_only("Equity:D", dec!(5.00)));

        match interpolate(&txn) {
            Err(InterpolationError::CannotInferCurrency { account }) => {
                assert_eq!(account.as_str(), "Equity:D");
            }
            other => panic!("expected CannotInferCurrency, got {other:?}"),
        }
    }

    /// Solving a cost from a residual divides, and that division panicked.
    ///
    /// `total / units_number.abs()` had no check, so a residual far larger
    /// than the unit count took the process down. #2327 fixed six divisions of
    /// this class in `book.rs` and `cost.rs` and missed this one: its sweep
    /// grepped those two files, and this lives in a third. The widened booking
    /// fuzzer (#2340) reached it minutes into its first run, and the input it
    /// found is kept at
    /// `fuzz/regressions/fuzz_booking/interpolated-cost-division-overflow-2340`.
    #[test]
    fn interpolated_cost_reports_an_unrepresentable_quotient() {
        use crate::book::BookingEngine;

        // A cost-bearing posting with elided units forces the solver to derive
        // a per-unit cost, and a residual of ~7.9e28 over 1e-28 units cannot be
        // represented.
        let tiny = Decimal::from_str_exact("0.0000000000000000000000000001").expect("fits");
        let huge = Decimal::from_str_exact("79228162514264337593543950335").expect("Decimal::MAX");
        let txn = Transaction::new(date(2026, 1, 1), "solve a cost")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(tiny, "W"))
                    .with_cost(CostSpec::empty().with_currency("USD")),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(-huge, "USD")));

        let engine = BookingEngine::new();
        // The contract is "reports", not "returns Ok": either outcome is fine,
        // a panic is not. Before the fix this line aborted the process.
        let _ = engine.book_and_interpolate(&txn);
    }

    /// #2998: where beancount 3.2.3 reports an ambiguous elision, checked
    /// with `beancount.loader.load_string`: the last fully-elided posting
    /// when there are several ("You may not have more than one auto-posting
    /// per currency"), else the first unknown of the crowded group ("Too many
    /// missing numbers for currency group"), the fully-elided posting among
    /// them.
    #[test]
    fn test_ambiguous_elision_names_beancounts_posting() {
        let usd = |account: &str, n| Posting::new(account, Amount::new(n, "USD"));
        let usd_only = |account: &str| {
            Posting::with_incomplete(account, IncompleteAmount::CurrencyOnly("USD".into()))
        };
        let posting_of = |postings: Vec<Posting>| {
            let txn = postings.into_iter().fold(
                Transaction::new(date(2024, 1, 2), "t"),
                Transaction::with_synthesized_posting,
            );
            ambiguous_elision(&txn).map(|a| a.posting)
        };

        // Two fully elided: the last (beancount line 8 of `* / A 1 USD / B / C`).
        assert_eq!(
            posting_of(vec![
                usd("Assets:A", dec!(1)),
                Posting::auto("Assets:B"),
                Posting::auto("Assets:C")
            ]),
            Some(2)
        );
        // Three fully elided: still the last.
        assert_eq!(
            posting_of(vec![
                usd("Assets:A", dec!(1)),
                Posting::auto("Assets:B"),
                Posting::auto("Assets:C"),
                Posting::auto("Assets:D"),
            ]),
            Some(3)
        );
        // The fully elided postings first: still the last of them.
        assert_eq!(
            posting_of(vec![
                Posting::auto("Assets:B"),
                usd("Assets:A", dec!(1)),
                Posting::auto("Assets:C")
            ]),
            Some(2)
        );
        // Two currency-only postings in USD: the first.
        assert_eq!(
            posting_of(vec![
                usd("Assets:A", dec!(1)),
                usd_only("Assets:B"),
                usd_only("Assets:C")
            ]),
            Some(1)
        );
        // One fully elided beside a USD unknown: the first unknown in posting
        // order, the elided one included (`A / B USD` -> B; `A / B` with the
        // elided first -> it).
        assert_eq!(
            posting_of(vec![
                usd("Assets:A", dec!(1)),
                usd_only("Assets:B"),
                Posting::auto("Assets:C")
            ]),
            Some(1)
        );
        assert_eq!(
            posting_of(vec![
                Posting::auto("Assets:C"),
                usd("Assets:A", dec!(1)),
                usd_only("Assets:B")
            ]),
            Some(0)
        );
        // Not ambiguous: one elided posting, or one unknown per currency.
        assert_eq!(
            posting_of(vec![usd("Assets:A", dec!(1)), Posting::auto("Assets:B")]),
            None
        );
        assert_eq!(
            posting_of(vec![
                usd("Assets:A", dec!(1)),
                Posting::new("Assets:A", Amount::new(dec!(2), "EUR")),
                usd_only("Assets:B"),
                Posting::with_incomplete("Assets:C", IncompleteAmount::CurrencyOnly("EUR".into())),
            ]),
            None
        );
    }

    /// `ambiguous_elision` answers `None` before grouping when fewer than two
    /// postings could be unknowns. Drift guard: on every transaction of up to
    /// four postings drawn from the shapes the grouping tells apart, it agrees
    /// with the answer read off the full grouping.
    #[test]
    fn test_ambiguous_elision_bound_agrees_with_the_full_grouping() {
        let palette: Vec<Posting> = vec![
            Posting::new("Assets:A", Amount::new(dec!(1.5), "USD")),
            Posting::new("Assets:A", Amount::new(dec!(2), "EUR")),
            Posting::auto("Assets:B"),
            Posting::auto("Assets:B").with_cost(CostSpec::empty().with_currency("USD")),
            Posting::with_incomplete("Assets:C", IncompleteAmount::CurrencyOnly("USD".into())),
            Posting::with_incomplete("Assets:C", IncompleteAmount::CurrencyOnly("EUR".into())),
            Posting::with_incomplete("Assets:C", IncompleteAmount::CurrencyOnly("HOOL".into()))
                .with_cost(CostSpec::empty().with_currency("USD")),
            Posting::with_incomplete("Assets:C", IncompleteAmount::CurrencyOnly("HOOL".into()))
                .with_cost(CostSpec::empty()),
            Posting::with_incomplete("Assets:C", IncompleteAmount::CurrencyOnly("HOOL".into()))
                .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                    dec!(3),
                    "EUR",
                ))),
            Posting::with_incomplete("Assets:D", IncompleteAmount::NumberOnly(dec!(4))),
            Posting::new("Assets:E", Amount::new(dec!(-5), "HOOL"))
                .with_cost(CostSpec::empty().with_currency("USD")),
        ];
        let n = palette.len();
        let mut checked = 0;
        // Up to three postings under Miri (miri.yml caps a crate at 40 minutes;
        // four is 14,641 of the 16,105 shapes). The full four runs natively.
        let max_len: u32 = if cfg!(miri) { 3 } else { 4 };
        for len in 0..=max_len {
            for mut code in 0..n.pow(len) {
                let mut txn = Transaction::new(date(2024, 1, 2), "t");
                for _ in 0..len {
                    txn = txn.with_synthesized_posting(palette[code % n].clone());
                    code /= n;
                }
                assert_eq!(
                    ambiguous_elision(&txn),
                    ambiguous_among(&elided_unknown_groups(&txn)),
                    "{txn:?}"
                );
                checked += 1;
            }
        }
        assert_eq!(checked, (0..=max_len).map(|len| n.pow(len)).sum::<usize>());
    }

    /// #2998: a booking failure restates E3002 only when it is the same
    /// refusal: `MultipleMissing` in a group E3002 counts (any group, with a
    /// fully elided posting), or `CannotInferCurrency` for one of its elided
    /// postings. A failure with another cause is kept.
    #[test]
    fn test_restates_ambiguous_elision_only_for_the_same_cause() {
        use crate::BookingError;
        let two_usd = Transaction::new(date(2024, 1, 2), "t")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(1), "USD")))
            .with_synthesized_posting(Posting::with_incomplete(
                "Assets:B",
                IncompleteAmount::CurrencyOnly("USD".into()),
            ))
            .with_synthesized_posting(Posting::with_incomplete(
                "Assets:C",
                IncompleteAmount::CurrencyOnly("USD".into()),
            ));
        let missing = |c: &str| {
            BookingError::Interpolation(InterpolationError::MultipleMissing {
                currency: c.into(),
                count: 2,
            })
        };
        let cannot_infer = |a: &str| {
            BookingError::Interpolation(InterpolationError::CannotInferCurrency {
                account: a.into(),
            })
        };
        assert!(missing("USD").restates_ambiguous_elision(&two_usd));
        assert!(!missing("EUR").restates_ambiguous_elision(&two_usd));
        assert!(cannot_infer("Assets:B").restates_ambiguous_elision(&two_usd));
        assert!(!cannot_infer("Assets:A").restates_ambiguous_elision(&two_usd));
        assert!(
            !BookingError::NotBooked {
                account: "Assets:B".into()
            }
            .restates_ambiguous_elision(&two_usd)
        );

        let two_auto = Transaction::new(date(2024, 1, 2), "t")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(1), "USD")))
            .with_synthesized_posting(Posting::auto("Assets:B"))
            .with_synthesized_posting(Posting::auto("Assets:C"));
        // A fully elided posting joins every group, so any group's refusal is it.
        assert!(missing("EUR").restates_ambiguous_elision(&two_auto));

        // Another posting to the account of an elided one: the failure may be
        // that posting's, so it is kept (`Assets:C 5` beside `Assets:C EUR`;
        // beancount reports "Failed to categorize" on `Assets:C 5`).
        let shared = Transaction::new(date(2024, 1, 2), "t")
            .with_synthesized_posting(Posting::auto("Assets:A"))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(7), "EUR")))
            .with_synthesized_posting(Posting::new("Assets:D", Amount::new(dec!(10), "USD")))
            .with_synthesized_posting(Posting::with_incomplete(
                "Assets:C",
                IncompleteAmount::NumberOnly(dec!(5)),
            ))
            .with_synthesized_posting(Posting::with_incomplete(
                "Assets:C",
                IncompleteAmount::CurrencyOnly("EUR".into()),
            ));
        assert!(ambiguous_elision(&shared).is_some());
        assert!(!cannot_infer("Assets:C").restates_ambiguous_elision(&shared));
        assert!(cannot_infer("Assets:A").restates_ambiguous_elision(&shared));

        // Nothing ambiguous: never a restatement.
        let fine = Transaction::new(date(2024, 1, 2), "t")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(1), "USD")))
            .with_synthesized_posting(Posting::auto("Assets:B"));
        assert!(!missing("USD").restates_ambiguous_elision(&fine));
        assert!(!cannot_infer("Assets:B").restates_ambiguous_elision(&fine));
    }

    /// #3460: a residual that is zero only because `Decimal` rounded a
    /// product (`1e-18 BTC @ 1e-11 EUR` weighs `1E-29 EUR`) is not solved as
    /// a zero. Beancount fills the elided leg with `-1E-29 EUR`, which a
    /// `Decimal` cannot hold, so it is refused, as a written non-zero number
    /// that would round to zero is (#3229). Whatever the unknown: an elided
    /// leg with or without its currency, a bare price, an empty `{}` cost.
    #[test]
    fn test_interpolate_underflowed_residual_is_refused() {
        use rustledger_core::{CostSpec, PriceAnnotation};

        let tiny = || {
            Posting::new("Assets:A", Amount::new(dec!(0.000000000000000001), "ETH")).with_price(
                PriceAnnotation::unit(Amount::new(dec!(0.00000000001), "EUR")),
            )
        };
        let with = |unknown: Posting| {
            Transaction::new(date(2023, 1, 1), "tiny")
                .with_synthesized_posting(tiny())
                .with_synthesized_posting(unknown)
        };
        let eur = || Posting::new("Assets:B", Amount::new(dec!(0), "EUR"));
        let cases = [
            ("elided", with(Posting::auto("Assets:B"))),
            (
                "currency only",
                with(Posting::with_incomplete(
                    "Assets:B",
                    IncompleteAmount::CurrencyOnly("EUR".into()),
                )),
            ),
            (
                "bare price",
                with(
                    Posting::new("Assets:C", Amount::new(dec!(1), "BTC"))
                        .with_price(PriceAnnotation::unit_empty()),
                )
                .with_synthesized_posting(eur()),
            ),
            (
                "empty cost",
                with(
                    Posting::new("Assets:C", Amount::new(dec!(1), "BTC"))
                        .with_cost(CostSpec::empty().with_currency("EUR")),
                )
                .with_synthesized_posting(eur()),
            ),
        ];
        for (shape, txn) in cases {
            let err = interpolate(&txn).expect_err(shape);
            assert!(
                matches!(&err, InterpolationError::ResidualUnderflow { currency } if currency.as_str() == "EUR"),
                "{shape}: {err}"
            );
        }

        // A non-zero residual it rounds into is solved as before: the 28th
        // digit is beancount's rounding too (it fills `-1.000…0 EUR`).
        let absorbed = with(Posting::auto("Assets:B"))
            .with_synthesized_posting(Posting::new("Assets:C", Amount::new(dec!(1), "EUR")));
        let result = interpolate(&absorbed).expect("a residual of 1 EUR is solved");
        assert_eq!(
            result.transaction.postings[1].amount(),
            Some(&Amount::new(dec!(-1), "EUR"))
        );
    }

    /// #3623: a product rounded at its 28th digit is rounded there by
    /// Python's 28 significant digits too, so when it cancels, beancount's
    /// residual is 0 as well and the leg is solved (bean-check 3.2.3 accepts
    /// both shapes below). Only a residual beancount computes as non-zero is
    /// refused.
    #[test]
    fn test_interpolate_28_digit_product_that_cancels_is_solved() {
        use rustledger_core::PriceAnnotation;

        let product = || {
            Posting::new(
                "Assets:A",
                Amount::new(dec!(1.000000000000000000000000001), "X"),
            )
            .with_price(PriceAnnotation::unit(Amount::new(
                dec!(1.000000000000000000000000001),
                "USD",
            )))
        };
        let base = || {
            Transaction::new(date(2024, 1, 2), "t")
                .with_synthesized_posting(product())
                .with_synthesized_posting(Posting::new(
                    "Assets:B",
                    Amount::new(dec!(-1.000000000000000000000000002), "USD"),
                ))
        };

        // The elided leg takes the EUR.
        let eur_leg = base()
            .with_synthesized_posting(Posting::new("Assets:C", Amount::new(dec!(1), "EUR")))
            .with_synthesized_posting(Posting::auto("Expenses:Fee"));
        let result = interpolate(&eur_leg).expect("beancount's USD residual is 0");
        assert_eq!(
            result.transaction.postings[3].amount(),
            Some(&Amount::new(dec!(-1), "EUR"))
        );

        // The elided leg is in USD.
        let usd_leg = base().with_synthesized_posting(Posting::with_incomplete(
            "Assets:C",
            IncompleteAmount::CurrencyOnly("USD".into()),
        ));
        interpolate(&usd_leg).expect("beancount's USD residual is 0");

        // The B-21 product beside it is still refused, in its own currency.
        let tiny =
            Posting::new("Assets:D", Amount::new(dec!(0.000000000000000001), "BTC")).with_price(
                PriceAnnotation::unit(Amount::new(dec!(0.00000000001), "GBP")),
            );
        let err = interpolate(&eur_leg.with_synthesized_posting(tiny))
            .expect_err("beancount fills -1E-29 GBP");
        assert!(
            matches!(&err, InterpolationError::ResidualUnderflow { currency } if currency.as_str() == "GBP"),
            "{err}"
        );
    }
}
