//! Transaction booking with lot matching.
//!
//! This module handles:
//! - Tracking inventory across transactions
//! - Matching sold lots against existing holdings
//! - Calculating capital gains/losses
//! - Filling in cost specs for lot reductions

// ratchet: fxhash-only — hot path; use FxHashMap/FxHashSet, not std SipHash collections (#1237).
use rustc_hash::FxHashMap;
use rustledger_core::fast_paths::FastPath;
use rustledger_core::{
    AccountedBookingError, Amount, BookingDecision, BookingMethod, Cost, CostSpec, Decimal,
    Directive, IncompleteAmount, Inventory, Position, Posting, SolvedNumbers, Transaction,
    fills_decimal, half_unit_in_last_place, written_allowance,
};
use smallvec::SmallVec;
use thiserror::Error;

use crate::{InterpolationError, InterpolationResult, UnclassifiedDisposal};

// Note: We no longer quantize calculated values during booking.
// Python beancount preserves full precision during booking and only
// rounds at display time. Premature rounding of per-unit costs (e.g.,
// from total cost / units) causes cost basis errors when selling.
// For example: 300.00 / 1.763 = 170.16505... should NOT be rounded
// to 170.17, because 1.763 * 170.17 = 300.00971 ≠ 300.00.

/// Errors that can occur during booking.
///
/// Inventory-level failures (insufficient units, no matching lot, ambiguous
/// match, currency mismatch) are unified under [`BookingError::Inventory`],
/// which carries an [`AccountedBookingError`] from `rustledger-core`. This
/// keeps the user-facing wording in **one place** so it cannot drift between
/// the booking layer and the validator — see #748 / #750.
#[derive(Debug, Clone, Error)]
pub enum BookingError {
    /// An inventory-level booking failure (insufficient units, no matching
    /// lot, ambiguous match, currency mismatch).
    ///
    /// `Display` is delegated to the inner [`AccountedBookingError`], which
    /// is the single canonical source of wording for booking errors. The
    /// pta-standards `reduction-exceeds-inventory` conformance test depends
    /// on this Display containing the literal substring `"not enough"`.
    #[error(transparent)]
    Inventory(AccountedBookingError),

    /// Interpolation failed after booking.
    ///
    /// The message names the interpolation error, so it is not also the
    /// `source()`: a `{:#}` chain would print it twice (#2574). `From` is
    /// implemented by hand below for the same reason (`#[from]` implies
    /// `#[source]`).
    #[error("interpolation failed: {0}")]
    Interpolation(InterpolationError),

    /// A posting reached application with its units still elided, which means
    /// it never went through booking.
    ///
    /// Separate from [`BookingError::Interpolation`] on purpose: interpolation
    /// did not FAIL here, it never ran. Reporting an interpolation failure
    /// would send a reader looking for a residual that does not exist.
    ///
    /// This used to be a silent `Ok(())`. A caller replaying an unbooked
    /// ledger got empty balances and no complaint — a wrong figure delivered
    /// quietly, which is worse than a refusal.
    #[error("posting for {account} was not booked: its units are still elided")]
    NotBooked {
        /// The account whose posting was not booked.
        account: rustledger_core::Account,
    },

    /// A reduction is priced in another currency than its cost (#2571).
    ///
    /// The price says what the units fetched in one currency and the lot what
    /// they cost in another, and with no rate between the two the gain cannot
    /// be computed: an interpolated gains posting absorbed both currencies
    /// and reported nothing. So the sale is not booked, deliberately, where
    /// beancount books it. For a ledger file the parser has already reported
    /// the posting ("Cost and price currencies must match", as beancount
    /// does); this error says what follows from it, that the sale was not
    /// booked, which is why a later balance assertion may not hold.
    #[error(
        "sale from {account} not booked: its price currency ({price}) differs from its \
         cost currency ({cost}), so it has no gain without an exchange rate \
         (rledger refuses it; beancount books it)"
    )]
    CostPriceCurrencyMismatch {
        /// The account being reduced.
        account: rustledger_core::Account,
        /// The cost currency of the reduction.
        cost: rustledger_core::Currency,
        /// The currency its price names.
        price: rustledger_core::Currency,
    },

    /// A reduction whose cost spec names no currency took one from the
    /// transaction (its price, the other postings' one currency, or the
    /// account's one cost currency), and no lot is held at a cost in it
    /// (#2571).
    ///
    /// Beancount's "No position matches" for the same posting. Separate from
    /// [`BookingError::Inventory`]'s "no matching lot" because the author
    /// never wrote the currency that excluded the lots they can see.
    #[error(
        "No matching lot for {commodity} in {account} held at a cost in {cost}: the cost \
         spec names no currency, so it takes {cost} from its price, the other postings or \
         the account's lots; write the cost currency to reduce a lot held in another"
    )]
    NoLotInInferredCostCurrency {
        /// The account being reduced.
        account: rustledger_core::Account,
        /// The commodity being reduced.
        commodity: rustledger_core::Currency,
        /// The cost currency the spec took.
        cost: rustledger_core::Currency,
    },

    /// A total cost spread over so many units that its per-unit cost is
    /// below the smallest positive `Decimal`, `1e-28` (#2689).
    ///
    /// `{{1 USD}}` over `5e28` units costs `2e-29` a unit, which rounds to
    /// zero, and a lot at zero cost would be a number nobody wrote. Named for
    /// what it is: nothing in the ledger is out of range, only the per-unit
    /// quotient is too small to hold. (It used to read as an amount past the
    /// representable range.)
    #[error(
        "{account}: the per-unit cost of {total} {currency} over {units} units is below \
         1e-28, the smallest number a decimal holds, so the lot cannot record it; \
         denominate the commodity in larger units (thousands, millions) so there are fewer \
         of them"
    )]
    PerUnitCostUnderflow {
        /// The account receiving the lot.
        account: rustledger_core::Account,
        /// The cost currency.
        currency: rustledger_core::Currency,
        /// The total cost, as booked.
        total: Decimal,
        /// The units, unsigned.
        units: Decimal,
    },

    /// A posting of a transaction failed to apply after earlier postings of
    /// it had, and no undo log was open to take them back
    /// ([`BookingEngine::apply`]'s rollback guard answered "cannot fail").
    ///
    /// The guard is meant to make this unreachable: every way a posting can
    /// fail is one it answers "may fail" for. It was not always so (#3260), so
    /// a hole in it is reported rather than panicking, and named apart from
    /// the posting's own error: the engine's inventories still hold the
    /// transaction's earlier postings, so nothing the engine computes after
    /// this can be trusted.
    #[error(
        "{error} (the transaction's earlier postings were applied and could not be undone, \
         so the inventories no longer reflect the ledger)"
    )]
    PartiallyApplied {
        /// The posting's own failure. A field, not the `source()`: the
        /// message already names it, and a `{:#}` chain would print it twice
        /// (#2574).
        error: Box<Self>,
        /// The account the posting's failure names, copied out of `error` so
        /// [`Self::account`] stays a `const fn`.
        account: Option<rustledger_core::Account>,
    },
}

impl From<InterpolationError> for BookingError {
    fn from(e: InterpolationError) -> Self {
        Self::Interpolation(e)
    }
}

impl BookingError {
    /// [`Self::PartiallyApplied`] around `error`.
    fn partially_applied(error: Self) -> Self {
        let account = error.account().cloned();
        Self::PartiallyApplied {
            error: Box::new(error),
            account,
        }
    }

    /// The account this failure is about, when it names one.
    ///
    /// One place that knows which account each variant is about, so a
    /// diagnostic can be placed on the posting that failed rather than on the
    /// whole transaction (#2330). Interpolation delegates to its own accessor,
    /// since only some of its variants are about a single posting.
    #[must_use]
    pub const fn account(&self) -> Option<&rustledger_core::Account> {
        match self {
            Self::Inventory(e) => Some(&e.account),
            Self::NotBooked { account }
            | Self::CostPriceCurrencyMismatch { account, .. }
            | Self::NoLotInInferredCostCurrency { account, .. }
            | Self::PerUnitCostUnderflow { account, .. } => Some(account),
            Self::Interpolation(e) => e.account(),
            Self::PartiallyApplied { account, .. } => account.as_ref(),
        }
    }

    /// Where a diagnostic about this failure belongs in `txn`: the posting
    /// the failure names, or `None` when it names none (the caller then
    /// falls back to the whole directive).
    ///
    /// Shared by `rledger check` (the loader's booking pass) and the LSP, so
    /// the editor squiggle and the CLI's line number point at the same
    /// posting (#2330, #2510).
    #[must_use]
    pub fn posting_span(&self, txn: &Transaction) -> Option<rustledger_core::Span> {
        let account = self.account()?;
        txn.postings
            .iter()
            .find(|p| &p.value.account == account)
            .map(|p| p.span)
    }

    /// Whether this failure is interpolation refusing the elided postings
    /// that [`crate::ambiguous_elision`] finds ambiguous: the cause the
    /// validator reports as E3002, on the posting beancount names (#2998).
    ///
    /// Beancount gives one error for it. A booking surface that also runs
    /// validation leaves such a failure out rather than report the same
    /// refusal twice (`rledger check` used to print an E3002 and a `BOOK`
    /// "interpolation failed" for one transaction). A failure with another
    /// cause is never a restatement: a `MultipleMissing` in a currency no
    /// ambiguous group is in, or `CannotInferCurrency` for an account any
    /// posting of which is not one of the elided unknowns. The failure names
    /// an account, not a posting, so when another posting shares the account
    /// (`Assets:C 5` beside an elided `Assets:C EUR`) it may be that one's,
    /// and is kept.
    #[must_use]
    pub fn restates_ambiguous_elision(&self, txn: &Transaction) -> bool {
        use crate::interpolate::InterpolationError as I;
        let Self::Interpolation(e) = self else {
            return false;
        };
        let Some(ambiguity) = crate::ambiguous_elision(txn) else {
            return false;
        };
        match e {
            I::MultipleMissing { currency, .. } => {
                ambiguity.has_unassigned || ambiguity.crowded.iter().any(|(c, _)| c == currency)
            }
            I::CannotInferCurrency { account } => {
                let mut to_account = txn
                    .postings
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| &p.value.account == account)
                    .peekable();
                to_account.peek().is_some()
                    && to_account.all(|(i, _)| ambiguity.postings.contains(&i))
            }
            _ => false,
        }
    }

    /// The message a diagnostic for this failure carries: the failure,
    /// then the transaction's date and narration so the reader can find it.
    ///
    /// Shared by `rledger check` and the LSP, so both say the same thing
    /// about the same transaction (#2510).
    #[must_use]
    pub fn diagnostic_message(&self, txn: &Transaction) -> String {
        format!("{} ({}, \"{}\")", self, txn.date, txn.narration)
    }
}

/// The diagnostic code of a booking failure that no validation code
/// describes.
///
/// Every surface labels a booking failure the same way, through
/// `rustledger_validate::ErrorCode::for_booking_failure`: a lot-matching
/// failure gets its E4xxx code, and a failure no code describes (an
/// interpolation failure) gets this label. `rledger check` (and every
/// consumer of the loader's error stream: the WASM and FFI bindings) and the
/// LSP agree (#2510, #2631). To tell a booking failure from a validator
/// error with the same code, use the loader's
/// `LedgerError::is_booking_failure`.
pub const BOOKING_FAILURE_CODE: &str = "BOOK";

/// Result of booking a single transaction.
#[derive(Debug, Clone)]
pub struct BookedTransaction {
    /// The transaction with costs filled in.
    pub transaction: Transaction,
    /// Capital gains/losses generated by this transaction: those of the
    /// reductions with a sale `@`price only. A reduction without one has no
    /// proceeds until the transaction is interpolated; the booking pipeline
    /// ([`BookingEngine::book_interpolate_apply`]) classifies it then (#3358).
    pub gains: Vec<CapitalGain>,
    /// Which posting indices had costs filled in, in posting order.
    pub booked_indices: Vec<usize>,
    /// The lots reduced without a sale price, for the pipeline to classify
    /// once the transaction is interpolated (`crate::disposal`).
    pub(crate) unpriced: Vec<crate::disposal::UnpricedLot>,
}

/// What booking, interpolating and applying one transaction established
/// ([`BookingEngine::book_interpolate_apply_recorded`]).
#[derive(Debug, Clone, Default)]
pub struct AppliedTransaction {
    /// Capital gains/losses generated by this transaction, one per disposed
    /// lot, priced sales and sales without a sale price alike (#3358).
    pub gains: Vec<CapitalGain>,
    /// Whether interpolation found the booked transaction's residual exactly
    /// zero in every currency, having written nothing to it
    /// ([`crate::Rollback::residual_zero`]): the balance check's fast tier,
    /// already answered. A transaction booked by the simple fast path skips
    /// interpolation, which would write nothing to it, and answers the same
    /// question directly: [`crate::residual_is_zero`].
    pub residual_zero: bool,
    /// The reductions without a sale price that are not transfers but whose
    /// gain could not be attributed (#3358): reported, never silently left
    /// out of a capital-gains total.
    pub unclassified: Vec<UnclassifiedDisposal>,
}

/// A realized capital gain or loss from disposing of **one lot**.
///
/// A sale that crosses several lots produces one `CapitalGain` per matched lot,
/// so each is a self-contained disposal (units, cost basis, proceeds, acquisition
/// date) — the shape tax reporting needs (a Form 8949 line per lot).
///
/// A reduction with a sale `@`price is a disposal at that price. A reduction
/// without one (the price is optional on a sale in beancount, and the gain
/// posting is often left to interpolation) is a disposal when the units are
/// not re-acquired at cost anywhere in the same transaction; then its realized
/// gain is what the transaction's one Income account records, and its proceeds are
/// that gain plus the cost basis, shared among the lots by units (#3358). When
/// the units ARE re-acquired at cost (a transfer between accounts, or a re-lot
/// in place), the reduction is not a disposal and records nothing. A
/// reduction without a price whose gain cannot be attributed (no Income
/// posting, amounts on several Income accounts (#3461), an Income posting in
/// another currency than the cost, priced and unpriced sales in one
/// transaction, a transfer that also books a gain) is an
/// [`UnclassifiedDisposal`] instead, for a report to count.
#[derive(Debug, Clone)]
pub struct CapitalGain {
    /// The account holding the asset.
    pub account: rustledger_core::Account,
    /// The currency of the asset.
    pub currency: rustledger_core::Currency,
    /// Units of this lot disposed of (always positive).
    pub units: Decimal,
    /// Cost basis of this lot (units × per-unit cost), in the lot's cost currency.
    pub cost_basis: Amount,
    /// Sale proceeds attributable to this lot, in the sale-price currency, which is
    /// the cost-basis currency: booking refuses a reduction priced in another
    /// currency than its lot's cost (#2571), because `proceeds − cost_basis` has no
    /// value across currencies without an FX rate.
    pub proceeds: Amount,
    /// The date of the disposing transaction (the sale/cover date).
    pub sale_date: rustledger_core::NaiveDate,
    /// Acquisition date of the lot, when the lot carried one (the holding-period
    /// start for short vs long term classification).
    pub acquired_date: Option<rustledger_core::NaiveDate>,
    /// True when this disposal CLOSES A SHORT position (the matched lot had
    /// negative units): the lot's cost is the price the units were sold at when
    /// the short was opened, so `proceeds`/`cost_basis` are assigned accordingly.
    /// US tax treats short-sale gains as always short-term.
    pub short_sale: bool,
}

/// Present a REALIZED inventory the way every surface shows it.
///
/// An account booked AVERAGE (`method`) is shown as one pool per commodity,
/// cost currency and side, undated, at its exact total cost
/// ([`Inventory::merge_average`]); any other account as it is.
///
/// THE one place this decision lives (#2543). `BALANCES`, `report balances`,
/// `sum(position)` and the running `balance` column all present an AVERAGE
/// account through here, so it has one shape on each of them, before and
/// after a sale. Booking is not changed: the dated lots, and their exact
/// totals, stay underneath for whatever needs them (`report capgains`).
///
/// # Errors
///
/// [`rustledger_core::OverflowError`] when a pool sums outside `Decimal`'s
/// range.
pub fn present_inventory(
    method: BookingMethod,
    inventory: &mut Inventory,
) -> Result<(), rustledger_core::OverflowError> {
    if method == BookingMethod::Average {
        inventory.merge_average()?;
    }
    Ok(())
}

/// Booking engine that tracks inventory across transactions.
///
/// `Clone` is cheap: the inventories are behind `Arc`, so a clone shares
/// them until either side changes one. The query's running balance clones
/// one to try a transaction's rows so far without committing them (#2543).
#[derive(Debug, Clone)]
pub struct BookingEngine {
    /// Inventory per account.
    /// Per-account inventories, behind `Arc` so a caller can take a snapshot
    /// without copying the lots.
    ///
    /// Booking itself never shares one, so `Arc::make_mut` below hands back
    /// `&mut` without copying and the engine pays nothing for this. A caller
    /// that HOLDS a snapshot makes the next mutation of that account copy
    /// once — which is the copy it asked for, and no longer a copy per row
    /// whether anyone wanted it or not (#2086).
    inventories: FxHashMap<rustledger_core::Account, std::sync::Arc<Inventory>>,
    /// Default booking method, used for accounts without an explicit
    /// booking method on their `open` directive.
    booking_method: BookingMethod,
    /// Per-account booking method overrides (from `open` directives).
    /// Looked up first, falling back to `booking_method` if absent.
    account_methods: FxHashMap<rustledger_core::Account, BookingMethod>,
    /// Tolerance knobs used to quantize interpolated amounts. Defaults to
    /// beancount's defaults; the loader overrides it from the ledger's
    /// `option` directives via [`Self::with_tolerance_policy`].
    tolerance: crate::TolerancePolicy,
    /// Whether booking marks each posting it interpolates with
    /// [`rustledger_core::AUTOMATIC_META`]. Off by default; see
    /// [`Self::with_interpolated_marks`].
    mark_interpolated: bool,
    /// An upper bound on the magnitude of every running total and lot in
    /// `inventories`: the saturating sum of the integer mantissas of every
    /// units number [`Self::augment_posting`] and [`Self::reduce_posting`]
    /// have applied to an inventory this engine keeps (a skipped account's,
    /// [`Self::with_unread_inventories`], is bounded ledger-wide instead).
    /// See [`Self::overflow_is_possible`], which reads it.
    applied_magnitude: u128,
    /// Whether a total-only reduction (`{{T}}`) names its lot at the precision
    /// `T` is written to: the experimental `use_total_cost_lot_matching`
    /// option (beancount#1055). Off by default; see
    /// [`Self::with_total_cost_lot_matching`].
    total_cost_lot_matching: bool,
    /// Book every transaction the general way, never by the simple fast
    /// path ([`is_simple`]): set by a test comparing the two
    /// ([`Self::with_general_path_only`]), and when the process switched the
    /// fast path off (`RLEDGER_FAST_BOOKING_SIMPLE=0`,
    /// [`rustledger_core::fast_paths`]).
    general_path_only: bool,
    /// Book against the live inventory in a scratch session
    /// ([`Inventory::begin_scratch`]), not a copy, where a transaction reduces
    /// one account more than once (see [`Self::book_with_live`]). On unless
    /// the process switched it off (`RLEDGER_FAST_STRICT_SCRATCH=0`).
    scratch_sessions: bool,
    /// Let [`Self::apply_simple`] return at once for a transaction whose
    /// every account is skipped. On unless the process switched it off
    /// (`RLEDGER_FAST_SIMPLE_EARLY_EXIT=0`).
    simple_early_exit: bool,
    /// Whether to run the drift guards ([`rustledger_core::fast_paths::checking`]):
    /// every debug build, and verify mode. Read once, when the engine is made.
    checking: bool,
    /// The accounts whose inventory booking never reads, which it therefore
    /// does not keep ([`Self::with_unread_inventories`]). `None`, the default:
    /// every account's inventory is kept.
    unread: Option<std::sync::Arc<crate::UnreadInventories>>,
    /// When the drift guards run ([`Self::checking`]): the inventories
    /// `unread` skips, kept anyway, so every `add` the skip leaves out is
    /// checked to succeed (the overflow half of the drift guard;
    /// [`Self::held`] is the read half). Empty otherwise.
    unread_shadow: FxHashMap<rustledger_core::Account, Inventory>,
    /// The ledger's account roots (`option "name_*"`), which tell a sale
    /// without a sale price where its realized gain went
    /// ([`Self::with_account_types`], #3358).
    account_types: rustledger_core::AccountTypes,
}

/// [`BookingEngine::applied_magnitude`] below which no running total or lot
/// can reach the magnitudes where `Inventory::add` fails: its `checked_add`s
/// fail only past `Decimal::MAX` (~7.9e28), and its exact near-ceiling check
/// starts at `1e28` (`Inventory::is_near_ceiling`). Ten times below the
/// latter.
pub const MAGNITUDE_SAFE_BELOW: u128 = 10_u128.pow(27);

/// An upper bound on `|number|`: its integer mantissa, which `number` is
/// divided by `10^scale` (at least 1) to give. Exact for an integer, and an
/// over-estimate for a fraction, which is the safe direction for
/// [`BookingEngine::applied_magnitude`]. An integer add per posting, where an
/// exact `Decimal` sum would align scales on every one.
pub const fn magnitude_bound(number: rustledger_core::Decimal) -> u128 {
    number.mantissa().unsigned_abs()
}

impl Default for BookingEngine {
    fn default() -> Self {
        Self::new()
    }
}

impl BookingEngine {
    /// Create a new booking engine with default FIFO booking.
    #[must_use]
    pub fn new() -> Self {
        Self::with_method(BookingMethod::Fifo)
    }

    /// Create a booking engine with a specific default booking method.
    ///
    /// The process's fast-path setting ([`rustledger_core::fast_paths`]) is
    /// read here, once: which of booking's fast paths the engine takes, and
    /// whether it runs their drift guards.
    #[must_use]
    pub fn with_method(method: BookingMethod) -> Self {
        use rustledger_core::fast_paths;
        Self {
            inventories: FxHashMap::default(),
            booking_method: method,
            account_methods: FxHashMap::default(),
            tolerance: crate::TolerancePolicy::default(),
            mark_interpolated: false,
            applied_magnitude: 0,
            total_cost_lot_matching: false,
            general_path_only: !fast_paths::on(FastPath::BookingSimple),
            scratch_sessions: fast_paths::on(FastPath::StrictScratch),
            simple_early_exit: fast_paths::on(FastPath::SimpleEarlyExit),
            checking: fast_paths::checking(),
            unread: None,
            unread_shadow: FxHashMap::default(),
            account_types: rustledger_core::AccountTypes::default(),
        }
    }

    /// Set the ledger's account roots (`option "name_income"` and the rest).
    ///
    /// A sale written without a sale price (`-50 ACME {}` against cash and an
    /// interpolated `Income:Gains` posting) carries no proceeds of its own:
    /// booking takes its realized gain from the transaction's Income postings,
    /// classified through these roots, and its proceeds from that gain plus
    /// the cost basis (#3358; see [`CapitalGain`]). Left on the defaults, a
    /// ledger that renames `Income` has such sales reported as
    /// [`UnclassifiedDisposal`]s instead of gains.
    #[must_use]
    pub fn with_account_types(mut self, account_types: rustledger_core::AccountTypes) -> Self {
        self.account_types = account_types;
        self
    }

    /// Set the tolerance knobs used to quantize interpolated amounts.
    ///
    /// Interpolation rounds a solved number to the transaction's own balance
    /// tolerance, so a ledger that sets `tolerance_multiplier`,
    /// `infer_tolerance_from_cost` or `inferred_tolerance_default` must pass
    /// them here. Skipping this leaves the engine on beancount's defaults,
    /// which would round against a tolerance the balance validator is not
    /// using.
    #[must_use]
    pub fn with_tolerance_policy(mut self, policy: crate::TolerancePolicy) -> Self {
        self.tolerance = policy;
        self
    }

    /// Mark every posting booking interpolates with
    /// [`rustledger_core::AUTOMATIC_META`] `= TRUE`, as beancount's booking
    /// does: a posting whose units, per-unit or total cost, or price number
    /// was solved from the transaction's residual (#2653). Splitting an
    /// elided posting across currencies marks every split; a lot matched by
    /// a reduction is not interpolation and is not marked.
    ///
    /// Plugins need the mark (beancount's `sellgains` leaves an interpolated
    /// posting's precision out of its tolerance), and nothing else should
    /// see it, so only the loader turns this on, when plugins will run, and
    /// removes the marks with [`clear_interpolated_marks`] once they have.
    /// A transaction that fails to book is left without marks, as written.
    ///
    /// On or off, booking sets [`Posting::solved`] on the same
    /// postings, which the balance check reads (#3414).
    #[must_use]
    pub const fn with_interpolated_marks(mut self, on: bool) -> Self {
        self.mark_interpolated = on;
        self
    }

    /// Book total-only reductions as the experimental
    /// `use_total_cost_lot_matching` option asks (beancount#1055).
    ///
    /// A reduction written with a total and nothing per unit (`{{T}}`, or
    /// `{# T}`) on an account booked STRICT, `STRICT_WITH_SIZE`, FIFO, LIFO or
    /// HIFO then names its lot at the precision `T` is written to: a lot
    /// matches when its per-unit cost times the units sold comes to `T` within
    /// one unit in `T`'s last place ([`rustledger_core::matches_stated_total`]),
    /// and of several, the one closest to `T / |units|` is kept, a tie going
    /// to the booking method ([`Inventory::stated_total_lot_costs`]). A
    /// reduction that takes a single lot keeps `T` as its weight, beside the
    /// lot's per-unit cost, which stays its identity.
    ///
    /// Off by default, and then booking is exactly what it was without the
    /// option: a `{{T}}` reduction matches the lot booked at `T / |units|` per
    /// unit, exactly. The loader turns it on from the option; every other
    /// caller books as before.
    #[must_use]
    pub const fn with_total_cost_lot_matching(mut self, on: bool) -> Self {
        self.total_cost_lot_matching = on;
        self
    }

    /// Book every transaction through the general path, the simple fast path
    /// (`is_simple`) turned off. Booking's result is the same either way;
    /// this exists so a test can hold the two paths against each other
    /// (`tests/simple_fast_path.rs`), and is not otherwise useful.
    #[doc(hidden)]
    #[must_use]
    pub const fn with_general_path_only(mut self, on: bool) -> Self {
        self.general_path_only = on;
        self
    }

    /// Keep no inventory for the accounts `unread` says booking never reads
    /// ([`crate::UnreadInventories::of`] over the stream this engine is about
    /// to book). `None` keeps every account's, as without this.
    ///
    /// Booking's results are unchanged: the transactions it books, its
    /// errors, its gains and the inventories of every other account. What
    /// changes is that the skipped accounts have none, so an engine booking
    /// this way is for a caller that reads nothing back from it but booking's
    /// results, as the loader's booking pass does. [`Self::inventory`] and
    /// its siblings do not answer for a skipped account (debug builds
    /// assert they are not asked).
    #[must_use]
    pub fn with_unread_inventories(mut self, unread: Option<crate::UnreadInventories>) -> Self {
        self.unread = unread.map(std::sync::Arc::new);
        self
    }

    /// Whether this engine keeps no inventory for `account`
    /// ([`Self::with_unread_inventories`]).
    fn skips(&self, account: &rustledger_core::Account) -> bool {
        self.unread
            .as_ref()
            .is_some_and(|unread| unread.skips(account))
    }

    /// `account`'s inventory, for booking to read. Every read booking makes of
    /// an account's inventory comes through here (or through
    /// [`Self::overflow_is_possible`], which answers for a skipped account
    /// from the ledger-wide bound instead), so this is where debug builds
    /// assert the read is of an account [`crate::UnreadInventories`] keeps:
    /// the drift guard between its predicate and the readers.
    fn held(&self, account: &rustledger_core::Account) -> Option<&Inventory> {
        if self.checking {
            self.check_kept(account, "read");
        }
        self.inventories.get(account).map(AsRef::as_ref)
    }

    /// The drift guard of `UnreadInventories`: booking `did` (read, reduced)
    /// the inventory of `account`, which must be one it keeps. Out of line, so
    /// the readers it guards stay small.
    #[cold]
    #[inline(never)]
    fn check_kept(&self, account: &rustledger_core::Account, did: &str) {
        if self.skips(account) {
            unread_drift(account, did);
        }
    }

    /// When the drift guards run ([`Self::checking`]): add a posting the
    /// engine skipped to its shadow inventory, asserting the `add` succeeds,
    /// as the bound [`crate::UnreadInventories::of`] checked promises. A
    /// failed transaction's skipped postings stay added: the shadow only ever
    /// holds more than the real inventory would, so the check is stricter,
    /// not looser.
    #[cold]
    #[inline(never)]
    fn debug_shadow_add(
        &mut self,
        posting: &Posting,
        units: &rustledger_core::Amount,
        date: rustledger_core::NaiveDate,
    ) {
        let result = self
            .unread_shadow
            .entry(posting.account.clone())
            .or_default()
            .add_with_total(
                Position::from_posting(units, posting.cost.as_deref(), date),
                posting_lot_total(posting, units),
            );
        rustledger_core::verify_assert!(
            FastPath::UnreadInventories,
            result.is_ok(),
            "an add skipped on {} would have failed ({result:?}): \
             UnreadInventories' magnitude bound is unsound",
            posting.account
        );
    }

    /// The total a reduction states under `use_total_cost_lot_matching`, when
    /// the option is on and the reduction is one it governs: a total-only
    /// spec (beancount#1055's `number_per == 0`), a lot-selecting method, and
    /// some units to divide the total over.
    ///
    /// `written` is the spec's number as written: a `{# T}` has been resolved
    /// to its per-unit by the time the reduction is matched.
    ///
    /// AVERAGE and NONE select no lot by cost, and `{*}` is an operation on
    /// the pool rather than a lot to name, so they book as without the option.
    fn stated_total(
        &self,
        written: Option<rustledger_core::CostNumber>,
        spec: &CostSpec,
        units: &rustledger_core::Amount,
        method: BookingMethod,
    ) -> Option<Decimal> {
        if !self.total_cost_lot_matching
            || spec.merge
            || units.number.is_zero()
            || !matches!(
                method,
                BookingMethod::Strict
                    | BookingMethod::StrictWithSize
                    | BookingMethod::Fifo
                    | BookingMethod::Lifo
                    | BookingMethod::Hifo
            )
        {
            return None;
        }
        match written? {
            rustledger_core::CostNumber::Total { value } => Some(value),
            rustledger_core::CostNumber::Compound { per_unit, total } if per_unit.is_zero() => {
                Some(total)
            }
            _ => None,
        }
    }

    /// Register the booking method for a specific account.
    ///
    /// Call this for each `open` directive *before* booking transactions for
    /// that account, so the engine uses the per-account method (e.g. FIFO,
    /// LIFO, NONE) rather than the engine-wide default. Subsequent calls
    /// overwrite the previous method for the account.
    pub fn set_account_method(&mut self, account: rustledger_core::Account, method: BookingMethod) {
        self.account_methods.insert(account, method);
    }

    /// An engine for realizing a booked ledger: `default` for accounts that
    /// declare no method, and each `open`'s declared method for its own.
    ///
    /// `default` must be the ledger's effective method (the loader's
    /// `Ledger::booking_method`), not [`Self::new`]'s FIFO: under a global
    /// `option "booking_method" "NONE"`, a sale at a cost no lot has is booked
    /// as an augmentation, and a FIFO or STRICT replay reads it as a reduction
    /// and fails (#2386). The one constructor for every such consumer, so
    /// they cannot drift apart again.
    #[must_use]
    pub fn for_ledger<'a, I>(default: BookingMethod, directives: I) -> Self
    where
        I: IntoIterator<Item = &'a rustledger_core::Directive>,
    {
        let mut engine = Self::with_method(default);
        engine.register_account_methods(directives);
        engine
    }

    /// Replay, as booked, every transaction of `directives` dated before
    /// `date`, so the inventories are each account's holding at the start of
    /// `date`.
    ///
    /// What a summary of the ledger before a date is built from: BQL's
    /// `FROM ... OPEN ON` and the date window's clamp
    /// (`rustledger_ops::clamp`, behind `rledger report --from` and the FFI
    /// component's clamp) both realize the earlier history through here, on
    /// an engine from [`Self::for_ledger`]. Realized rather than summed, so
    /// an AVERAGE account opens with the one pooled lot it holds, where a
    /// plain sum leaves each reduction booked at the pooled cost as a lot of
    /// its own (#1985).
    ///
    /// # Errors
    ///
    /// The first [`BookingError`] a transaction's replay reports.
    pub fn replay_transactions_before<'a, I>(
        &mut self,
        directives: I,
        date: rustledger_core::NaiveDate,
    ) -> Result<(), BookingError>
    where
        I: IntoIterator<Item = &'a rustledger_core::Directive>,
    {
        for directive in directives {
            if let rustledger_core::Directive::Transaction(txn) = directive
                && txn.date < date
            {
                self.replay_transaction_as_booked(txn)?;
            }
        }
        Ok(())
    }

    /// Scan a sequence of directives and register any per-account booking
    /// methods found on `open` directives. Open directives whose booking
    /// method is absent or fails to parse are silently ignored (they fall
    /// back to the engine-wide default).
    ///
    /// This is a convenience wrapper around [`Self::set_account_method`] for
    /// the common pipeline pattern of scanning all directives once before
    /// the booking loop. Call this before booking any transactions so the
    /// engine uses each account's declared method rather than the
    /// engine-wide default for every account.
    pub fn register_account_methods<'a, I>(&mut self, directives: I)
    where
        I: IntoIterator<Item = &'a rustledger_core::Directive>,
    {
        for directive in directives {
            if let rustledger_core::Directive::Open(open) = directive
                && let Some(method_str) = &open.booking
                && let Ok(method) = method_str.parse::<BookingMethod>()
            {
                self.set_account_method(open.account.clone(), method);
            }
        }
    }

    /// Resolve the booking method for an account, falling back to the
    /// engine-wide default if not registered.
    fn method_for(&self, account: &rustledger_core::Account) -> BookingMethod {
        self.account_methods
            .get(account)
            .copied()
            .unwrap_or(self.booking_method)
    }

    /// Get the inventory for an account.
    #[must_use]
    pub fn inventory(&self, account: &rustledger_core::Account) -> Option<&Inventory> {
        self.held(account)
    }

    /// A snapshot of an account's inventory that costs a refcount bump.
    ///
    /// The engine keeps mutating; this hands back the state as of now, without
    /// copying the lots. The copy happens later and only if it has to — the
    /// next mutation of this account finds the `Arc` shared and clones once
    /// (`Arc::make_mut`). A caller that drops the snapshot before then, such as
    /// a query filter that reads the balance and moves on, causes no copy at
    /// all (#2086).
    #[must_use]
    pub fn inventory_snapshot(
        &self,
        account: &rustledger_core::Account,
    ) -> Option<std::sync::Arc<Inventory>> {
        debug_assert!(
            !self.skips(account),
            "a snapshot of {account}, whose inventory this engine skips"
        );
        self.inventories.get(account).map(std::sync::Arc::clone)
    }

    /// Consume the engine and return its realized per-account inventories.
    ///
    /// After [`apply`](Self::apply)ing a booked directive stream, this is the
    /// canonical realization — each account's `Inventory` carries its lots at
    /// cost, with reductions already matched (FIFO/LIFO/etc. per the account's
    /// booking method). Callers that render balances (reports, holdings) read
    /// this rather than re-summing postings, so cost is retained and lot
    /// matching is the engine's, not a re-implementation.
    #[must_use]
    pub fn into_inventories(self) -> FxHashMap<rustledger_core::Account, Inventory> {
        debug_assert!(
            self.unread.is_none(),
            "asked for every inventory of an engine that keeps none for the accounts \
             booking never reads (with_unread_inventories)"
        );
        self.inventories
            .into_iter()
            .map(|(account, inv)| {
                // Unwrap when this engine holds the only reference, which is
                // the normal case; a caller still holding a snapshot pays for
                // the copy it kept alive.
                (
                    account,
                    std::sync::Arc::try_unwrap(inv).unwrap_or_else(|shared| (*shared).clone()),
                )
            })
            .collect()
    }

    /// Consume the engine and return each account's inventory as it is
    /// PRESENTED: [`into_inventories`](Self::into_inventories), with every
    /// AVERAGE account shown as its pools ([`present_inventory`]).
    ///
    /// For callers that SHOW balances (`BALANCES`, `report balances`):
    /// booking merges an AVERAGE account's lots only when a sale runs, so the
    /// raw realization lists separate lots before the first sale and a pool
    /// after it (#2543). Callers that need the dated lots underneath, such
    /// as a gains computation, read [`into_inventories`](Self::into_inventories).
    ///
    /// # Errors
    ///
    /// [`rustledger_core::OverflowError`] when a pool sums outside `Decimal`'s
    /// range; a presented total must not be a clamped one (#1863).
    pub fn into_presented_inventories(
        self,
    ) -> Result<FxHashMap<rustledger_core::Account, Inventory>, rustledger_core::OverflowError>
    {
        let methods: FxHashMap<rustledger_core::Account, BookingMethod> = self
            .inventories
            .keys()
            .map(|account| (account.clone(), self.method_for(account)))
            .collect();
        let mut inventories = self.into_inventories();
        for (account, inventory) in &mut inventories {
            present_inventory(methods[account], inventory)?;
        }
        Ok(inventories)
    }

    /// The booking method `account` books with: its `open`'s, else the
    /// engine's default. The method [`present_inventory`] presents it by.
    #[must_use]
    pub fn account_method(&self, account: &rustledger_core::Account) -> BookingMethod {
        self.method_for(account)
    }

    /// Borrow the realized per-account inventories without consuming the engine.
    ///
    /// The borrowing counterpart to [`into_inventories`](Self::into_inventories),
    /// for callers that must read the realization *mid-walk* and keep applying —
    /// e.g. snapshotting portfolio value at successive dates in one forward pass
    /// (`rustledger-returns`' single-pass TWR). Iteration order is the underlying
    /// `FxHashMap`'s (unspecified); collect into a `BTreeMap` if a stable order
    /// matters.
    // (No `#[must_use]`: the returned `impl Iterator` already carries it.)
    pub fn inventories(&self) -> impl Iterator<Item = (&rustledger_core::Account, &Inventory)> {
        debug_assert!(
            self.unread.is_none(),
            "asked for every inventory of an engine that keeps none for the accounts \
             booking never reads (with_unread_inventories)"
        );
        self.inventories
            .iter()
            .map(|(account, inv)| (account, inv.as_ref()))
    }

    /// Book a transaction: fill in empty cost specs and calculate gains.
    ///
    /// This does NOT modify the internal inventories - call `apply` for that.
    ///
    /// When a reduction matches multiple lots (e.g., selling shares that were purchased
    /// across multiple buy transactions), the posting is expanded into multiple postings,
    /// one for each matched lot. This matches Python beancount's behavior.
    ///
    /// A cost spec written without a currency (`{}`) takes the one beancount's
    /// rule gives it before any lot is matched (#2571): see
    /// `resolve_elided_currencies` in the `interpolate` module. A units number
    /// written without a currency is not resolved here; the booking entry
    /// points ([`Self::book_interpolate_apply`]) resolve it first.
    pub fn book(&self, txn: &Transaction) -> Result<BookedTransaction, BookingError> {
        if !txn.postings.iter().any(|p| p.cost.is_some()) {
            return self.book_with(txn, &crate::interpolate::ElidedCosts::default());
        }
        let costs =
            crate::interpolate::resolve_elided_currencies(txn, |account| self.held(account)).costs;
        self.book_with(txn, &costs)
    }

    /// The accounts of `txn` that need a working inventory while it is booked:
    /// those with MORE THAN ONE reducing posting, deduplicated, in posting
    /// order.
    ///
    /// The working inventory exists so a second posting on the same account
    /// sees what the first one took; with a single posting nothing ever reads
    /// the mutation back, and `Inventory::try_reduce` answers from `&self`
    /// without copying (it stopped being `self.clone().reduce(..)` in #2061).
    ///
    /// The gate must stay in step with the reduction path's own gate
    /// (`Complete` units + a cost spec). If it ever drifts toward MORE
    /// accounts, the result is only wasted work; drifting toward fewer would
    /// silently drop a second posting's view of the first, which is what
    /// `two_reducing_postings_on_one_account_*` pins.
    ///
    /// Counted only when two postings could need one: no account has two
    /// reducing postings in a transaction with fewer than two, which is nearly
    /// every transaction, so those skip building the count map.
    fn accounts_reduced_more_than_once(
        txn: &Transaction,
    ) -> SmallVec<[&rustledger_core::Account; 1]> {
        let may_reduce = |posting: &Posting| {
            matches!(posting.units, Some(IncompleteAmount::Complete(_))) && posting.cost.is_some()
        };
        let mut accounts = SmallVec::new();
        if txn
            .postings
            .iter()
            .filter(|p| may_reduce(p))
            .nth(1)
            .is_none()
        {
            return accounts;
        }
        let mut reducing_postings: FxHashMap<&rustledger_core::Account, usize> =
            FxHashMap::with_capacity_and_hasher(txn.postings.len(), Default::default());
        for posting in &txn.postings {
            if may_reduce(posting) {
                *reducing_postings.entry(&posting.account).or_default() += 1;
            }
        }
        for posting in &txn.postings {
            if reducing_postings
                .get(&posting.account)
                .is_some_and(|n| *n > 1)
                && !accounts.contains(&&posting.account)
            {
                accounts.push(&posting.account);
            }
        }
        accounts
    }

    /// [`Self::book`], with the currencies of the cost specs written without
    /// one already resolved from the transaction as written (`cost_currencies`,
    /// by posting index).
    ///
    /// Each account reduced more than once books against a COPY of its
    /// inventory, as `&self` cannot do otherwise. The booking pipeline, which
    /// holds `&mut self`, goes through [`Self::book_with_live`] instead.
    fn book_with(
        &self,
        txn: &Transaction,
        cost_currencies: &crate::interpolate::ElidedCosts,
    ) -> Result<BookedTransaction, BookingError> {
        let mut working_inventories: FxHashMap<rustledger_core::Account, Inventory> =
            FxHashMap::default();
        for account in Self::accounts_reduced_more_than_once(txn) {
            if let Some(inv) = self.held(account) {
                working_inventories.insert(account.clone(), inv.clone());
            }
        }
        self.book_with_working(txn, cost_currencies, &mut working_inventories)
    }

    /// [`Self::book_with`] without the copies: each account reduced more than
    /// once books against its LIVE inventory inside a scratch session
    /// ([`Inventory::begin_scratch`]), which puts the inventory back exactly
    /// as it was when booking returns, whether it succeeded or not.
    ///
    /// The copy was O(lots) per such transaction, and on a STRICT ledger that
    /// is most sales: STRICT refuses to guess, so a sale spanning two lots is
    /// written as one posting per lot, `{cost, date}` each, all on one
    /// account. Copying that account's lots for every such sale was a third
    /// of `rledger check` on the booking benchmark's 10K STRICT ledger, and
    /// what made STRICT 2.5x slower than FIFO there.
    ///
    /// Same answers as the copy: the session reduces the same lots in the
    /// same order, and nothing reads the inventory while it is moved out of
    /// the engine (every read in [`Self::book_with_working`] asks the working
    /// map first). An inventory a caller holds a snapshot of (its `Arc` is
    /// shared), or one that cannot host a session, is copied as before.
    fn book_with_live(
        &mut self,
        txn: &Transaction,
        cost_currencies: &crate::interpolate::ElidedCosts,
    ) -> Result<BookedTransaction, BookingError> {
        let mut working_inventories: FxHashMap<rustledger_core::Account, Inventory> =
            FxHashMap::default();
        // The accounts whose live inventory was moved into the working map,
        // to be put back below.
        let mut moved: SmallVec<[rustledger_core::Account; 1]> = SmallVec::new();
        let accounts = Self::accounts_reduced_more_than_once(txn);
        if accounts.is_empty() {
            return self.book_with_working(txn, cost_currencies, &mut working_inventories);
        }
        for account in accounts {
            if self.held(account).is_none() {
                continue;
            }
            let Some(slot) = self.inventories.get_mut(account) else {
                continue;
            };
            let inv = if let Some(live) = std::sync::Arc::get_mut(slot) {
                if self.scratch_sessions && live.begin_scratch() {
                    // Moved out by `take`, which leaves an empty inventory
                    // in the engine (no allocation) that nothing reads
                    // meanwhile.
                    moved.push(account.clone());
                    std::mem::take(live)
                } else {
                    live.clone()
                }
            } else {
                (**slot).clone()
            };
            working_inventories.insert(account.clone(), inv);
        }
        let booked = self.book_with_working(txn, cost_currencies, &mut working_inventories);
        for account in moved {
            let mut inv = working_inventories
                .remove(&account)
                .expect("a moved inventory stays in the working map");
            inv.end_scratch();
            let slot = self
                .inventories
                .get_mut(&account)
                .and_then(std::sync::Arc::get_mut)
                .expect("nothing shares an inventory while booking holds it");
            *slot = inv;
        }
        booked
    }

    /// The body of [`Self::book_with`] and [`Self::book_with_live`]: books
    /// `txn`, reducing `working_inventories` for the accounts it holds (each
    /// reduced more than once, see [`Self::accounts_reduced_more_than_once`])
    /// and previewing against the engine's inventories for every other.
    fn book_with_working(
        &self,
        txn: &Transaction,
        cost_currencies: &crate::interpolate::ElidedCosts,
        working_inventories: &mut FxHashMap<rustledger_core::Account, Inventory>,
    ) -> Result<BookedTransaction, BookingError> {
        // Fast path: if no postings have cost specs, no booking is needed.
        // This avoids expensive inventory cloning for simple transactions.
        let has_cost_specs = txn.postings.iter().any(|p| p.cost.is_some());
        if !has_cost_specs {
            return Ok(BookedTransaction {
                transaction: txn.clone(),
                gains: Vec::new(),
                booked_indices: Vec::new(),
                unpriced: Vec::new(),
            });
        }

        let mut result = txn.clone();
        let mut gains = Vec::new();
        // The lots reduced without a sale price, classified once the
        // transaction is interpolated (`crate::disposal`, #3358).
        let mut unpriced: Vec<crate::disposal::UnpricedLot> = Vec::new();
        // The postings whose costs this fills in, in posting order. A posting
        // is visited once, so it is pushed at most once, and only while it is
        // the one being visited: "was THIS posting booked" is a look at the
        // last entry. Every scratch collection below starts empty and
        // allocates only when written, because most transactions write none
        // of them: a `with_capacity` hash set, two hash maps and a `Vec` cost four
        // allocations per cost-bearing transaction, about 10M instructions of
        // `rledger check` on the 10,000-transaction `investment` shape.
        let mut booked_indices: Vec<usize> = Vec::new();
        // Track posting expansions: (original_idx, expanded_postings)
        let mut expansions: Vec<(usize, Vec<rustledger_core::Spanned<Posting>>)> = Vec::new();

        // First pass: identify postings that need lot matching (reductions)
        for (idx, posting) in txn.postings.iter().enumerate() {
            // A `{*}` whose units are elided never reaches the lot matching
            // below: interpolation solves the units only after booking, and
            // `apply` then re-ran the merge unchecked (a buy booked a plain
            // lot; a wrong stated cost surfaced as a misleading #2068
            // "applied against different inventory" error). The merge and
            // the check of its spec both need the units, so they must be
            // written (#2418).
            if let Some(spec) = posting.cost.as_deref()
                && spec.merge
                && !matches!(posting.units, Some(IncompleteAmount::Complete(_)))
            {
                let currency = posting
                    .units
                    .as_ref()
                    .and_then(IncompleteAmount::currency)
                    .unwrap_or("?");
                return Err(convert_core_booking_error(
                    rustledger_core::BookingError::MergeSpecMismatch {
                        currency: currency.into(),
                        detail: rustledger_core::MergeSpecMismatch::UnitsElided,
                    },
                    &posting.account,
                ));
            }
            // Check if this is a reduction with a cost spec
            if let Some(IncompleteAmount::Complete(units)) = &posting.units
                && let Some(cost_spec) = &posting.cost
            {
                // A cost spec written without a currency takes the one
                // beancount's categorization gives it, before anything below
                // reads the spec: the lot match, the reduction-or-augmentation
                // question and the augmentation's fill-in (#2571). Matching
                // `{}` as a wildcard sold a EUR lot for USD cash and booked a
                // "gain" in two currencies with no rate between them.
                let mut filled_currency = cost_spec
                    .currency
                    .is_none()
                    .then(|| {
                        cost_currencies
                            .costs
                            .iter()
                            .find(|(i, _)| *i == idx)
                            .map(|(_, c)| c.clone())
                    })
                    .flatten();
                // A sale whose only other group is its own commodity reads the
                // account instead; asked of the spec as the sale would fill
                // it, since the reduction question needs a per-unit cost's
                // currency (see `ElidedCosts::reduction_overrides`).
                if cost_spec.currency.is_none()
                    && let Some((_, alternative)) = cost_currencies
                        .reduction_overrides
                        .iter()
                        .find(|(i, _)| *i == idx)
                {
                    let probe = CostSpec {
                        currency: alternative.clone(),
                        ..(**cost_spec).clone()
                    };
                    let sells = working_inventories
                        .get(&posting.account)
                        .or_else(|| self.held(&posting.account))
                        .is_some_and(|inv| {
                            inv.is_booking_reduction(
                                units,
                                Some(&probe),
                                self.method_for(&posting.account),
                            )
                        });
                    if sells {
                        filled_currency.clone_from(alternative);
                    }
                }
                let filled_owned;
                let cost_spec: &CostSpec = if let Some(currency) = &filled_currency {
                    filled_owned = CostSpec {
                        currency: Some(currency.clone()),
                        ..(**cost_spec).clone()
                    };
                    result.postings[idx].cost = Some(Box::new(filled_owned.clone()));
                    &filled_owned
                } else {
                    cost_spec
                };
                // A reduction priced in another currency than its cost has no
                // computable gain: the price says what the units fetched in
                // one currency, the lot what they cost in another, and nothing
                // relates the two, so the sale is not booked (#2571): a
                // reduction is refused below once it is known to be one, and a
                // sale that is not a reduction just after. Beancount books it;
                // its parser, and ours, report the posting as an error first
                // ("Cost and price currencies must match"). A purchase is not
                // refused here: it disposes of nothing, so no gain is computed
                // from the two, and the parser has reported it for a ledger
                // file; booking alone (a plugin's or an API caller's
                // transaction) books its lot.
                let price_currency: Option<&str> = posting
                    .price
                    .as_ref()
                    .and_then(|p| p.amount.as_ref())
                    .and_then(IncompleteAmount::currency);
                let mismatch = || match (&cost_spec.currency, price_currency) {
                    (Some(cost), Some(price)) if cost.as_str() != price => {
                        Some(BookingError::CostPriceCurrencyMismatch {
                            account: posting.account.clone(),
                            cost: cost.clone(),
                            price: price.into(),
                        })
                    }
                    _ => None,
                };
                // A sale that is not a reduction disposes all the same: one
                // under NONE, or one opening a short. Its gain absorbs both
                // currencies just as a reduction's does (#2571 review).
                if units.number.is_sign_negative()
                    && let Some(e) = mismatch()
                {
                    return Err(e);
                }
                // Normalize compound `{a # b}` up front (#1700): both the
                // reduction path (which uses the spec as a lot-match filter
                // via `per_unit()`) and apply() (which re-reduces from the
                // BOOKED posting) need a resolved per-unit — the raw
                // Compound form deliberately exposes neither component as
                // an effective value. Combined total N*a + b is preserved
                // exactly for residual math, same as the {{T}} conversion.
                // As written, for the `{*}` check below: normalizing folds a
                // compound cost into one total and loses the precision each
                // part was written to (#2398).
                let written_number = cost_spec.number;
                let normalized_compound: Option<CostSpec> = match cost_spec.number {
                    Some(rustledger_core::CostNumber::Compound { per_unit, total })
                        if !units.number.is_zero() =>
                    {
                        // Checked (#1863): `N*a + b` for a compound cost is a
                        // product of two user-supplied numbers, so it leaves
                        // `Decimal`'s range on inputs well inside it. This is
                        // the ONE reachable site the first pass of the fix
                        // missed — the sweep that was supposed to catch it ran
                        // against a wrongly-assigned binary path and silently
                        // tested nothing.
                        let combined = units
                            .number
                            .abs()
                            .checked_mul(per_unit)
                            .and_then(|v| v.checked_add(total))
                            .ok_or_else(|| {
                                cost_overflow(&posting.account, cost_spec.currency.as_ref(), units)
                            })?;
                        // The per-unit from the shared `a + b/N`, NOT
                        // `combined / N`. `combined` is fine as the total it
                        // is — a final value, correctly rounded — but as the
                        // dividend of a per-unit it is an intermediate product
                        // `checked_mul` rounded to 28 places without failing:
                        // `1e-11` units at `{1e-18 # 0}` made it zero and
                        // booked a per-unit cost of `0` for `1e-18` (#2351).
                        // This site was a copy of `CostSpec::resolve`'s logic
                        // that had drifted into the unsafe form.
                        let combined_per_unit = rustledger_core::CostNumber::compound_per_unit(
                            per_unit,
                            total,
                            units.number,
                        )
                        .ok_or_else(|| {
                            per_unit_failure(
                                &posting.account,
                                cost_spec.currency.as_ref(),
                                units,
                                combined,
                            )
                        })?;
                        // `try_new`, not `new`: see the underflow case at
                        // the head of this file's sibling site in
                        // `interpolate.rs` (#2340) — a successful division
                        // can still produce a per-unit that cannot
                        // reproduce the total.
                        let booked = rustledger_core::BookedCost::try_new(
                            combined_per_unit,
                            combined,
                            units.number,
                        )
                        .map_err(|_| {
                            cost_overflow(&posting.account, cost_spec.currency.as_ref(), units)
                        })?;
                        Some(CostSpec {
                            number: Some(rustledger_core::CostNumber::PerUnitFromTotal(booked)),
                            currency: cost_spec.currency.clone(),
                            // Date deliberately NOT defaulted to txn.date
                            // here: on a REDUCTION the spec date is a lot
                            // match FILTER (injecting the sell date would
                            // match nothing); on an augmentation the lot's
                            // acquisition date defaults via resolve()'s
                            // date parameter as for plain {N} specs.
                            date: cost_spec.date,
                            label: cost_spec.label.clone(),
                            merge: cost_spec.merge,
                        })
                    }
                    _ => None,
                };
                let normalized_owned;
                let cost_spec = if let Some(normalized) = normalized_compound {
                    result.postings[idx].cost = Some(Box::new(normalized.clone()));
                    normalized_owned = normalized;
                    &normalized_owned
                } else {
                    cost_spec
                };
                // Check if this is a reduction (units have opposite sign of inventory)
                // This handles both:
                // - Selling long positions (negative units, positive inventory)
                // - Closing short positions (positive units, negative inventory)
                // Whether a `{*}` on this posting ran its merge, which only
                // the reduction branch below does (#2418).
                let mut merged = false;
                // The decision itself, recorded on the booked posting below
                // and read by every consumer that realizes it (#2390). An
                // account holding nothing yet is augmented.
                let mut is_reduction = false;
                if let Some(inv) = working_inventories
                    .get(&posting.account)
                    .or_else(|| self.held(&posting.account))
                {
                    // Check if these units reduce existing cost-bearing inventory lots.
                    // Only positions with a cost basis are considered; simple (no-cost)
                    // positions are ignored to avoid misclassifying augmentations.
                    //
                    // Under `option "booking_method" "NONE"` (issue #1182),
                    // reduction matching is skipped entirely: NONE means
                    // "accumulate positions without booking against
                    // existing lots." Otherwise the booker would replace
                    // the user-written `{{ total }}` cost spec with a
                    // FIFO-matched per-unit (line ~282 below), and the
                    // residual calculation downstream would weigh the
                    // posting by the matched lots' costs instead of the
                    // user's stated total — producing a phantom
                    // E3001 imbalance for ledgers that round-trip
                    // cleanly through Python beancount.
                    // The canonical predicate, not a re-derivation of it: it
                    // carries the NONE gate and the #2384 own-side exception,
                    // and `apply`, the validator and the query replay ask the
                    // same one.
                    //
                    // Asked with the cost currency this posting will be booked
                    // with, filled in the way the augmentation branch below
                    // fills it. `apply` asks again of the booked posting; a
                    // missing currency is a wildcard here and a fixed one
                    // there, so classifying `{102}` against a 102 EUR lot and
                    // then booking it as `{102 USD}` made the two disagree
                    // (#2384 review). Only the classification sees the filled
                    // currency; the reduction below still matches as written.
                    let method = self.method_for(&posting.account);
                    let classify_spec;
                    // Nothing to fill for a spec naming no per-unit cost
                    // either: the own-side rule never applies to one, and `{}`
                    // is how most sales are written, so it must stay cheap.
                    let classify_as = if cost_spec.currency.is_some()
                        || cost_spec.number.and_then(|n| n.per_unit()).is_none()
                    {
                        cost_spec
                    } else {
                        classify_spec = CostSpec {
                            currency: inferred_cost_currency(posting, cost_spec, txn),
                            ..cost_spec.clone()
                        };
                        &classify_spec
                    };
                    is_reduction = inv.is_booking_reduction(units, Some(classify_as), method);

                    if is_reduction && let Some(e) = mismatch() {
                        return Err(e);
                    }
                    // A sale whose cost currency no step of the rule resolves
                    // (other postings in several currencies, lots in several
                    // cost currencies) is refused, as beancount refuses it,
                    // unless every other posting is an auto-posting: then
                    // nothing names a currency, the account's method picks the
                    // lot, and the auto-postings absorb what it cost
                    // (compatibility.md, Known Differences 17). A wildcard
                    // beside USD cash sold a EUR lot for a gain in two
                    // currencies (#2571 review).
                    if is_reduction
                        && cost_spec.currency.is_none()
                        && txn
                            .postings
                            .iter()
                            .enumerate()
                            .any(|(j, other)| j != idx && other.units.is_some())
                    {
                        let mut candidates: Vec<&str> = inv
                            .positions()
                            .filter(|p| !p.is_empty())
                            .filter_map(|p| p.cost.as_ref().map(|c| c.currency.as_str()))
                            .collect();
                        candidates.sort_unstable();
                        candidates.dedup();
                        return Err(BookingError::Interpolation(
                            InterpolationError::AmbiguousInferredCostCurrency {
                                candidates: candidates.join(", "),
                            },
                        ));
                    }

                    if is_reduction {
                        // Use reduce (not try_reduce) to actually update the working inventory.
                        // This ensures subsequent postings in the same transaction see
                        // the updated inventory state (e.g., after first posting exhausts a lot).
                        //
                        // Booking errors (ambiguous match, no matching lot, insufficient
                        // units) are propagated so callers see them once. The full
                        // pipeline path in `rustledger check` filters failed transactions
                        // out of the validator's input to avoid double-reporting against
                        // the validator's independent lot-matching pass.
                        // (`method` is resolved above next to the NONE-method gate.)
                        // Mutate the working copy when we made one, so a
                        // later posting on this account sees the reduction.
                        // Otherwise preview against the live inventory:
                        // nothing reads the mutation back, and this way
                        // nothing was copied to produce it. Both call the
                        // same planner inside `Inventory`.
                        // A `{{T}}` reduction names its lot by the total, so match on T/|units|.
                        // `CostSpec::matches` filters on `per_unit()`, which `CostNumber::Total`
                        // does not have: left as-is the spec matches any lot in the currency,
                        // and a wrong total books silently (#2325). The date stays a filter.
                        let total_filter;
                        let match_spec: &CostSpec = match cost_spec.number {
                            Some(rustledger_core::CostNumber::Total { value: total })
                                if !units.number.is_zero() =>
                            {
                                // Divided as the augmentation below divides
                                // it (`py_div`, #2652), so the filter names
                                // the per-unit the lot was booked at.
                                let per_unit = rustledger_core::py_div(total, units.number.abs())
                                    .ok_or_else(|| {
                                    per_unit_failure(
                                        &posting.account,
                                        cost_spec.currency.as_ref(),
                                        units,
                                        total,
                                    )
                                })?;
                                // `try_new`, not `new` (#2340).
                                let booked = rustledger_core::BookedCost::try_new(
                                    per_unit,
                                    total,
                                    units.number,
                                )
                                .map_err(|_| {
                                    cost_overflow(
                                        &posting.account,
                                        cost_spec.currency.as_ref(),
                                        units,
                                    )
                                })?;
                                total_filter = CostSpec {
                                    number: Some(rustledger_core::CostNumber::PerUnitFromTotal(
                                        booked,
                                    )),
                                    ..cost_spec.clone()
                                };
                                &total_filter
                            }
                            _ => cost_spec,
                        };
                        // A lot missing only in the currency the spec was
                        // GIVEN gets its own message: "no matching lot"
                        // beside lots the author can see reads as a bug.
                        let no_lot_in_filled = |currency: &rustledger_core::Currency| {
                            BookingError::NoLotInInferredCostCurrency {
                                account: posting.account.clone(),
                                commodity: units.currency.clone(),
                                cost: currency.clone(),
                            }
                        };
                        // The pool an AVERAGE sale stating a cost draws from,
                        // summed exactly before the sale changes it (#2603).
                        // `{*}` states its claim in `check_merge_spec` below.
                        let average_claim = written_number
                            .filter(|_| method == BookingMethod::Average && !cost_spec.merge);
                        let average_pool = average_claim.and_then(|_| {
                            working_inventories
                                .get(&posting.account)
                                .or_else(|| self.held(&posting.account))
                                .and_then(|inv| inv.reduction_pool_exact(units))
                        });
                        // `use_total_cost_lot_matching` (experimental,
                        // beancount#1055): a total-only reduction names its
                        // lot at the precision its total is written to, the
                        // closest of several, and the method picks among a
                        // tie. Narrowed to those lots' costs rather than to
                        // `match_spec`'s exact `T / |units|`, which a total
                        // rounded to the cent over fractional units need not
                        // equal. `None` when the option is off: nothing here
                        // runs, and the reduction books as it always has.
                        let stated_total =
                            self.stated_total(written_number, cost_spec, units, method);
                        // The spec without its number (the costs narrow the
                        // number; its currency, date and label still filter),
                        // and the costs of the lots it may draw from.
                        let stated: Option<(CostSpec, SmallVec<[Decimal; 2]>)> =
                            stated_total.map(|total| {
                                let spec = CostSpec {
                                    number: None,
                                    ..cost_spec.clone()
                                };
                                let costs = working_inventories
                                    .get(&posting.account)
                                    .or_else(|| self.held(&posting.account))
                                    .map_or_default(|inv| {
                                        inv.stated_total_lot_costs(units, &spec, total)
                                    });
                                (spec, costs)
                            });
                        let booking_result = match (
                            working_inventories.get_mut(&posting.account),
                            stated.as_ref(),
                        ) {
                            (Some(working), None) => {
                                working.reduce(units, Some(match_spec), method)
                            }
                            (Some(working), Some((spec, costs))) => {
                                working.reduce_among(units, Some(spec), method, costs)
                            }
                            // Indexing cannot panic here: reaching this arm
                            // means the enclosing `if let` bound `inv` from
                            // its `self.inventories` branch, so the account is
                            // present.
                            (None, None) => self.inventories[&posting.account].try_reduce(
                                units,
                                Some(match_spec),
                                method,
                            ),
                            (None, Some((spec, costs))) => self.inventories[&posting.account]
                                .try_reduce_among(units, Some(spec), method, costs),
                        }
                        .map_err(|e| match (&e, &filled_currency) {
                            // Only when the currency is what excluded the lots:
                            // a wrong number or date beside the right currency
                            // is the ordinary "no matching lot".
                            (
                                rustledger_core::BookingError::NoMatchingLot { .. },
                                Some(currency),
                            ) if working_inventories
                                .get(&posting.account)
                                .or_else(|| self.held(&posting.account))
                                .is_some_and(|inv| match stated_total.zip(stated.as_ref()) {
                                    None => {
                                        let wildcard = CostSpec {
                                            currency: None,
                                            ..match_spec.clone()
                                        };
                                        inv.try_reduce(units, Some(&wildcard), method).is_ok()
                                    }
                                    Some((total, (spec, _))) => {
                                        let wildcard = CostSpec {
                                            currency: None,
                                            ..spec.clone()
                                        };
                                        let costs =
                                            inv.stated_total_lot_costs(units, &wildcard, total);
                                        !costs.is_empty()
                                            && inv
                                                .try_reduce_among(
                                                    units,
                                                    Some(&wildcard),
                                                    method,
                                                    &costs,
                                                )
                                                .is_ok()
                                    }
                                }) =>
                            {
                                no_lot_in_filled(currency)
                            }
                            _ => convert_core_booking_error(e, &posting.account),
                        })?;
                        // The ordered methods filter lots by the spec's
                        // currency, so this only ever fires for the two that
                        // pool the account instead, AVERAGE and `{*}`: their
                        // pool ignores the spec, and a pool held in EUR would
                        // be sold for the USD the categorization gave a `{}`,
                        // or the USD written in `{USD} @ 13 USD`, booking a
                        // gain across two currencies (#2571). A currency
                        // written on a `{*}` is the claim `check_merge_spec`
                        // reports in its own words.
                        let claimed = filled_currency.as_ref().or(if cost_spec.merge {
                            None
                        } else {
                            cost_spec.currency.as_ref()
                        });
                        if let Some(currency) = claimed
                            && booking_result
                                .matched
                                .iter()
                                .filter_map(|m| m.cost.as_ref())
                                .any(|cost| cost.currency != *currency)
                        {
                            return Err(if filled_currency.is_some() {
                                no_lot_in_filled(currency)
                            } else {
                                convert_core_booking_error(
                                    rustledger_core::BookingError::NoMatchingLot {
                                        currency: units.currency.clone(),
                                        cost_spec: cost_spec.clone(),
                                    },
                                    &posting.account,
                                )
                            });
                        }
                        // Only here: `apply`, the validator and the query
                        // replay see the BOOKED posting, whose cost is the
                        // pool's own by then, and a filtered replay builds a
                        // different pool on purpose (#1985). The same holds
                        // for an AVERAGE sale's stated cost (#2603).
                        if let (Some(written), Some(pool), Some(cost)) = (
                            average_claim,
                            average_pool.as_ref(),
                            booking_result.matched.first().and_then(|m| m.cost.as_ref()),
                        ) {
                            check_average_spec(written, units, pool, &cost.currency)
                                .map_err(|e| convert_core_booking_error(e, &posting.account))?;
                        }
                        if cost_spec.merge {
                            check_merge_spec(cost_spec, written_number, units, &booking_result)
                                .map_err(|e| convert_core_booking_error(e, &posting.account))?;
                            merged = true;
                        }
                        {
                            // Check if multiple lots were matched
                            if booking_result.matched.len() > 1 {
                                // Expand single posting into multiple postings
                                let mut expanded = Vec::new();
                                for (lot, matched_pos) in booking_result.matched.iter().enumerate()
                                {
                                    let mut new_posting = posting.clone();
                                    // Set units to the matched portion with NEGATED sign
                                    // (matched_pos.units has the inventory sign, but we need
                                    // the reduction sign which is opposite)
                                    let expanded_units = rustledger_core::Amount::new(
                                        -matched_pos.units.number, // Negate: inventory→reduction
                                        matched_pos.units.currency.clone(),
                                    );
                                    // A total price (`@@`) is what the WHOLE sale
                                    // fetched, so a split posting must not keep it:
                                    // each would claim the whole total, and dividing
                                    // it by the split's own units later (in
                                    // `normalize_prices`) gives `total / lot units`,
                                    // twice the price for a sale split in two
                                    // (#2569). Beancount turns `@@` into a per-unit
                                    // price in its parser, before booking splits the
                                    // posting, so every split carries `total /
                                    // |units sold|`.
                                    if let Some(price) = split_posting_price(
                                        posting.price.as_deref(),
                                        units.number,
                                        matched_pos.units.number,
                                    ) {
                                        new_posting.price = Some(Box::new(price));
                                    }
                                    new_posting.units =
                                        Some(IncompleteAmount::Complete(expanded_units));
                                    new_posting.booking = BookingDecision::Reduce;
                                    // Set cost from the matched lot
                                    if let Some(cost) = &matched_pos.cost {
                                        new_posting.cost = Some(Box::new(CostSpec {
                                            number: Some(booked_cost_number(
                                                cost.number,
                                                booking_result
                                                    .matched_basis
                                                    .get(lot)
                                                    .copied()
                                                    .flatten(),
                                                -matched_pos.units.number,
                                            )),
                                            currency: Some(cost.currency.clone()),
                                            date: cost.date,
                                            label: cost.label.clone(),
                                            merge: false,
                                        }));
                                    }
                                    expanded.push(new_posting);
                                }
                                // STRICT books a multi-lot match only when it takes
                                // EVERY lot the spec matches, and `apply` re-selects
                                // each of these postings by its spec. A lot with no
                                // date (a `{*}` or AVERAGE pool) gets a spec whose
                                // missing date is a wildcard, so it also matches a
                                // dated lot at the same cost, and STRICT refuses the
                                // choice (#2378). Move it to just after the last such
                                // lot: by then they are gone and it is the only lot
                                // left at its cost. Only when one exists, so every
                                // sale that already applied keeps its posting order.
                                // The other methods re-select with the same ordering
                                // `book` used, so a wildcard date lands on the same
                                // lot there.
                                if matches!(
                                    method,
                                    BookingMethod::Strict | BookingMethod::StrictWithSize
                                ) {
                                    sell_undated_lots_after_their_dated_twins(&mut expanded);
                                }
                                expansions.push((idx, expanded));
                                booked_indices.push(idx);
                            } else if let Some(cost_basis) = &booking_result.cost_basis {
                                // Single lot match - update posting in place.
                                // Prefer the matched lot's exact stored cost to avoid
                                // rounding loss from `(take * c) / take` on full-precision
                                // total-cost lots (#2048).
                                let matched_pos = booking_result.matched.first();
                                // The `else` is reached when the matched position
                                // carries no cost of its own, and the quotient there
                                // is checked like the other three (#2327): it can
                                // leave `Decimal`'s range even though the basis and
                                // the units each sit inside it. `unwrap_or_else`
                                // cannot carry the error out of its closure, which is
                                // why this is an `if let` rather than that.
                                let matched_cost = if let Some(cost) =
                                    matched_pos.and_then(|p| p.cost.as_ref()).cloned()
                                {
                                    cost
                                } else {
                                    let per_unit = cost_basis
                                        .number
                                        .checked_div(units.number.abs())
                                        .ok_or_else(|| {
                                            cost_overflow(
                                                &posting.account,
                                                Some(&cost_basis.currency),
                                                units,
                                            )
                                        })?;
                                    Cost::new_calculated(per_unit, cost_basis.currency.clone())
                                };

                                // Update posting with filled cost. Carry the
                                // matched lot's label (as the date already is) so
                                // the reduction shares lot identity with its
                                // augmenting lot and nets against it — otherwise a
                                // labeled reduction leaves a phantom unlabeled
                                // negative lot in the holdings view (#1666).
                                // Booked at the lot's basis, exact when the
                                // sale empties a lot or pool whose total the
                                // inventory keeps (#2417, #2425).
                                //
                                // Under `use_total_cost_lot_matching` a sale
                                // that takes one lot weighs what it states:
                                // the lot's per-unit cost stays its identity,
                                // and the total as written is its weight
                                // (beancount#1055 keeps the reduction's
                                // `number_total`; a sale split over several
                                // lots keeps none, as there).
                                let booked_number = stated_total
                                    .and_then(|total| {
                                        rustledger_core::BookedCost::try_new_stated(
                                            matched_cost.number,
                                            total,
                                            units.number,
                                        )
                                        .ok()
                                    })
                                    .map_or_else(
                                        || {
                                            booked_cost_number(
                                                matched_cost.number,
                                                Some(cost_basis.number),
                                                units.number,
                                            )
                                        },
                                        rustledger_core::CostNumber::PerUnitFromTotal,
                                    );
                                result.postings[idx].cost = Some(Box::new(CostSpec {
                                    number: Some(booked_number),
                                    currency: Some(matched_cost.currency),
                                    date: matched_cost.date,
                                    label: matched_cost.label,
                                    // Carry `{*}` through to application (#2068).
                                    // Every other cost spec is a FILTER: it
                                    // selects among lots that already exist, so
                                    // booking can safely resolve it into the one
                                    // lot it picked. `{*}` is an OPERATION — it
                                    // merges the pool and only then reduces it.
                                    // Resolving it into the per-unit cost of the
                                    // pool it created names a lot that does not
                                    // exist until the merge has run, so `apply`
                                    // reported `No matching lot` for holdings the
                                    // account plainly had. The marker has to
                                    // survive so application re-runs the merge.
                                    merge: cost_spec.merge,
                                }));
                                booked_indices.push(idx);
                            }
                        }

                        // Realized capital gains, per matched lot. Iterating
                        // `matched` covers the single-lot AND multi-lot (expanded)
                        // cases uniformly, so a sale crossing several lots yields
                        // one disposal per lot, each with its own acquisition date
                        // and cost basis (the shape tax reporting needs). A
                        // reduction with a sale `@`price is recorded here; one
                        // without is kept as `unpriced` lots, for the pipeline to
                        // classify once interpolation has solved the rest of the
                        // transaction (a sale or a transfer, `crate::disposal`,
                        // #3358). A zero-unit reduction is degenerate — no
                        // proceeds to pro-rate — so it records no disposal
                        // (guards the `@@` division too).
                        let priced = posting.price.as_deref().and_then(|price| {
                            price
                                .amount
                                .as_ref()
                                .and_then(IncompleteAmount::as_amount)
                                .map(|amt| (price.kind, amt))
                        });
                        if !units.number.is_zero() {
                            let total_units = units.number.abs();
                            for (lot, m) in booking_result.matched.iter().enumerate() {
                                // A matched cost-bearing lot always carries a cost; skip a
                                // (defensive) cost-less one since it has no basis. The
                                // sale and cost currencies agree by now: a reduction
                                // priced in another currency than its lot's cost was
                                // refused above (#2571).
                                let Some(cost) = &m.cost else { continue };
                                let lot_units = m.units.number.abs();
                                // The lot's cost value (in the cost currency).
                                // Checked like every other product here (#1863,
                                // #2327): both factors are user-supplied, so
                                // their product can leave the range where a bare
                                // `*` PANICS. The fuzzer reaches these now (#2340).
                                // The lot's basis as core computed it: exact
                                // when the sale empties a lot or pool whose
                                // total the inventory keeps (#2417, #2425),
                                // `units × per-unit` otherwise.
                                let lot_value = match booking_result
                                    .matched_basis
                                    .get(lot)
                                    .copied()
                                    .flatten()
                                {
                                    Some(basis) => basis,
                                    None => {
                                        lot_units.checked_mul(cost.number).ok_or_else(|| {
                                            cost_overflow(
                                                &posting.account,
                                                Some(&cost.currency),
                                                units,
                                            )
                                        })?
                                    }
                                };
                                // Closing a SHORT (matched lot has negative units) inverts
                                // the roles: the lot's cost is the price the units were SOLD
                                // at when the short was opened (the proceeds), and the
                                // reduction's price is what is PAID to cover (the basis) —
                                // and the currencies follow suit.
                                let short_sale = m.units.number.is_sign_negative();
                                let Some((kind, amt)) = priced else {
                                    unpriced.push(crate::disposal::UnpricedLot {
                                        account: posting.account.clone(),
                                        currency: units.currency.clone(),
                                        units: lot_units,
                                        lot_value: Amount::new(lot_value, &cost.currency),
                                        acquired_date: cost.date,
                                        short_sale,
                                    });
                                    continue;
                                };
                                // The reduction's sale value (in the sale-price currency).
                                // A `Unit` (`@`) price is exact per unit. A `Total` (`@@`)
                                // price is the EXACT pro-rata share `total × units /
                                // total_units` (multiply before divide, so a single lot and
                                // evenly-dividing splits are exact). It is deliberately NOT
                                // rounded here: rounding a money split to a clean per-lot
                                // figure is a presentation concern that needs the currency's
                                // precision (the report's `DisplayContext`), and rounding in
                                // the booking layer to the total's own scale both distorts
                                // round-dollar totals and can drive the last lot negative.
                                // The exact fractions match Python beancount.
                                let overflow =
                                    || cost_overflow(&posting.account, Some(&amt.currency), units);
                                let sale_value = match kind {
                                    rustledger_core::PriceKind::Unit => {
                                        amt.number.checked_mul(lot_units).ok_or_else(overflow)?
                                    }
                                    rustledger_core::PriceKind::Total if !total_units.is_zero() => {
                                        // `prorate`, not a bare
                                        // multiply-then-divide: the product
                                        // leaves `Decimal`'s range long before
                                        // the SHARE does, so a total price of
                                        // 5e14 over 1e15 of 1e15 units has an
                                        // ordinary answer of 5e14 and an
                                        // intermediate of 5e29. This was a bare
                                        // `*` that panicked until #2344 made it
                                        // checked, and checked still refused a
                                        // figure that is perfectly
                                        // representable (#2346).
                                        crate::prorate(amt.number, lot_units, total_units)
                                            .ok_or_else(overflow)?
                                    }
                                    rustledger_core::PriceKind::Total => Decimal::ZERO,
                                };
                                let (proceeds, cost_basis) = if short_sale {
                                    (
                                        Amount::new(lot_value, &cost.currency),
                                        Amount::new(sale_value, &amt.currency),
                                    )
                                } else {
                                    (
                                        Amount::new(sale_value, &amt.currency),
                                        Amount::new(lot_value, &cost.currency),
                                    )
                                };
                                gains.push(CapitalGain {
                                    account: posting.account.clone(),
                                    currency: units.currency.clone(),
                                    units: lot_units,
                                    cost_basis,
                                    proceeds,
                                    sale_date: txn.date,
                                    acquired_date: cost.date,
                                    short_sale,
                                });
                            }
                        }
                    }
                    // If not a reduction: fall through to augmentation code below
                }

                // A `{*}` that ran no merge is refused, not booked as a plain
                // lot with the `*` dropped (#2418). `{*}` merges the pool and
                // then sells from it; a posting that reduces nothing has no
                // pool to merge, and NONE never merges at all. Beancount
                // refuses every `{*}` (`Cost merging is not supported yet`);
                // a merge sale is the one use with a meaning here.
                if cost_spec.merge && !merged {
                    let detail = match self.method_for(&posting.account) {
                        BookingMethod::None => rustledger_core::MergeSpecMismatch::NoneBooking,
                        method => rustledger_core::MergeSpecMismatch::NoReduction {
                            average: method == BookingMethod::Average,
                        },
                    };
                    return Err(convert_core_booking_error(
                        rustledger_core::BookingError::MergeSpecMismatch {
                            currency: units.currency.clone(),
                            detail,
                        },
                        &posting.account,
                    ));
                }

                let is_booked = booked_indices.last() == Some(&idx);
                if !is_booked
                    && let Some(rustledger_core::CostNumber::Total { value: total }) =
                        cost_spec.number
                {
                    // Augmentation with total cost — convert to the
                    // post-booking `PerUnitFromTotal` shape:
                    //   `1.763 VIIIX {{300.00 USD}}` → derived per-unit
                    //   170.165… with total 300.00 preserved.
                    // The preserved total is load-bearing for
                    // precision-preserving residual math (#1026) —
                    // division-then-multiplication at the
                    // `rust_decimal` 28-digit ceiling loses precision.
                    if let Some(currency) = &cost_spec.currency
                        && !units.number.is_zero()
                    {
                        // beancount's `total / |units|` to the digit
                        // (`py_div`, #2652): `{{10 USD}}` over 4 is `2.5`,
                        // over 3 is `3.333333333333333333333333333`. The total
                        // itself is kept exactly, beside it.
                        let per_unit = rustledger_core::py_div(total, units.number.abs())
                            .ok_or_else(|| {
                                per_unit_failure(&posting.account, Some(currency), units, total)
                            })?;
                        // `try_new`, not `new` (#2340). It accepts a per-unit
                        // as close as a `Decimal` gets to the quotient, which for
                        // a tiny one over very many units is fewer than 28
                        // significant digits (#2689); the exact total beside it
                        // is what weighs the posting. Deliberate divergence:
                        // `30000000000 X {{1 USD}}` against `-1 USD` balances
                        // here, where bean-check reports `(-1E-28 USD)` from its
                        // own per-unit times the units. See `BookedCost`'s
                        // `check_invariant` in rustledger-core.
                        let booked =
                            rustledger_core::BookedCost::try_new(per_unit, total, units.number)
                                .map_err(|_| {
                                    cost_overflow(&posting.account, Some(currency), units)
                                })?;
                        result.postings[idx].cost = Some(Box::new(CostSpec {
                            number: Some(rustledger_core::CostNumber::PerUnitFromTotal(booked)),
                            currency: Some(currency.clone()),
                            // Fill in transaction date if no date specified
                            date: cost_spec.date.or(Some(txn.date)),
                            label: cost_spec.label.clone(),
                            merge: cost_spec.merge,
                        }));
                        booked_indices.push(idx);
                    }
                }

                // Fill in dates and currencies for augmentations (not already booked)
                if booked_indices.last() != Some(&idx) && cost_spec.number.is_some() {
                    // Cost spec has a number but may be missing date or currency
                    // Fill in missing parts from price annotation, other postings, and transaction date
                    let inferred_currency = inferred_cost_currency(posting, cost_spec, txn);

                    // Reductions get their date from the matched lot,
                    // augmentations the transaction's. The decision made
                    // above, not a second asking: this one read the inventory
                    // before the transaction, so a sale past the end of a lot
                    // an earlier posting emptied (a short `book` books as an
                    // augmentation) read as a reduction here and was left
                    // undated, where beancount dates it (#2390).
                    //
                    // Fill in date for augmentations only (not reductions)
                    let inferred_date = if is_reduction {
                        None // Reductions get their date from matched lot
                    } else {
                        cost_spec.date.or(Some(txn.date))
                    };

                    // Only update if we actually inferred something
                    if inferred_currency.is_some() || inferred_date.is_some() {
                        result.postings[idx].cost = Some(Box::new(CostSpec {
                            number: cost_spec.number,
                            currency: inferred_currency.or_else(|| cost_spec.currency.clone()),
                            date: inferred_date.or(cost_spec.date),
                            label: cost_spec.label.clone(),
                            merge: cost_spec.merge,
                        }));
                    }
                }
                // A posting this expanded into one per lot is replaced below
                // by postings that carry `Reduce` themselves.
                result.postings[idx].booking = if is_reduction {
                    BookingDecision::Reduce
                } else {
                    BookingDecision::Augment
                };
            }
        }

        // Apply posting expansions (replace single postings with multiple)
        // Build new postings Vec in one O(n) pass instead of O(n²) remove+insert
        if !expansions.is_empty() {
            // Sort expansions by index for forward iteration
            expansions.sort_by_key(|(idx, _)| *idx);

            let mut new_postings = Vec::with_capacity(
                result.postings.len() + expansions.iter().map(|(_, e)| e.len()).sum::<usize>(),
            );
            let mut expansion_iter = expansions.into_iter().peekable();

            for (idx, posting) in result.postings.into_iter().enumerate() {
                if expansion_iter
                    .peek()
                    .is_some_and(|(exp_idx, _)| *exp_idx == idx)
                {
                    // Replace this posting with expanded postings
                    let (_, expanded) = expansion_iter.next().unwrap();
                    new_postings.extend(expanded);
                } else {
                    // Keep original posting
                    new_postings.push(posting);
                }
            }
            result.postings = new_postings;
        }

        // NOTE: Price normalization (@@→@) is NOT done here to preserve exact
        // total prices for precise residual calculation. Call `normalize_prices()`
        // on the transaction after validation to convert total prices to per-unit.

        // A lot acquired under a cost spec naming no currency, where nothing
        // in the booked transaction names one either (#3580): no price, no
        // cost-less posting, no other posting's cost (a reduction's is filled
        // from its lot above), no lot held in the account (already applied by
        // `resolve_elided_currencies`). Its weight is its cost, in a currency
        // nobody wrote, so interpolation and the balance check could not weigh
        // it and skipped it: `10 HOOL {}` beside `5 HOOL {}` booked both
        // without a cost and passed `rledger check`. Beancount refuses the
        // posting ("Failed to categorize posting"), and so do we. Asked of the
        // booked transaction through the very rule interpolation weighs it by
        // (`cost_currency_of` over `infer_cost_currency_from_postings`), so a
        // currency interpolation can infer is still inferred: the deliberate
        // deviation in compatibility.md, Known Differences 17, stays.
        if let Some(posting) = result.postings.iter().find(|p| {
            p.booking == BookingDecision::Augment
                && p.cost.as_deref().is_some_and(|c| c.currency.is_none())
                && crate::cost_currency_of(p, || crate::infer_cost_currency_from_postings(&result))
                    .is_none()
        }) {
            return Err(BookingError::Interpolation(
                InterpolationError::UnresolvedCostCurrency {
                    account: posting.account.clone(),
                },
            ));
        }

        Ok(BookedTransaction {
            transaction: result,
            gains,
            booked_indices,
            unpriced,
        })
    }

    /// Apply ONE booked posting to the running inventories.
    ///
    /// The canonical "what does this posting do to an inventory" decision:
    /// resolve the account's booking method, then REDUCE against a lot or ADD a
    /// new one. Public because the query engine needs exactly this and was
    /// re-deriving a broken half of it — `Inventory::add` unconditionally, with
    /// no reduction branch at all (#1985). That looked right for FIFO/LIFO,
    /// where booking has already resolved the reduction's cost so its lot key
    /// matches an existing lot and `add` nets it by coincidence, and produced a
    /// dangling negative position under AVERAGE, where the reduction is booked
    /// at the merged average cost — a key belonging to no augmentation.
    ///
    /// # Errors
    ///
    /// [`BookingError`] when the reduction finds no matching lot, or an `add`
    /// overflows. Unlike [`Self::apply`] this is a SINGLE posting, so there is
    /// nothing to roll back — the caller owns transaction atomicity.
    ///
    /// Verify a carried `{*}` against the pool booking recorded (#2068).
    ///
    /// `{*}` is the one cost spec that is an OPERATION rather than a filter, so
    /// booking cannot resolve it into the lot it picked — the merged pool does
    /// not exist until the merge runs. The marker is carried instead, which
    /// means the booked posting re-executes the merge and is only meaningful
    /// against the inventory it was booked against. Applied to different state
    /// it would silently build a DIFFERENT pool.
    ///
    /// Booking records the per-unit cost of the pool it computed, so compare
    /// that against the pool this inventory would produce. Read-only: nothing
    /// has mutated when this reports, so the error needs no rollback to be
    /// honest about the state it leaves behind.
    ///
    /// Skips rather than reports when there is nothing recorded to compare
    /// against — a raw, never-booked `{*}` (`number: None`), a total or
    /// compound cost whose per-unit value is not knowable until units are, or
    /// cost-less lots where `{*}` degrades to AVERAGE. Errors from the merge
    /// plan itself are also skipped: the reduction raises them with its own
    /// message a moment later, and one function should own each message.
    fn verify_merge_precondition(&self, posting: &Posting) -> Result<(), BookingError> {
        let Some(spec) = posting.cost.as_deref() else {
            return Ok(());
        };
        if !spec.merge {
            return Ok(());
        }
        let (Some(units), Some(expected_number), Some(expected_currency)) = (
            posting.amount(),
            spec.number.and_then(|n| n.per_unit()),
            spec.currency.clone(),
        ) else {
            return Ok(());
        };
        let Some(inv) = self.held(&posting.account) else {
            return Ok(());
        };
        // Only a posting that will actually REDUCE runs the merge; an
        // augmentation carrying `{*}` is added, and comparing it against a pool
        // it never builds would reject a valid posting. Asked the way `apply`
        // asks it ([`Posting::reduces`]: booking's recorded decision), so the
        // two cannot drift.
        //
        // This also keeps `apply`'s rollback guard sound: every posting this
        // can reject is a cost-bearing reduction, which is exactly what
        // `has_reduction` counts, so the undo log is open whenever the check
        // reports. Without the gate, a positive-units `{*}` posting could fail
        // where `rollback_needed` said failure was impossible, leaving the
        // transaction half applied (`BookingError::PartiallyApplied`; an
        // `assert!` until #3260).
        let method = self.method_for(&posting.account);
        if !posting.reduces(units, Some(inv), method) {
            return Ok(());
        }
        let Ok(Some(got)) = inv.merged_pool_cost(units) else {
            return Ok(());
        };

        let expected = rustledger_core::Amount::new(expected_number, expected_currency);
        if got == expected {
            return Ok(());
        }
        Err(convert_core_booking_error(
            rustledger_core::BookingError::MergeMismatch {
                currency: units.currency.clone(),
                expected,
                got,
            },
            &posting.account,
        ))
    }

    /// Replay one booked posting against this engine's inventories,
    /// **re-deriving** what it does rather than being told.
    ///
    /// # Which question this answers
    ///
    /// Two different questions run through this engine, and they are not the
    /// same computation done twice:
    ///
    /// - **Realize the booked ledger** — [`Self::apply`]. Every posting of a
    ///   transaction, against the real inventories, in booking's order. What
    ///   booking decided is authoritative, and a disagreement is a defect:
    ///   #2068 and #2070 were both this, and [`Self::apply`]'s `{*}`
    ///   precondition exists to catch a third.
    /// - **Replay a filtered subset** — this method, and the whole-transaction
    ///   [`Self::replay_transaction`] / [`Self::begin_replay`] the query
    ///   executor now uses. They take whatever transactions a filter left, and
    ///   ask what the inventory would be if only those existed. Under AVERAGE
    ///   or `{*}` that is a genuinely different pool, and answering it with the
    ///   whole ledger's pool is the bug (#1985).
    ///
    /// Prefer the transaction-level replays. This one applies a single
    /// posting against live state, so replaying a transaction's postings
    /// through it one by one misreads a transaction that sells past a lot it
    /// touches: a later posting can read as a reduction `book` never made
    /// (#2380). Kept for callers replaying a single posting on purpose.
    ///
    /// So re-derivation here is the FEATURE, not a shortcut, and the
    /// disagreement [`Self::apply`] refuses to tolerate is exactly what this
    /// method is for. That is why the `{*}` precondition sits on
    /// [`Self::apply`] and not here.
    ///
    /// The two used to share one public entry point, distinguished only by
    /// which level a caller happened to call and a comment explaining the
    /// difference. Nothing stopped a filtered replay from being handed
    /// booking's answer, or the realize path from quietly re-deriving.
    ///
    /// # Precondition
    ///
    /// Same as [`Self::apply`]: the posting must already be booked.
    ///
    /// This is a precondition, not a check. A posting whose units are still
    /// elided is SKIPPED and reports success — booking is what fills them in,
    /// so replaying a ledger that never went through it produces empty
    /// balances rather than an error. Nothing in the workspace suite reaches
    /// that path, and the callers that exist all replay booked directives
    /// (`process` partitions failed transactions out before the query
    /// executor sees them), but a caller that skipped booking would be told
    /// nothing. Making it loud is a behavior change and belongs in its own
    /// commit, not a rename.
    pub fn replay_posting(
        &mut self,
        posting: &Posting,
        date: rustledger_core::NaiveDate,
    ) -> Result<(), BookingError> {
        self.realize_posting(posting, date)
    }

    /// [`Self::replay_posting`]'s body: decide against live state whether
    /// the posting reduces, then reduce or add it.
    ///
    /// Not [`Self::apply`]'s: realizing reads booking's recorded decision
    /// (#2390) and dispatches to [`Self::reduce_posting`] or
    /// [`Self::augment_posting`] itself.
    fn realize_posting(
        &mut self,
        posting: &Posting,
        date: rustledger_core::NaiveDate,
    ) -> Result<(), BookingError> {
        let Some(IncompleteAmount::Complete(units)) = &posting.units else {
            // Booking fills these in, so reaching here means the caller skipped
            // it. Refusing beats the silent `Ok(())` this used to return, which
            // handed back empty balances for an unbooked ledger and said
            // nothing.
            return Err(BookingError::NotBooked {
                account: posting.account.clone(),
            });
        };
        // Reduction vs augmentation, re-derived on purpose: this is the
        // filtered replay's question (see `replay_posting`), so booking's
        // recorded decision does not apply.
        let reduces = self.held(&posting.account).is_some_and(|inv| {
            inv.is_booking_reduction(
                units,
                posting.cost.as_deref(),
                self.method_for(&posting.account),
            )
        });
        if reduces {
            self.reduce_posting(posting)
        } else {
            self.augment_posting(posting, date)
        }
    }

    /// Reduce the account's lots by one booked posting, without asking
    /// whether it reduces: the caller has decided that (#2390).
    ///
    /// The reduction half of [`Self::realize_posting`], as
    /// [`Self::augment_posting`] is the other.
    fn reduce_posting(&mut self, posting: &Posting) -> Result<(), BookingError> {
        let Some(IncompleteAmount::Complete(units)) = &posting.units else {
            return Err(BookingError::NotBooked {
                account: posting.account.clone(),
            });
        };
        // Resolve the per-account booking method before mutably borrowing the
        // inventories map.
        let method = self.method_for(&posting.account);
        // Only a posting at cost reduces, and its account is never skipped.
        if self.checking {
            self.check_kept(&posting.account, "reduced");
        }
        // Before the mutation, so the bound covers a reduction that fails
        // partway and is rolled back (over-counting is the safe direction).
        self.applied_magnitude = self
            .applied_magnitude
            .saturating_add(magnitude_bound(units.number));
        // `make_mut` copies only when a caller is holding a snapshot of this
        // account. Booking on its own never is, so this is a plain `&mut`.
        // Looked up by reference first: `entry` takes its key owned, and
        // cloning the account for every posting (a reference-count round trip,
        // and the clone's drop when the entry exists) bought nothing but the
        // rare first posting to an account. (Inline, not a helper returning
        // the reference, which today's borrow checker refuses.)
        let inv = match self.inventories.get_mut(&posting.account) {
            Some(inv) => inv,
            None => self.inventories.entry(posting.account.clone()).or_default(),
        };
        let inv = std::sync::Arc::make_mut(inv);
        // `reduce_booked` only errors when the lot it would match is missing — a
        // "must book first" precondition violation.
        inv.reduce_booked(units, posting.cost.as_deref(), method)
            .map_err(|e| convert_core_booking_error(e, &posting.account))?;
        Ok(())
    }

    /// Where the booking-order walk puts one posting (#2368).
    ///
    /// `book` reads each posting against the inventory before the transaction
    /// plus that transaction's earlier REDUCTIONS, never its augmentations. A
    /// walk that applies each reduction as it is reached and holds every
    /// augmentation back until the end therefore has `book`'s view in live
    /// state at every step, and this question, asked of live state, gets
    /// `book`'s answer. [`Self::apply`] and [`TransactionReplay`] both walk
    /// through it, so they cannot drift apart.
    ///
    /// `any_cost` is whether any posting of the transaction carries a cost
    /// spec. Without one nothing can reduce, so each posting can be added as
    /// it comes ([`WalkStep::AddNow`]). Only then: a cost-less position does
    /// not change the classification, but `AVERAGE` pools it, so adding one
    /// ahead of an `AVERAGE` sale would move that sale's basis.
    ///
    /// `decisions` says whether booking's recorded decision
    /// ([`Posting::booking`]) answers the question, or it is asked again of
    /// live state; see [`Decisions`].
    fn walk_step(&self, posting: &Posting, any_cost: bool, decisions: Decisions) -> WalkStep {
        let is_reduction = posting.cost.is_some()
            && posting.amount().is_some_and(|units| {
                let inv = self.held(&posting.account);
                let method = self.method_for(&posting.account);
                match decisions {
                    Decisions::AsBooked => posting.reduces(units, inv, method),
                    Decisions::Rederive => inv.is_some_and(|inv| {
                        inv.is_booking_reduction(units, posting.cost.as_deref(), method)
                    }),
                }
            });
        if is_reduction {
            WalkStep::Reduce
        } else if any_cost {
            WalkStep::Defer
        } else {
            WalkStep::AddNow
        }
    }

    /// Start replaying `txn` one posting at a time, in the order `book` read
    /// it.
    ///
    /// For a caller that needs the state between postings, as the query
    /// executor's per-posting `account_balance` column does. A caller that
    /// only needs the state after the whole transaction wants
    /// [`Self::replay_transaction`].
    ///
    /// Like [`Self::replay_posting`] this is a *replay*: it runs no `{*}`
    /// precondition and no rollback, because a filtered stream legitimately
    /// meets a different pool than booking recorded (#1985). Unlike it, the
    /// postings are applied in `book`'s order rather than one at a time
    /// against live state, which misreads a transaction that sells past a lot
    /// it touches (#2380).
    ///
    /// Each posting's reduction-or-augmentation is asked again of the
    /// replay's own state, ignoring booking's recorded decision: a filtered
    /// or partial stream is a different ledger, and a sale whose lots the
    /// filter left out is no reduction in it. A caller replaying the whole
    /// booked stream wants [`Self::begin_replay_as_booked`].
    pub fn begin_replay<'e, 't>(&'e mut self, txn: &'t Transaction) -> TransactionReplay<'e, 't> {
        self.replay_with(txn, Decisions::Rederive)
    }

    /// [`Self::begin_replay`], taking each posting's reduction-or-augmentation
    /// from booking's recorded decision ([`Posting::booking`], #2390) rather
    /// than asking again.
    ///
    /// For a caller replaying the WHOLE booked stream from its start, in
    /// booking order, as [`Self::apply`] realizes it: the replay's state
    /// before each transaction is then the state booking read, and the
    /// recorded decision is the answer. Asking again, of the booked posting,
    /// is how the query replay came to disagree with booking (#2380). A
    /// posting with no recorded decision is asked as in
    /// [`Self::begin_replay`].
    ///
    /// Like [`Self::begin_replay`] it runs no `{*}` precondition and no
    /// rollback.
    pub fn begin_replay_as_booked<'e, 't>(
        &'e mut self,
        txn: &'t Transaction,
    ) -> TransactionReplay<'e, 't> {
        self.replay_with(txn, Decisions::AsBooked)
    }

    fn replay_with<'e, 't>(
        &'e mut self,
        txn: &'t Transaction,
        decisions: Decisions,
    ) -> TransactionReplay<'e, 't> {
        TransactionReplay {
            any_cost: txn.postings.iter().any(|p| p.cost.is_some()),
            decisions,
            engine: self,
            txn,
            next: 0,
            deferred: smallvec::SmallVec::new(),
        }
    }

    /// Replay a whole booked transaction in the order `book` read it.
    ///
    /// See [`Self::begin_replay`].
    ///
    /// # Errors
    ///
    /// Any [`BookingError`] a posting's reduction or addition reports; the
    /// postings before it stay applied, as with [`Self::replay_posting`].
    pub fn replay_transaction(&mut self, txn: &Transaction) -> Result<(), BookingError> {
        self.begin_replay(txn).finish()
    }

    /// Replay a whole booked transaction as booking decided it.
    ///
    /// See [`Self::begin_replay_as_booked`].
    ///
    /// # Errors
    ///
    /// As [`Self::replay_transaction`].
    pub fn replay_transaction_as_booked(&mut self, txn: &Transaction) -> Result<(), BookingError> {
        self.begin_replay_as_booked(txn).finish()
    }

    /// Add one booked posting as a new position, without asking whether it
    /// reduces anything.
    ///
    /// The augmentation half of [`Self::realize_posting`], split out so
    /// [`Self::apply`] can add a posting it already knows is an augmentation.
    /// Asking again against live state is what went wrong in #2368.
    fn augment_posting(
        &mut self,
        posting: &Posting,
        date: rustledger_core::NaiveDate,
    ) -> Result<(), BookingError> {
        let Some(IncompleteAmount::Complete(units)) = &posting.units else {
            return Err(BookingError::NotBooked {
                account: posting.account.clone(),
            });
        };
        // Looked up by reference first: `entry` takes its key owned, and
        // cloning the account for every posting (a reference-count round trip,
        // and the clone's drop when the entry exists) bought nothing but the
        // rare first posting to an account. (Inline, not a helper returning
        // the reference, which today's borrow checker refuses.)
        //
        // An account booking never reads has no entry, ever, so it is asked
        // about only on the miss: a kept account pays nothing for the skip.
        // Its `add` is left out, and cannot have failed: see
        // `crate::UnreadInventories` for the bound (debug builds still make
        // it, on a shadow, and assert that).
        let inv = match self.inventories.get_mut(&posting.account) {
            Some(inv) => inv,
            // `unread` by field, not `Self::skips`: the guard runs while the
            // map is still borrowed.
            None if self
                .unread
                .as_ref()
                .is_some_and(|unread| unread.skips(&posting.account)) =>
            {
                if self.checking {
                    self.debug_shadow_add(posting, units, date);
                }
                return Ok(());
            }
            None => self.inventories.entry(posting.account.clone()).or_default(),
        };
        // Before the mutation, as in `reduce_posting`. A skipped account's
        // posting is not counted (it returned above): the bound is of the
        // inventories this engine keeps, and the skipped accounts' running
        // totals have their own, ledger-wide one (`crate::UnreadInventories`).
        self.applied_magnitude = self
            .applied_magnitude
            .saturating_add(magnitude_bound(units.number));
        let inv = std::sync::Arc::make_mut(inv);
        // Add to inventory via the canonical cost-resolve shared with the Late
        // validator, `build_balances`, and the query engine (see
        // `CostSpec::resolve`). `apply`'s callers book first, which fills the
        // inferred currency into `cost_spec.currency`; direct-`apply` tests use
        // explicit-currency fixtures, which need no inference.
        inv.add_with_total(
            Position::from_posting(units, posting.cost.as_deref(), date),
            posting_lot_total(posting, units),
        )
        .map_err(|e| {
            convert_core_booking_error(rustledger_core::BookingError::Overflow(e), &posting.account)
        })?;
        Ok(())
    }

    /// Whether any `Inventory::add` this transaction performs could overflow.
    ///
    /// Conservative: `true` means "cannot prove otherwise", never "will". A
    /// `false` lets [`Self::apply`] skip the rollback snapshot, which is pure
    /// cost for the overwhelming majority of transactions (#1897).
    ///
    /// Sound because `add` is the ONLY operation whose failure `apply` rolls
    /// back — `reduce` reports a missing lot, a caller precondition violation
    /// that is deliberately non-fatal, never `Overflow`.
    ///
    /// The headroom offered to each account is the absolute magnitude of the
    /// WHOLE transaction, not of that account's own postings. That over-states
    /// what any one account can consume, which is the safe direction, and it
    /// avoids grouping postings by account and currency — an allocation, which
    /// is the thing being removed.
    /// Whether `apply` must snapshot before mutating.
    ///
    /// Two reasons a posting can fail partway through, and both now abort the
    /// transaction, so both need the earlier postings rolled back:
    ///
    /// * an `add` that overflows (#1863) — [`Self::overflow_is_possible`];
    /// * a `reduce` with no matching lot, which since #1987 is an error rather
    ///   than something to ignore.
    ///
    /// The reduction half is checked separately because `overflow_is_possible`
    /// is about magnitudes and answers `true` for an unfilled posting only by
    /// coincidence. Relying on that coincidence would leave a filled-but-
    /// unbookable transaction (an ambiguous STRICT match with explicit
    /// amounts) mutating half its accounts and then returning `Err`.
    ///
    /// Kept as two predicates rather than folded into one so the #1897
    /// perf reasoning stays legible: snapshotting EVERY transaction cost 2.4x
    /// heap churn and 6% CPU, which is why neither half is unconditional.
    /// Reductions are a minority of transactions in a real ledger, so this
    /// widens the gate without reopening that regression.
    fn rollback_needed(&self, txn: &Transaction) -> bool {
        // The reduction half first: it reads the postings and, for a
        // cost-bearing one only, the account's method, where the overflow
        // half looks up every posting's inventory and asks it for headroom.
        // Both are pure, so the order changes only what a transaction that
        // reduces pays: nothing for the overflow half it no longer needs.
        self.has_reduction(txn) || self.overflow_is_possible(txn)
    }

    /// Whether any posting could fail the way a reduction fails.
    ///
    /// Deliberately NOT [`Inventory::is_booking_reduction`], despite that being
    /// the canonical "is this a reduction" predicate: this one must hold for a
    /// transaction that has not been applied yet, and the inline comment below
    /// records the panic that reading current state caused. The header used to
    /// claim the opposite — it predates #2067's rewrite.
    fn has_reduction(&self, txn: &Transaction) -> bool {
        txn.postings.iter().any(|posting| {
            let Some(units) = posting.amount() else {
                // Unfilled: booking did not complete, so this transaction is
                // exactly the unbookable kind that needs the rollback.
                return true;
            };
            // Carrying a cost spec is what makes a posting able to reduce
            // (below), so a posting without one is answered before the
            // account's method is looked up: most postings carry none.
            let Some(spec) = posting.cost.as_deref() else {
                return false;
            };
            if self.method_for(&posting.account) == BookingMethod::None {
                // NONE accumulates every posting as an augmentation and never
                // matches a lot, so it cannot fail this way.
                return false;
            }
            // Deliberately NOT `is_booking_reduction` against the CURRENT
            // inventory. `apply` classifies each posting against the state
            // its earlier reductions left, not the state before the
            // transaction, so an answer read from state before it runs can be
            // falsified mid-transaction. It once was:
            //
            //     Assets:Stock   10 X {100.00 USD}
            //     Assets:Stock  -20 X {100.00 USD}
            //
            // Against an empty account that answered "no reduction", so no
            // rollback was prepared; `apply` then added the buy first, the
            // second posting failed, and the engine hit its own "the guard is
            // unsound" assertion. (That shape is now a valid short sale of 10,
            // as booking and beancount read it, #2368, but the lesson holds.)
            //
            // Carrying a cost spec is what makes a posting able to reduce, and
            // that does not depend on state, so it cannot be falsified by the
            // transaction itself. Strictly more conservative: every posting
            // this used to catch carries a cost spec too.
            //
            // `{*}` fails in BOTH directions (#2068). It is checked against the
            // pool booking recorded, and a positive-units posting can be a
            // reduction too — closing a short reduces cost-bearing lots while
            // the sign test below says "augmentation". Left out, a rejected
            // merge on that shape reaches the rollback assert with no log
            // open, turning a reportable error into a panic. Sign-independent
            // and state-independent, so it cannot be falsified mid-transaction
            // either; only `{*}` postings widen the gate, which are rare enough
            // not to reopen the #1897 snapshot regression.
            //
            // A posting booking recorded as a reduction is one whatever its
            // sign (covering a short has positive units), and `apply` now
            // reduces it on that word (#2390), so it can fail the way a
            // reduction fails.
            //
            // So can a positive posting with NO recorded decision: `apply`
            // then asks live state ([`Posting::reduces`]), and a buy into an
            // account holding a short of the commodity reads as covering it.
            // The decision is missing wherever the posting did not come
            // straight from booking: a plugin's round-trip resets it
            // (`from_wrapper`), as does a stream built outside the loader. A
            // window replayed with a day's sale ahead of the buy of its lot
            // (#3260) reached that state: the sale, undecided, opened a short,
            // the buy then reduced it by more than it held, and this answered
            // "no reduction", so the failure hit the rollback assert with no
            // log open and the report panicked. Only a recorded augmentation
            // is known never to reduce.
            spec.merge
                || units.number.is_sign_negative()
                || posting.booking != BookingDecision::Augment
        })
    }

    fn overflow_is_possible(&self, txn: &Transaction) -> bool {
        let mut sum_abs = rustledger_core::Decimal::ZERO;
        let mut txn_magnitude = 0_u128;
        for posting in &txn.postings {
            let Some(units) = posting.amount() else {
                // An unfilled posting means booking did not complete; do not
                // reason about arithmetic that has not been determined yet.
                return true;
            };
            match sum_abs.checked_add(units.number.abs()) {
                Some(next) => sum_abs = next,
                // The magnitudes alone exceed the range — exactly the case the
                // snapshot exists for.
                None => return true,
            }
            txn_magnitude = txn_magnitude.saturating_add(magnitude_bound(units.number));
        }
        // Nothing the engine holds, and nothing this transaction adds to it,
        // can reach `Decimal`'s range: every running total and every lot is
        // a sum of applied units numbers, so its magnitude is at most
        // `applied_magnitude`, and this transaction moves it by at most
        // `txn_magnitude`. Below `1e27` neither `add`'s `checked_add`s nor
        // its near-ceiling check (`1e28` and up) can fire, which is every
        // way an `add` fails. That answers almost every transaction without
        // looking up each posting's inventory and its headroom below, which
        // cost two hashes per posting (6M instructions of `rledger check` on
        // the 10,000-transaction `metadata` shape) to prove what this proves
        // from two integers. A ledger with numbers that large takes the exact
        // per-account test below, as before.
        if self.applied_magnitude.saturating_add(txn_magnitude) < MAGNITUDE_SAFE_BELOW {
            return false;
        }
        // `checked_add` rounds rather than failing, so `MAX + 0.3` came back
        // as `MAX` and an account with no inventory read as safe -- while
        // `add` checks the exact total near the ceiling and refuses it, which
        // is `apply`'s "the guard is unsound" assertion (#2554 review).
        if rustledger_core::Inventory::is_near_ceiling(sum_abs) {
            return true;
        }

        !txn.postings.iter().all(|posting| {
            let Some(units) = posting.amount() else {
                return false;
            };
            // An account with no inventory yet starts from zero, so only the
            // transaction's own magnitudes matter, and `sum_abs` is in range.
            //
            // An account the engine skips (`Self::with_unread_inventories`)
            // has no inventory either, and answers "room" here too, which
            // may be what its real inventory would have answered or not:
            // either way no `add` on it can fail (`crate::UnreadInventories`
            // bounds its every running total below `1e27`), and every kept
            // account is still asked of its own inventory. So whether this
            // transaction records its undo logs can change (as can the fast
            // tier's answer above, since `applied_magnitude` no longer counts
            // skipped postings), but only for a transaction no `add` of
            // which fails, where the logs are never used.
            self.inventories
                .get(&posting.account)
                .is_none_or(|inv| inv.add_headroom_for(&units.currency, sum_abs))
        })
    }

    /// Apply a transaction's postings to the running inventories (update
    /// balances).
    ///
    /// # Precondition
    ///
    /// The transaction MUST already be booked — postings filled with complete
    /// units and resolved costs, as produced by [`Self::book_and_interpolate`]
    /// or the free [`book`](fn@crate::book) function. The loader pipeline
    /// guarantees this ordering. A caller that CANNOT guarantee booked input
    /// must not derive a figure from this lot-matching realization — e.g. the
    /// returns engine values **net units at market** (`rustledger-returns`),
    /// never `apply`, so a re-merged booking-failed transaction cannot
    /// over-sell it.
    ///
    /// # Errors
    ///
    /// [`BookingError`] for arithmetic overflow (#1863) or for a reduction
    /// that finds no matching lot (#1987). Either way the transaction is rolled
    /// back whole: no posting of a failing transaction stays applied.
    ///
    /// The reduction case used to be `debug_assert!`-then-ignore, which made
    /// the two build profiles disagree about a user's ledger — debug panicked,
    /// release silently over-stated the holding. Reporting it is what lets a
    /// caller decide, which is the whole point of the precondition.
    pub fn apply(&mut self, txn: &Transaction) -> Result<(), BookingError> {
        // Snapshot every account this transaction touches, so an overflow
        // partway through cannot leave the earlier postings applied.
        //
        // Without this, a transaction the loader then DROPS (`run_booking`'s
        // `failed_indices`) still moved the running balances, and every later
        // transaction booked against the corruption — silently wrong reports
        // and lot matching, which is the outcome this whole change exists to
        // prevent. `Inventory`'s positions are an `imbl::Vector`, so each
        // clone is O(1) structural sharing.
        //
        // `None` records an account that did not exist yet, which must be
        // REMOVED rather than restored to an empty inventory: `apply` is the
        // only thing that creates entries here, and leaving a phantom empty
        // one changes `into_inventories`' output.
        // ...but only when overflow is actually possible. `imbl::Vector`'s clone
        // is O(1), yet it leaves the chunks SHARED, so the next `Inventory::add`
        // pays `Arc::make_mut` and copies a 64-`Position` chunk. Snapshotting
        // every transaction cost 2.4x heap churn and 6% CPU on the nightly
        // profile to guard a case needing values near 7.9e28 (#1897).
        // Record what changes rather than copying what exists.
        //
        // This used to clone every touched account's `Inventory`, justified by
        // a comment saying the positions were an `imbl::Vector` whose clone is
        // O(1). That stopped being true at #2056, when booking's backing became
        // owned — so the guard silently turned into an O(lots) copy per touched
        // account per transaction, and grew into the largest superlinear term
        // left in the pipeline. Ablating it was worth 56% of a
        // 20,000-transaction `investment` run and took the curve from 19.4x to
        // 9.9x per 10x of input.
        //
        // A reduction touches one or two lots; the undo log is proportional to
        // that rather than to what the account holds.
        //
        // Accounts that do not exist yet are tracked separately: `apply` is the
        // only thing that creates entries, and a failed transaction must leave
        // no phantom empty inventory, which would change `into_inventories`'
        // output.
        let recording = self.rollback_needed(txn);
        let mut created: Vec<rustledger_core::Account> = Vec::new();
        if recording {
            // Deduplicate the accounts FIRST, then open one log each.
            //
            // Skipping `begin_undo` when a log is already open would handle a
            // repeated account too, but it would also silently adopt a log left
            // over from an earlier transaction and roll back to the wrong
            // point. `begin_undo` asserts it is not called twice; that
            // assertion only does its job if this never calls it twice for a
            // legitimate reason.
            //
            // On the stack: a transaction names a handful of accounts, and
            // this runs for every transaction that reduces.
            let mut touched: smallvec::SmallVec<[&rustledger_core::Account; 8]> =
                smallvec::SmallVec::new();
            for posting in &txn.postings {
                if !touched.contains(&&posting.account) {
                    touched.push(&posting.account);
                }
            }
            for account in touched {
                match self.inventories.get_mut(account) {
                    Some(inv) => std::sync::Arc::make_mut(inv).begin_undo(),
                    None => created.push(account.clone()),
                }
            }
        }

        // Roll back only the accounts this transaction touched, found through
        // its postings rather than by sweeping every inventory the engine
        // holds. `undo_is_open` guards the repeat visit when a transaction has
        // two postings on one account.
        //
        // With no log open (`recording` false) nothing can be taken back.
        // `rollback_needed` answers "may fail" for every way a posting can
        // fail, so that is meant to be unreachable; it was not (#3260: an
        // undecided buy covering a short), and it used to be an `assert!`,
        // which turned the hole into a panic. It is reported as an error
        // instead, one that says the inventories now hold a partial
        // transaction.
        let fail = |engine: &mut Self, error: BookingError| -> BookingError {
            if !recording {
                return BookingError::partially_applied(error);
            }
            for posting in &txn.postings {
                if let Some(inv) = engine.inventories.get_mut(&posting.account)
                    && inv.undo_is_open()
                {
                    std::sync::Arc::make_mut(inv).rollback_undo();
                }
            }
            for account in &created {
                engine.inventories.remove(account);
            }
            error
        };

        // Accounts this transaction has already mutated. Booking books every
        // posting against the inventory as it stood BEFORE the transaction,
        // while `apply` mutates sequentially — so once an earlier posting has
        // touched an account, the pool a later `{*}` sees is legitimately not
        // the pool booking recorded, and comparing them would reject a valid
        // ledger (a buy and a `{*}` sale in one transaction). The recorded cost
        // is only comparable against the state booking actually saw.
        //
        // Only a `{*}` is ever checked, so a transaction without one keeps no
        // set: `verify_merge_precondition` accepts every other posting
        // without looking, and filling the set cost a hash and, per
        // transaction, an allocation for each cost-bearing posting, 5.5M
        // instructions of `rledger check` on the 10,000-transaction
        // `investment` shape, to answer a question nothing asked.
        let checks_merge = txn
            .postings
            .iter()
            .any(|p| p.cost.as_deref().is_some_and(|spec| spec.merge));
        let mut touched: rustc_hash::FxHashSet<&rustledger_core::Account> =
            rustc_hash::FxHashSet::default();

        // Decide each posting exactly as `book` did, then realize it the same
        // way (#2070, #2368).
        //
        // `book` walks a transaction in TEXTUAL order against the inventory as
        // it stood before the transaction, threaded with that transaction's
        // earlier REDUCTIONS. It never adds an augmentation to that view: a buy
        // is invisible to every later posting of the same transaction, and so
        // is a short opened by a sale that ran past the end of its lot.
        //
        // So this walks in textual order too, and applies a reduction the
        // moment it is found while holding every augmentation back until the
        // walk is done. Live state during the walk is then exactly `book`'s
        // view -- the pre-transaction inventory plus the reductions so far --
        // so each classification is `book`'s by construction, not by argument.
        // Holding augmentations back is also what keeps a re-derived pool
        // (`AVERAGE`, `{*}`) from seeing the same transaction's buys, which is
        // why reductions went first in the first place (#2070).
        //
        // What this replaced classified every posting against the untouched
        // pre-transaction inventory to ORDER them, then let each posting ask
        // live state again as it ran. Its justification was that threading
        // "can only make a posting look less like a reduction". That is false
        // once a reduction exhausts a lot and the next sale opens a short: the
        // short is an opposite-sign position `book` never sees, and a buy in
        // the same transaction then looked to `apply` like a reduction of it.
        // Holding 2 @ 100, `+9 @101, -2 @100, -2 @100` booked, and then `apply`
        // failed on the buy's own lot. A randomized comparison with lots small
        // enough to exhaust inside one transaction found that and further
        // shapes of the same divergence; the 40-unit property almost never
        // reached any of them.
        //
        // The walk still matters for the ORDER, but no longer for the
        // decision: each posting's reduction-or-augmentation is the one
        // `book` recorded on it (#2390), read through `walk_step`, and only
        // a posting booking never decided is asked of live state. Asking the
        // booked posting again was the root of #2368, #2378 and #2384:
        // booking rewrites the very fields the rule reads.
        //
        // The validator's inventory pass (`update_inventories` in
        // rustledger-validate) walks the same way for the same reason; change
        // one and change the other. [`TransactionReplay`], which the query
        // executor replays through, shares [`Self::walk_step`] with this loop.
        // Given booking's record (`crate::BookingRecord`), that pass replays only
        // the accounts whose inventory it reads: it relies on this loop having
        // made the same `Inventory` calls for every other account and refused
        // the transaction if one failed. Its debug build replays the rest too and
        // asserts they report nothing.
        // A transaction with no cost spec and every number written does not
        // come here from booking: `apply_simple` adds its postings in order,
        // relying on this loop classifying each of them `AddNow`. Change how
        // this treats a cost-less posting and change it there too.
        let any_cost = txn.postings.iter().any(|p| p.cost.is_some());
        let mut deferred: smallvec::SmallVec<[usize; 8]> = smallvec::SmallVec::new();
        for (i, posting) in txn.postings.iter().enumerate() {
            let result = match self.walk_step(posting, any_cost, Decisions::AsBooked) {
                WalkStep::Defer => {
                    deferred.push(i);
                    continue;
                }
                WalkStep::AddNow => self.augment_posting(posting, txn.date),
                WalkStep::Reduce => {
                    // EVERY posting failure aborts the transaction and rolls
                    // back -- overflow and failed reduction alike (#1987). A
                    // carried `{*}` re-executes the merge (#2068), so the pool
                    // it will build is checked against booking's record before
                    // this account first mutates. Here rather than inside
                    // `realize_posting` because a filtered replay for the query
                    // executor legitimately meets a different pool; and per
                    // posting rather than as a pre-pass because an earlier
                    // posting of this transaction can legitimately change the
                    // pool a later `{*}` sees.
                    let checked = if !checks_merge || touched.contains(&posting.account) {
                        Ok(())
                    } else {
                        self.verify_merge_precondition(posting)
                    };
                    if checks_merge {
                        touched.insert(&posting.account);
                    }
                    checked.and_then(|()| self.reduce_posting(posting))
                }
            };
            if let Err(e) = result {
                return Err(fail(self, e));
            }
        }
        for posting in deferred.into_iter().map(|i| &txn.postings[i]) {
            let checked = if !checks_merge || touched.contains(&posting.account) {
                Ok(())
            } else {
                self.verify_merge_precondition(posting)
            };
            if checks_merge {
                touched.insert(&posting.account);
            }
            // Added, not re-asked: live state now holds the reductions and any
            // shorts they opened, which `book` never saw when it decided this
            // was an augmentation.
            if let Err(e) = checked.and_then(|()| self.augment_posting(posting, txn.date)) {
                return Err(fail(self, e));
            }
        }

        // Committed: drop the logs and compact the touched accounts.
        // Compaction moved here from `reduce` because it renumbers slots, which
        // an open undo log refers to — this is the one point where no log is
        // open and no rollback can still be required.
        //
        // Skipped entirely when nothing was recorded. Only a reduction creates
        // tombstones, `add` never does, and any reduction makes
        // `rollback_needed` true — so `!recording` means this transaction left
        // nothing to compact and nothing to commit. Without the guard, ledgers
        // that never book a cost spec pay a per-posting map lookup for nothing.
        if !recording {
            return Ok(());
        }
        // Deduplicated: a transaction with several postings on one account
        // would otherwise re-enter `compact_if_sparse` for it, and compaction
        // is O(slots) when it fires.
        let mut committed: smallvec::SmallVec<[&rustledger_core::Account; 8]> =
            smallvec::SmallVec::new();
        for posting in &txn.postings {
            if committed.contains(&&posting.account) {
                continue;
            }
            committed.push(&posting.account);
            if let Some(inv) = self.inventories.get_mut(&posting.account) {
                let inv = std::sync::Arc::make_mut(inv);
                if inv.undo_is_open() {
                    inv.commit_undo();
                }
                inv.compact_if_sparse();
            }
        }
        Ok(())
    }

    /// [`Self::apply`] for a transaction [`is_simple`] admits: every posting
    /// added to its account, in written order, through the same
    /// [`Self::augment_posting`].
    ///
    /// What it leaves out of `apply` is what such a transaction cannot use:
    ///
    /// * the reduction half of `rollback_needed` ([`Self::has_reduction`]):
    ///   it answers `false` for a transaction with every posting filled and
    ///   none carrying a cost spec, which is what `is_simple` checks;
    /// * the walk's classification ([`Self::walk_step`]): a posting with no
    ///   cost spec is never a reduction, and with none in the transaction
    ///   nothing is deferred, so every posting is `AddNow`, in order;
    /// * the `{*}` precondition and its touched set, which only a cost spec
    ///   asks for;
    /// * the commit pass, which runs only when an undo log was opened.
    ///
    /// The overflow half is still asked ([`Self::overflow_is_possible`]),
    /// and a transaction it cannot clear goes to `apply` itself, which opens
    /// the undo logs. So an `add` cannot fail here, as in `apply` when it
    /// records nothing; one that fails anyway is reported as
    /// [`BookingError::PartiallyApplied`], as there.
    ///
    /// Keep in step with `apply`: a change to how it adds a cost-less posting
    /// is a change here. In debug builds every call also runs `apply` on a
    /// copy of the accounts it touches and asserts the same inventories
    /// ([`Self::debug_assert_apply_agrees`]); `tests/simple_fast_path.rs`
    /// holds the two against each other in release builds.
    fn apply_simple(&mut self, txn: &Transaction) -> Result<(), BookingError> {
        debug_assert!(
            !self.has_reduction(txn),
            "is_simple admitted a transaction apply would treat as reducing: {txn:?}"
        );
        // Every posting on an account whose inventory this engine skips
        // (`Self::with_unread_inventories`): `apply` would add nothing, count
        // nothing toward `applied_magnitude`, and could not fail (each skipped
        // `add` is bounded ledger-wide), so there is nothing to ask or do. On
        // a ledger with nothing at cost and nothing elided that is every
        // transaction. When the drift guards run, each posting is still added
        // to its shadow inventory, which checks the bound, and `apply` is
        // compared. A fast path of its own (`FastPath::SimpleEarlyExit`):
        // switched off, such a transaction takes the adds below, each of
        // which skips its account.
        if self.simple_early_exit
            && self
                .unread
                .as_ref()
                .is_some_and(|unread| txn.postings.iter().all(|p| unread.skips(&p.account)))
        {
            if self.checking {
                let general = self.debug_general_apply(txn);
                for posting in &txn.postings {
                    if let Some(units) = posting.amount() {
                        self.debug_shadow_add(posting, units, txn.date);
                    }
                }
                self.debug_assert_apply_agrees(txn, general, FastPath::SimpleEarlyExit);
            }
            return Ok(());
        }
        if self.overflow_is_possible(txn) {
            return self.apply(txn);
        }
        if self.checking {
            let general = self.debug_general_apply(txn);
            self.augment_simple(txn)?;
            self.debug_assert_apply_agrees(txn, general, FastPath::BookingSimple);
            Ok(())
        } else {
            self.augment_simple(txn)
        }
    }

    /// [`Self::apply_simple`]'s adds: every posting of `txn` to its account,
    /// which `overflow_is_possible` has shown cannot fail.
    ///
    /// # Errors
    ///
    /// [`BookingError::PartiallyApplied`] if an add fails anyway: no undo log
    /// is open, so the earlier adds stay (#3260; a `panic!` before).
    #[inline]
    fn augment_simple(&mut self, txn: &Transaction) -> Result<(), BookingError> {
        for posting in &txn.postings {
            if let Err(error) = self.augment_posting(posting, txn.date) {
                // `overflow_is_possible` answered "cannot fail", so no log is
                // open: reported as `apply` reports a hole in its own guard
                // (#3260), not a panic.
                return Err(BookingError::partially_applied(error));
            }
        }
        Ok(())
    }

    /// The drift guard's first half: an engine holding a copy of each account
    /// `txn` touches (and nothing else; a cost-less posting reads no other
    /// account), with `apply` run on it, and what `apply` returned.
    #[cold]
    #[inline(never)]
    fn debug_general_apply(&self, txn: &Transaction) -> (Self, Result<(), BookingError>) {
        let mut general = Self {
            inventories: FxHashMap::default(),
            account_methods: FxHashMap::default(),
            ..Self::with_method(self.booking_method)
        };
        general.applied_magnitude = self.applied_magnitude;
        general.tolerance = self.tolerance.clone();
        general.mark_interpolated = self.mark_interpolated;
        general.total_cost_lot_matching = self.total_cost_lot_matching;
        // Skipping the same accounts, so both leave a skipped one without an
        // inventory (its `add` is checked on each shadow instead).
        general.unread.clone_from(&self.unread);
        for posting in &txn.postings {
            if let Some(inv) = self.inventories.get(&posting.account) {
                general.inventories.insert(
                    posting.account.clone(),
                    std::sync::Arc::new(Inventory::clone(inv)),
                );
            }
            if let Some(method) = self.account_methods.get(&posting.account) {
                general
                    .account_methods
                    .insert(posting.account.clone(), *method);
            }
        }
        let result = general.apply(txn);
        (general, result)
    }

    /// The drift guard's second half: after [`Self::apply_simple`], every
    /// account `txn` touches holds exactly what `apply` left in the copy,
    /// positions and per-currency totals alike, scale included (`Debug`
    /// prints a decimal's scale; `==` on one ignores it), and the magnitude
    /// bound moved the same. `path` is the fast path that took `txn`.
    #[cold]
    #[inline(never)]
    fn debug_assert_apply_agrees(
        &self,
        txn: &Transaction,
        (general, result): (Self, Result<(), BookingError>),
        path: FastPath,
    ) {
        rustledger_core::verify_assert!(
            path,
            result.is_ok(),
            "apply refused a transaction the simple path applied: {result:?}\n{}",
            describe_transaction(txn)
        );
        rustledger_core::verify_assert_eq!(
            path,
            self.applied_magnitude,
            general.applied_magnitude,
            "the simple path and apply moved the magnitude bound differently: {}",
            describe_transaction(txn)
        );
        for posting in &txn.postings {
            let ours = self.inventories.get(&posting.account);
            let theirs = general.inventories.get(&posting.account);
            let shape = |inv: Option<&std::sync::Arc<Inventory>>| {
                inv.map(|inv| {
                    let positions = format!("{:?}", inv.positions().collect::<Vec<_>>());
                    let totals: Vec<String> = txn
                        .postings
                        .iter()
                        .filter_map(|p| p.amount())
                        .map(|units| format!("{:?}", inv.units(&units.currency)))
                        .collect();
                    (positions, totals)
                })
            };
            rustledger_core::verify_assert_eq!(
                path,
                shape(ours),
                shape(theirs),
                "the simple path and apply left {} differently: {}",
                posting.account,
                describe_transaction(txn)
            );
        }
    }

    /// What [`Self::book_and_interpolate_with_gains`] needs before it books
    /// `txn`: its tolerances, `txn` with any currency-less units number given
    /// its currency (`None` when there is none, which is almost always), and
    /// the currencies of its cost specs written without one (#2571).
    /// [`Self::book_interpolate_apply`] takes the same two steps in the same
    /// order: `pre_book_with` computes the tolerances of a transaction it
    /// interpolates (possibly on another thread), and
    /// [`Self::book_interpolate_apply_pre_booked`] those of every other one,
    /// then the resolution. Change all three together.
    ///
    /// The order is the point. Tolerances come from the transaction AS
    /// WRITTEN, matching beancount's `booking_full.book`, which infers them
    /// from `entry.postings` before resolving any `{}` and before such a
    /// posting gets its currency. Deriving them after booking would feed the
    /// lot's 26-digit per-unit cost into the tolerance and silently disable
    /// quantization (see `interpolate_with_tolerance_map`); deriving them
    /// after resolving let the posting's own precision loosen its currency,
    /// so an auto-posting beside `42.5` booked `-32.400 USD` where beancount
    /// books `-32.377 USD` (#2465).
    fn prepare(&self, txn: &Transaction) -> Result<Prepared, InterpolationError> {
        // The balance check's tolerances, rounded down, and the grid
        // interpolation rounds to, rounded to nearest (#2582 review).
        let tolerances = crate::interpolation_tolerances(txn, &self.tolerance.options());
        let (resolved, cost_currencies) = self.resolve_elided_currencies(txn)?;
        Ok(Prepared {
            tolerances,
            resolved,
            cost_currencies,
        })
    }

    /// `txn` with every units number written without a currency
    /// (`Assets:Foo  42.50`) given one, every posting with no units but a
    /// cost or price (`Assets:Cash  @ 1.25 USD`) given its units currency
    /// (#3413), and every price number written without a currency beside a
    /// missing units number given one, or `None` when it has no such posting;
    /// and the currency of every cost spec written without one that
    /// beancount's rule resolves (#2571).
    ///
    /// The rule is beancount's — see
    /// [`crate::interpolate::resolve_elided_currencies`] — and this is
    /// the only caller that can apply all of it, because it reads the
    /// accounts' running balances (#2465). It runs before booking, because
    /// booking a reduction needs the commodity, and the cost currency, to
    /// find the lot. Both are resolved from the transaction AS WRITTEN, in
    /// one pass: resolving the units first would change which cost
    /// currencies resolve.
    fn resolve_elided_currencies(
        &self,
        txn: &Transaction,
    ) -> Result<(Option<Transaction>, crate::interpolate::ElidedCosts), InterpolationError> {
        let units_elided = txn.postings.iter().any(|p| currency_from_balance(p));
        let cost_elided = txn
            .postings
            .iter()
            .any(|p| p.cost.as_ref().is_some_and(|c| c.currency.is_none()));
        if !units_elided && !cost_elided {
            return Ok((None, crate::interpolate::ElidedCosts::default()));
        }
        let mut resolved =
            crate::interpolate::resolve_elided_currencies(txn, |account| self.held(account));
        let costs = std::mem::take(&mut resolved.costs);
        if !units_elided {
            return Ok((None, costs));
        }
        let prices = std::mem::take(&mut resolved.prices);
        let units = resolved.units_or_refuse(txn)?;
        let mut txn = txn.clone();
        for (idx, currency) in units {
            let posting = &mut txn.postings[idx];
            match posting.units {
                Some(IncompleteAmount::NumberOnly(number)) => {
                    posting.units = Some(IncompleteAmount::Complete(Amount::new(number, currency)));
                }
                // No units beside a cost or price: the number is left to
                // interpolation, as for `EUR @ 1.25 USD` written (#3413).
                None => posting.units = Some(IncompleteAmount::CurrencyOnly(currency)),
                _ => {}
            }
        }
        for (idx, currency) in prices {
            if let Some(price) = txn.postings[idx].price.as_deref_mut()
                && let Some(IncompleteAmount::NumberOnly(number)) = price.amount
            {
                price.amount = Some(IncompleteAmount::Complete(Amount::new(number, currency)));
            }
        }
        Ok((Some(txn), costs))
    }

    /// Book and interpolate a transaction.
    ///
    /// This fills in empty cost specs, then interpolates any missing amounts. Thin
    /// wrapper over [`Self::book_and_interpolate_with_gains`] that discards the
    /// realized gains — a single implementation so the two cannot drift.
    pub fn book_and_interpolate(
        &self,
        txn: &Transaction,
    ) -> Result<InterpolationResult, BookingError> {
        Ok(self.book_and_interpolate_with_gains(txn)?.0)
    }

    /// Whether a posting has a cost spec but no units for `book` to match it
    /// by: its units are elided (`Assets:B  X {10.00 EUR}`), to be solved by
    /// interpolation (#2647).
    const fn is_unmatched_cost_posting(posting: &Posting) -> bool {
        posting.cost.is_some() && !matches!(posting.units, Some(IncompleteAmount::Complete(_)))
    }

    /// The transaction as if its author had written the units interpolation
    /// solves for its elided-units cost postings, or `None` when it has none
    /// (#2647).
    ///
    /// `book` matches lots only for postings whose units are written, so such
    /// a posting used to be booked by nobody: interpolation solved its units
    /// and `apply` reduced the inventory, which recorded no disposal (no
    /// capital gain at all), kept the written cost on an AVERAGE sale instead
    /// of the pool's exact one, and skipped the checks a written-units sale
    /// gets (#2603, #2589). Instead, the units are solved first, from `booked`
    /// (the transaction booked as written), and the caller books the result
    /// from scratch. A sale written either way then takes the one path, and
    /// books, reports and checks the same.
    ///
    /// Deliberately not beancount's answer (3.2): it books an elided-units
    /// sale as a new, undated lot of negative units beside the lots it should
    /// have reduced (`-1.5 X {12.50 USD}` next to `2.5 X {12.50 USD, …}`),
    /// while the same sale with its units written reduces them. The written
    /// form is the correct one, and this books the elided form as it.
    ///
    /// `book` neither drops nor expands an unmatched posting, so the k-th one
    /// in `booked` is the k-th one in `txn`; interpolation fills postings in
    /// place and only appends.
    fn with_solved_units(
        txn: &Transaction,
        booked: &Transaction,
        tolerances: &crate::InterpolationTolerances,
        options: &crate::ToleranceOptions<'_>,
    ) -> Result<Option<Transaction>, BookingError> {
        let in_booked: smallvec::SmallVec<[usize; 2]> = booked
            .postings
            .iter()
            .enumerate()
            .filter(|(_, p)| Self::is_unmatched_cost_posting(p))
            .map(|(i, _)| i)
            .collect();
        if in_booked.is_empty() {
            return Ok(None);
        }
        let solved = crate::interpolate::interpolate_with_interpolation_tolerances(
            booked, tolerances, options,
        )?;
        let mut written = txn.clone();
        let targets = written
            .postings
            .iter_mut()
            .filter(|p| Self::is_unmatched_cost_posting(p));
        for (posting, &i) in targets.zip(&in_booked) {
            if let Some(units @ IncompleteAmount::Complete(_)) = solved
                .transaction
                .postings
                .get(i)
                .and_then(|p| p.units.clone())
            {
                posting.units = Some(units);
                // Solved, not written: booking copies the flag to every lot
                // it splits the posting into (#3414). With marks on, `txn`
                // came flagged already.
                posting.solved.insert(SolvedNumbers::UNITS);
            }
        }
        Ok(Some(written))
    }

    /// Book, interpolate and apply `txn` in one step, mutating it in place.
    ///
    /// The three are one step because they share a failure rule: a transaction
    /// that fails any of them is set aside by `run_booking` and merged back
    /// into the ledger by `finalize`, so a user sees it, and it must read as
    /// the author wrote it. Splitting them would hand the caller a
    /// half-interpolated transaction to put back.
    ///
    /// This exists so the common path stops cloning. `book_and_interpolate_
    /// with_gains` hands back an owned transaction the caller assigns over the
    /// original, so every transaction paid a full clone and the original's
    /// drop — 6.9M and 6.0M instructions on a 10,000-transaction ledger, 7.7%
    /// of a warm `check` — to keep a rare failure undoable. Interpolation
    /// touches one or two postings, so `Rollback` saves those instead.
    ///
    /// # Errors
    ///
    /// Any booking, interpolation or apply failure. On every one of them
    /// `txn` is left exactly as it was passed in.
    pub fn book_interpolate_apply(
        &mut self,
        txn: &mut Transaction,
    ) -> Result<Vec<CapitalGain>, BookingError> {
        self.book_interpolate_apply_recorded(txn)
            .map(|applied| applied.gains)
    }

    /// [`Self::book_interpolate_apply`], also handing back what booking
    /// established about the transaction beyond its gains
    /// ([`AppliedTransaction`]), for a caller that records it for the
    /// validator ([`crate::BookingRecord`]). One implementation:
    /// `book_interpolate_apply` is this, keeping the gains.
    ///
    /// # Errors
    ///
    /// As [`Self::book_interpolate_apply`].
    pub fn book_interpolate_apply_recorded(
        &mut self,
        txn: &mut Transaction,
    ) -> Result<AppliedTransaction, BookingError> {
        let stage = pre_book_with(
            txn,
            &self.tolerance.options(),
            self.mark_interpolated,
            self.general_path_only,
            self.checking,
        );
        self.finish_booking(txn, stage)
    }

    /// The part of booking that reads no running balance, as a
    /// [`PreBooker`]: this engine's tolerance knobs and marking switch,
    /// owned, so it can pre-book on other threads while the engine books.
    #[must_use]
    pub fn pre_booker(&self) -> PreBooker {
        PreBooker {
            tolerance: self.tolerance.clone(),
            mark_interpolated: self.mark_interpolated,
            general_path_only: self.general_path_only,
            checking: self.checking,
        }
    }

    /// [`Self::book_interpolate_apply`] for a transaction this engine's
    /// [`Self::pre_booker`] has already pre-booked (`pre`): the rest of
    /// booking, the part that reads and writes the running balances.
    ///
    /// `book_interpolate_apply` is exactly [`PreBooker::pre_book`] then this,
    /// one implementation, so a caller that pre-books transactions ahead of
    /// time on other threads books them as `book_interpolate_apply` would,
    /// provided it hands each `pre` back with the transaction it came from,
    /// untouched since, in booking order. The loader does (`run_booking`).
    ///
    /// # Errors
    ///
    /// As [`Self::book_interpolate_apply`]; on every one `txn` is left as it
    /// was before `pre_book`.
    pub fn book_interpolate_apply_pre_booked(
        &mut self,
        txn: &mut Transaction,
        pre: PreBooked,
    ) -> Result<AppliedTransaction, BookingError> {
        self.finish_booking(txn, pre.0.unboxed())
    }

    /// The second half of [`Self::book_interpolate_apply`], the one both entry
    /// points share: `stage` is what `pre_book_with` made of `txn`.
    fn finish_booking(
        &mut self,
        txn: &mut Transaction,
        stage: PreBookStage<crate::interpolate::Rollback>,
    ) -> Result<AppliedTransaction, BookingError> {
        let tolerances = match stage {
            PreBookStage::Deferred => {
                // The balance check's tolerances, rounded down, and the grid
                // interpolation rounds to, rounded to nearest (#2582 review),
                // from the transaction as written, as `pre_book_with` computes
                // them for the transactions it interpolates.
                crate::interpolation_tolerances(txn, &self.tolerance.options())
            }
            PreBookStage::Interpolated { undo, marked } => {
                // `book_interpolate_apply_with`'s fast path past its
                // interpolation, with `book_interpolate_apply_marked`'s
                // removal of the marks on failure.
                let residual_zero = undo.residual_zero();
                if let Err(e) = self.apply(txn) {
                    undo.restore(txn);
                    if marked {
                        unmark(txn);
                    }
                    return Err(e);
                }
                return Ok(AppliedTransaction {
                    gains: Vec::new(),
                    unclassified: Vec::new(),
                    residual_zero,
                });
            }
            PreBookStage::Simple { residual_zero } => {
                // Nothing was written to `txn`, so a refusal leaves it as
                // written with nothing to restore.
                self.apply_simple(txn)?;
                return Ok(AppliedTransaction {
                    gains: Vec::new(),
                    unclassified: Vec::new(),
                    residual_zero,
                });
            }
            PreBookStage::Failed(e) => return Err(e.into()),
        };
        // A units number written without its currency is rare, and resolving
        // it rewrites the posting, so that path works on a copy and commits it
        // only once everything has succeeded (#2465).
        let (resolved, cost_currencies) = self.resolve_elided_currencies(txn)?;
        if let Some(mut resolved) = resolved {
            let applied =
                self.book_interpolate_apply_marked(&mut resolved, &tolerances, &cost_currencies)?;
            *txn = resolved;
            return Ok(applied);
        }
        self.book_interpolate_apply_marked(txn, &tolerances, &cost_currencies)
    }

    /// [`Self::book_interpolate_apply_with`], marking the postings it
    /// interpolates ([`Posting::solved`], and the metadata key too when
    /// [`Self::with_interpolated_marks`] is on).
    ///
    /// The marks go on after `prepare` has computed the tolerances, which
    /// must not see them (the tolerance leaves a marked posting out), and
    /// come off again if booking fails, so a failed transaction reads as
    /// written: no marked posting exists before booking, as a ledger cannot
    /// write the key.
    fn book_interpolate_apply_marked(
        &mut self,
        txn: &mut Transaction,
        tolerances: &crate::InterpolationTolerances,
        cost_currencies: &crate::interpolate::ElidedCosts,
    ) -> Result<AppliedTransaction, BookingError> {
        let marked = mark_unsolved_numbers(txn, self.mark_interpolated);
        let result = self.book_interpolate_apply_with(txn, tolerances, cost_currencies);
        if result.is_err() && marked {
            unmark(txn);
        }
        result
    }

    /// [`Self::book_interpolate_apply`] with the tolerances already computed
    /// from the transaction as written.
    fn book_interpolate_apply_with(
        &mut self,
        txn: &mut Transaction,
        tolerances: &crate::InterpolationTolerances,
        cost_currencies: &crate::interpolate::ElidedCosts,
    ) -> Result<AppliedTransaction, BookingError> {
        // Fast path, as in `book_and_interpolate_with_gains`: with no cost
        // specs `book` is an identity, so interpolate the transaction itself.
        if !txn.postings.iter().any(|p| p.cost.is_some()) {
            let undo = crate::interpolate::interpolate_in_place_undoable_with(
                txn,
                tolerances,
                &self.tolerance.options(),
            )?;
            let residual_zero = undo.residual_zero();
            if let Err(e) = self.apply(txn) {
                undo.restore(txn);
                return Err(e);
            }
            return Ok(AppliedTransaction {
                gains: Vec::new(),
                unclassified: Vec::new(),
                residual_zero,
            });
        }
        // Slow path: `book` already produces an owned transaction, so work on
        // that and commit only once apply has succeeded. Nothing needs undoing
        // — `txn` is not touched until the end.
        let mut booked = self.book_with_live(txn, cost_currencies)?;
        if let Some(written) = Self::with_solved_units(
            txn,
            &booked.transaction,
            tolerances,
            &self.tolerance.options(),
        )? {
            booked = self.book_with_live(&written, cost_currencies)?;
        }
        let mut candidate = booked.transaction;
        mark_unsolved_costs(&mut candidate, self.mark_interpolated);
        // The verdict is of `candidate` as interpolated, which is what `txn`
        // becomes: nothing writes to it after this.
        let residual_zero = crate::interpolate::interpolate_in_place_undoable_with(
            &mut candidate,
            tolerances,
            &self.tolerance.options(),
        )?
        .residual_zero();
        self.apply(&candidate)?;
        // The reductions without a sale price, now that interpolation has
        // solved the rest of the transaction: sales, transfers, or neither
        // (#3358).
        let mut gains = booked.gains;
        let classified = crate::disposal::classify(
            &candidate,
            booked.unpriced,
            !gains.is_empty(),
            &self.account_types,
        );
        gains.extend(classified.gains);
        *txn = candidate;
        Ok(AppliedTransaction {
            gains,
            unclassified: classified.unclassified,
            residual_zero,
        })
    }

    /// Book and interpolate a transaction, also returning the per-lot
    /// [`CapitalGain`]s `book` computed for it.
    ///
    /// The loader's booking pass uses this so realized gains are captured **once**,
    /// during canonical booking (in booking order, with the ledger's own method,
    /// before `@@` normalization), and exposed on the `Ledger` — rather than each
    /// consumer re-booking the stream and re-deriving them.
    ///
    /// # Errors
    /// Returns a [`BookingError`] if the transaction cannot be booked (e.g. an
    /// ambiguous or unmatched cost reduction) or interpolated (unresolved elided
    /// amounts).
    pub fn book_and_interpolate_with_gains(
        &self,
        txn: &Transaction,
    ) -> Result<(InterpolationResult, Vec<CapitalGain>), BookingError> {
        let Prepared {
            tolerances,
            resolved,
            cost_currencies,
        } = self.prepare(txn)?;
        let txn = resolved.as_ref().unwrap_or(txn);
        // Marked after `prepare`, as in `book_interpolate_apply_marked`, and
        // on a copy, so the caller's transaction is never touched. Only the
        // plugin-visible key needs the copy: the flag (#3414) is set by
        // interpolation on every posting it solves, by `with_solved_units`
        // on an elided-units sale, and by `mark_unsolved_costs` on a solved
        // `{}`, all on transactions this function already owns.
        let marked_copy;
        let txn = if self.mark_interpolated && has_unsolved_numbers(txn) {
            let mut copy = txn.clone();
            mark_unsolved_numbers(&mut copy, self.mark_interpolated);
            marked_copy = copy;
            &marked_copy
        } else {
            txn
        };
        // Fast path: with no cost specs, `book` is an identity that only clones
        // `txn` verbatim (profiling flagged that clone as ~6 MB / 10k txns — the
        // common case), and it realizes no gains. In the fast path `book(txn)`'s
        // transaction *equals* `txn`, so `interpolate(&book(txn).transaction)` is
        // provably identical to `interpolate(txn)`. Interpolate the original
        // directly, skip the clone, and return no gains (an empty `Vec` does not
        // allocate).
        let options = self.tolerance.options();
        if !txn.postings.iter().any(|p| p.cost.is_some()) {
            return Ok((
                crate::interpolate::interpolate_with_interpolation_tolerances(
                    txn,
                    &tolerances,
                    &options,
                )?,
                Vec::new(),
            ));
        }
        // First book (fill in costs + compute gains), then interpolate amounts.
        let mut booked = self.book_with(txn, &cost_currencies)?;
        if let Some(written) =
            Self::with_solved_units(txn, &booked.transaction, &tolerances, &options)?
        {
            booked = self.book_with(&written, &cost_currencies)?;
        }
        mark_unsolved_costs(&mut booked.transaction, self.mark_interpolated);
        let result = crate::interpolate::interpolate_with_interpolation_tolerances(
            &booked.transaction,
            &tolerances,
            &options,
        )?;
        // Sales without a sale price, as `book_interpolate_apply` classifies
        // them (#3358). One it cannot attribute is left out here: this entry
        // point has no place to report it, and the booking pipeline does.
        let mut gains = booked.gains;
        let classified = crate::disposal::classify(
            &result.transaction,
            booked.unpriced,
            !gains.is_empty(),
            &self.account_types,
        );
        gains.extend(classified.gains);
        Ok((result, gains))
    }
}

/// Every account's inventory, sorted by account: what [`account_balances`]
/// returns.
pub type Balances = std::collections::BTreeMap<rustledger_core::Account, Inventory>;

/// Why [`account_balances`] could not realize a ledger.
#[derive(Debug, Clone, Error)]
pub enum RealizeError {
    /// Replaying a booked transaction failed.
    #[error(transparent)]
    Booking(#[from] BookingError),
    /// Presenting an AVERAGE account's pool left `Decimal`'s range.
    #[error(transparent)]
    Overflow(#[from] rustledger_core::OverflowError),
}

/// Every account's inventory after the booked `directives`, as reports show it.
///
/// The one realization `balances`, `balsheet`, `income` and the semantic
/// differential's snapshot all read, so none of them re-derives it (#1726,
/// where copies of this loop drifted between reports).
///
/// Realization goes through the booking engine ([`BookingEngine::apply`]), so
/// held commodities keep their lots at cost and reductions match those lots by
/// each account's booking method, the machinery the loader's book phase uses.
/// The engine is built with the ledger's own default method
/// ([`BookingEngine::for_ledger`]), not STRICT: under a global `option
/// "booking_method" "NONE"` a STRICT replay reads a booked augmentation as a
/// reduction and fails (#2386). An AVERAGE account is shown as its pools
/// ([`BookingEngine::into_presented_inventories`], #2543).
///
/// `directives` must be booked (costs resolved, interpolations applied):
/// that is `apply`'s precondition. Accounts come out sorted, so a caller's
/// rows are stable across runs.
///
/// The loader's booking pass already makes these `Inventory` calls on the
/// stream it books, so it can hand the same map over without a replay
/// (`rustledger_loader::LoadOptions::retain_balances`, read by the whole-ledger
/// balance reports); `booked_balances_test` in `rustledger-loader` pins the two
/// equal, scale included, on the whole corpus.
///
/// `rustledger_returns::terminal_value` re-derives this loop with an
/// `<= end_date` filter (it cannot take a filtered slice without a copy); if
/// the realization here changes, update that copy in lockstep.
///
/// # Errors
///
/// [`RealizeError::Booking`] when replaying a transaction fails (a running
/// balance leaving `Decimal`'s range included), [`RealizeError::Overflow`]
/// when an AVERAGE pool does (#1863): a report prints these inventories as
/// exact totals, so an unrepresentable one must abort rather than render a
/// clamped figure.
pub fn account_balances(
    directives: &[Directive],
    booking_method: BookingMethod,
) -> Result<Balances, RealizeError> {
    let mut engine = BookingEngine::for_ledger(booking_method, directives);
    for directive in directives {
        if let Directive::Transaction(txn) = directive {
            engine.apply(txn)?;
        }
    }
    Ok(engine.into_presented_inventories()?.into_iter().collect())
}

/// Whether interpolation must solve the units number of `posting`: they are
/// elided, or written as a bare currency. A number written without its
/// currency is not one: its currency is inferred, its number is not.
const fn units_unsolved(posting: &Posting) -> bool {
    matches!(
        posting.units,
        None | Some(IncompleteAmount::CurrencyOnly(_))
    )
}

/// Whether interpolation must solve the price number of `posting`: a bare
/// `@` / `@@`, or one with a currency only.
fn price_unsolved(posting: &Posting) -> bool {
    posting
        .price
        .as_deref()
        .is_some_and(|price| matches!(price.amount, None | Some(IncompleteAmount::CurrencyOnly(_))))
}

/// Whether a currency of `posting` that is not written may come from its
/// account's running balance (`resolve_elided_currencies`, beancount's
/// `categorize_by_currency`), so booking must resolve it before
/// interpolating: a units number without its currency (`42.50`, #2465), no
/// units at all beside a cost or price (`@ 1.25 USD`, #3413), or a price
/// number without its currency beside a missing units number (`@ 1.25`).
/// A cost spec's own currency is the other such case, which booking reads
/// the balances for anyway.
fn currency_from_balance(posting: &Posting) -> bool {
    match posting.units {
        Some(IncompleteAmount::NumberOnly(_)) => true,
        None => posting.cost.is_some() || posting.price.is_some(),
        Some(IncompleteAmount::CurrencyOnly(_)) => {
            posting.cost.is_none()
                && matches!(
                    posting.price.as_deref().and_then(|p| p.amount.as_ref()),
                    Some(IncompleteAmount::NumberOnly(_))
                )
        }
        Some(IncompleteAmount::Complete(_)) => false,
    }
}

/// Whether any posting of `txn` has a units or price number for
/// interpolation to solve.
fn has_unsolved_numbers(txn: &Transaction) -> bool {
    txn.postings
        .iter()
        .any(|p| units_unsolved(p) || price_unsolved(p))
}

/// Mark the postings of the transaction as written whose units or price
/// number interpolation will solve, returning whether it marked any (see
/// [`mark`]: always [`Posting::solved`], #3414, with the number it is,
/// #3423, and with `meta` the key plugins read, #2653). Marked before
/// booking because booking matches lots for a reduction whose units were
/// solved, and copies a posting it splits, mark included. A cost number is
/// marked after booking, by [`mark_unsolved_costs`]: only then is a `{}`
/// that matched a lot told from one interpolation fills.
fn mark_unsolved_numbers(txn: &mut Transaction, meta: bool) -> bool {
    let mut marked = false;
    for posting in &mut txn.postings {
        // Both on one posting is two unknowns, which interpolation refuses
        // (and `unmark` then clears).
        if units_unsolved(posting) {
            mark(posting, SolvedNumbers::UNITS, meta);
            marked = true;
        }
        if price_unsolved(posting) {
            mark(posting, SolvedNumbers::PRICE, meta);
            marked = true;
        }
    }
    marked
}

/// Mark the postings of a booked transaction whose cost number
/// interpolation will solve: an augmentation's `{}`, `{USD}` or
/// `{2024-01-01}`. Booking has replaced every matched reduction's spec with
/// its lot's cost by now.
fn mark_unsolved_costs(txn: &mut Transaction, meta: bool) {
    for posting in &mut txn.postings {
        if posting.cost.as_deref().is_some_and(|c| c.number.is_none()) {
            mark(posting, SolvedNumbers::COST, meta);
        }
    }
}

/// Mark `solved` as solved on `posting`: [`Posting::solved`], which the
/// balance check reads (#3414, #3423) and which costs nothing to set, and
/// with `meta` the [`rustledger_core::AUTOMATIC_META`] key plugins read
/// (#2653), which allocates, so it is written only when a plugin will run
/// ([`BookingEngine::with_interpolated_marks`]). The key says only that a
/// number was solved, not which.
fn mark(posting: &mut Posting, solved: SolvedNumbers, meta: bool) {
    posting.solved.insert(solved);
    if meta {
        posting.meta.insert(
            rustledger_core::AUTOMATIC_META.to_string(),
            rustledger_core::MetaValue::Bool(true),
        );
    }
}

/// Undo [`mark`] on every posting of `txn`, whose booking failed, so it
/// reads as written: no posting is marked before booking.
fn unmark(txn: &mut Transaction) {
    for posting in &mut txn.postings {
        posting.solved = SolvedNumbers::NONE;
        posting.meta.remove(rustledger_core::AUTOMATIC_META);
    }
}

/// Remove [`rustledger_core::AUTOMATIC_META`] from every posting of `txn`:
/// the marks [`BookingEngine::with_interpolated_marks`] adds, once the
/// plugins that read them have run.
///
/// What a mark says is kept in [`Posting::solved`], which the balance
/// check reads as beancount's reads the mark (#3414). A posting the plugins
/// passed back through their wire format, which carries the mark but not
/// the flag, gets the flag back here, and so does a posting a plugin marked
/// itself (`split_expenses`), which beancount's check leaves out as well.
///
/// The mark does not say which number was solved, so such a posting gets
/// [`SolvedNumbers::UNRECORDED`], for which the exact balance tier takes
/// the smallest rounding allowance any of its numbers could have
/// (`solved_number_allowance` in this crate's `lib.rs`, which names this
/// site). A posting that kept its flag, because the plugins passed the
/// transaction through untouched, keeps the numbers booking recorded.
pub fn clear_interpolated_marks(txn: &mut Transaction) {
    for posting in &mut txn.postings {
        if posting
            .meta
            .remove(rustledger_core::AUTOMATIC_META)
            .is_some()
            && posting.solved.is_empty()
        {
            posting.solved = SolvedNumbers::UNRECORDED;
        }
    }
}

/// The part of [`BookingEngine::book_interpolate_apply`] that reads no
/// running balance, so it can run for many transactions at once, on other
/// threads, ahead of the engine (from [`BookingEngine::pre_booker`]).
///
/// What a transaction's booking reads besides the transaction itself:
///
/// - its tolerances: only the transaction as written and the ledger's
///   tolerance options, which this holds (`interpolation_tolerances`);
/// - the currency of a units number or cost spec written without one: the
///   running balances, so it is left to the engine;
/// - the lots a reduction matches (`book_with`), and the costs interpolation
///   then solves against: the running balances, left to the engine;
/// - `apply`: writes the running balances, in booking order, left to the
///   engine.
///
/// So a transaction with no cost spec and no currency-less units number,
/// which is nearly every transaction of most ledgers, is interpolated here
/// in full, from itself and its tolerances; every other one is left whole
/// to the engine.
#[derive(Debug, Clone)]
pub struct PreBooker {
    tolerance: crate::TolerancePolicy,
    mark_interpolated: bool,
    general_path_only: bool,
    /// The engine's [`BookingEngine::checking`].
    checking: bool,
}

impl PreBooker {
    /// Pre-book `txn`: see [`PreBooker`]. It may interpolate `txn` in place;
    /// [`BookingEngine::book_interpolate_apply_pre_booked`] puts it back as
    /// written if its booking then fails.
    #[must_use]
    pub fn pre_book(&self, txn: &mut Transaction) -> PreBooked {
        PreBooked(
            pre_book_with(
                txn,
                &self.tolerance.options(),
                self.mark_interpolated,
                self.general_path_only,
                self.checking,
            )
            .boxed(),
        )
    }
}

/// A transaction [`PreBooker::pre_book`] has pre-booked, for
/// [`BookingEngine::book_interpolate_apply_pre_booked`] to finish.
///
/// Its undo record is boxed. Unboxed it made every one 320 bytes, and the
/// loader hands a chunk of them from the pre-booking threads to the booking
/// thread: on a ledger of lots, where nearly all are a small `Deferred`, that
/// traffic cost the booking thread 5% (the 1M-transaction `fifo` profile).
/// [`BookingEngine::book_interpolate_apply`], which hands nothing across
/// threads, keeps it inline and allocates nothing.
pub struct PreBooked(PreBookStage<Box<crate::interpolate::Rollback>>);

/// What `pre_book_with` made of a transaction, `U` holding its undo record.
enum PreBookStage<U> {
    /// Nothing done: the transaction reads running balances (it has a cost
    /// spec or a currency-less units number), so the engine books all of it.
    /// Its tolerances alone could be computed ahead, but they are a small
    /// share of such a booking, and handing their maps from one thread to
    /// another cost more than computing them in place (`investment` profile).
    Deferred,
    /// Interpolated in place (a transaction with no cost spec and no
    /// currency-less units number), with what undoes it, and whether its
    /// postings were marked. Only `apply` is left.
    Interpolated { undo: U, marked: bool },
    /// Nothing to do but `apply` ([`is_simple`]): every number is written and
    /// no posting carries a cost spec, so interpolation would write nothing
    /// and the transaction is as written. `residual_zero` is the balance
    /// check's fast tier on it ([`crate::residual_is_zero`]), what
    /// interpolation's [`crate::Rollback::residual_zero`] would have said.
    /// No undo record, so nothing to box across threads either.
    Simple { residual_zero: bool },
    /// Interpolating failed, and the transaction is as written again.
    Failed(InterpolationError),
}

impl PreBookStage<crate::interpolate::Rollback> {
    fn boxed(self) -> PreBookStage<Box<crate::interpolate::Rollback>> {
        match self {
            Self::Deferred => PreBookStage::Deferred,
            Self::Interpolated { undo, marked } => PreBookStage::Interpolated {
                undo: Box::new(undo),
                marked,
            },
            Self::Simple { residual_zero } => PreBookStage::Simple { residual_zero },
            Self::Failed(e) => PreBookStage::Failed(e),
        }
    }
}

impl PreBookStage<Box<crate::interpolate::Rollback>> {
    fn unboxed(self) -> PreBookStage<crate::interpolate::Rollback> {
        match self {
            Self::Deferred => PreBookStage::Deferred,
            Self::Interpolated { undo, marked } => PreBookStage::Interpolated {
                undo: *undo,
                marked,
            },
            Self::Simple { residual_zero } => PreBookStage::Simple { residual_zero },
            Self::Failed(e) => PreBookStage::Failed(e),
        }
    }
}

/// [`PreBooker::pre_book`] with its knobs borrowed, which is how
/// [`BookingEngine::book_interpolate_apply`] runs it.
///
/// Every step here is the one `book_interpolate_apply` ran, in its order:
/// the tolerances from the transaction as written, then the marks, then the
/// fast path's interpolation. `resolve_elided_currencies` came between the
/// tolerances and the marks there; for a transaction this interpolates it
/// resolves nothing and reads nothing (it has neither a cost spec nor a
/// currency-less units number), so skipping it changes nothing.
///
/// A transaction [`is_simple`] admits skips all three: see there.
fn pre_book_with(
    txn: &mut Transaction,
    tolerance: &crate::ToleranceOptions<'_>,
    mark_interpolated: bool,
    general_path_only: bool,
    checking: bool,
) -> PreBookStage<crate::interpolate::Rollback> {
    if !general_path_only && is_simple(txn) {
        let residual_zero = crate::residual_is_zero(txn);
        if checking {
            debug_assert_pre_book_agrees(txn, tolerance, mark_interpolated, residual_zero);
        }
        return PreBookStage::Simple { residual_zero };
    }
    pre_book_general(txn, tolerance, mark_interpolated)
}

/// Whether `txn` books by the simple fast path: every posting's units are
/// written in full (`Complete`), no posting carries a cost spec, and every
/// price is written in full or absent. Decided from the transaction alone,
/// so the pre-booking threads decide it.
///
/// For such a transaction the general path does nothing that shows:
///
/// - **Tolerances** feed only interpolation's grid, for the numbers it
///   solves, and there are none. Not computed.
/// - **Marks** go only on a posting with a units or price number to solve
///   (`mark_unsolved_numbers`): none.
/// - **Interpolation** writes nothing: nothing is missing, no `{}` cost to
///   infer, no price to complete, and so nothing to prune. It refuses
///   nothing either: every refusal it can make names an unknown, a cost
///   spec, or a currency-less number. What it hands on is only its verdict,
///   [`crate::Rollback::residual_zero`], which for an untouched transaction
///   is defined as the balance check's fast tier; that is computed
///   instead, once, by [`crate::residual_is_zero`].
/// - **Booking** (`book_with`) is skipped by the general path too for a
///   transaction without a cost spec, which realizes no gain.
/// - **`apply`** adds every posting; [`BookingEngine::apply_simple`] does
///   that with the classification it cannot use left out.
///
/// The interpolation half of that is a claim about `interpolate_inner`
/// (`interpolate.rs`), whose own comment points back here: a change that
/// makes interpolation write to, or refuse, a transaction this admits must
/// narrow this. In debug builds every admitted transaction also goes
/// through the general pre-booking, on a copy, which must leave it
/// unchanged with the same verdict ([`debug_assert_pre_book_agrees`]), and
/// `apply_simple` replays `apply` the same way; `tests/simple_fast_path.rs`
/// compares the two paths on generated ledgers in release builds.
fn is_simple(txn: &Transaction) -> bool {
    txn.postings.iter().all(|p| {
        matches!(p.units, Some(IncompleteAmount::Complete(_)))
            && p.cost.is_none()
            && p.price
                .as_deref()
                .is_none_or(|price| matches!(price.amount, Some(IncompleteAmount::Complete(_))))
    })
}

/// The drift guard of [`is_simple`]'s pre-booking half: the general
/// pre-booking, on a copy of `txn`, interpolates it to exactly what it was,
/// marks nothing, and reaches the same `residual_zero`. `Debug` is compared,
/// not `==`, so a number written at another scale is a difference. Run when
/// the drift guards run (debug builds, and verify mode).
#[cold]
#[inline(never)]
fn debug_assert_pre_book_agrees(
    txn: &Transaction,
    tolerance: &crate::ToleranceOptions<'_>,
    mark_interpolated: bool,
    residual_zero: bool,
) {
    use rustledger_core::fast_paths::diverged;
    let path = FastPath::BookingSimple;
    let mut general = txn.clone();
    match pre_book_general(&mut general, tolerance, mark_interpolated) {
        PreBookStage::Interpolated { undo, marked } => {
            rustledger_core::verify_assert!(
                path,
                !marked,
                "the general path marked a simple transaction: {}",
                describe_transaction(txn)
            );
            rustledger_core::verify_assert_eq!(
                path,
                undo.residual_zero(),
                residual_zero,
                "interpolation's residual verdict and residual_is_zero disagree: {}",
                describe_transaction(txn)
            );
            rustledger_core::verify_assert_eq!(
                path,
                format!("{general:?}"),
                format!("{txn:?}"),
                "interpolation wrote to a transaction is_simple admitted: {}",
                describe_transaction(txn)
            );
        }
        PreBookStage::Deferred => diverged(
            path,
            format_args!(
                "the general path deferred a simple transaction: {}",
                describe_transaction(txn)
            ),
        ),
        PreBookStage::Simple { .. } => unreachable!("pre_book_general never answers Simple"),
        PreBookStage::Failed(e) => diverged(
            path,
            format_args!(
                "interpolation refused a transaction is_simple admitted ({e}): {}",
                describe_transaction(txn)
            ),
        ),
    }
}

/// The drift guard of `UnreadInventories`: booking `did` (read, reduced) the
/// inventory of `account`, which `UnreadInventories` said booking never
/// reads. Out of line, so the readers it guards stay small.
#[cold]
#[inline(never)]
fn unread_drift(account: &rustledger_core::Account, did: &str) -> ! {
    rustledger_core::fast_paths::diverged(
        FastPath::UnreadInventories,
        format_args!(
            "booking {did} the inventory of {account}, which UnreadInventories said \
             booking never reads: the predicate and the readers have drifted"
        ),
    )
}

/// A transaction, for a drift guard's report: its date, payee and narration,
/// where its postings lie in its file, and the whole of it.
fn describe_transaction(txn: &Transaction) -> String {
    let span = txn
        .postings
        .first()
        .map(|p| p.span.start())
        .zip(txn.postings.last().map(|p| p.span.end()));
    let at = span.map_or_else(String::new, |(start, end)| {
        format!(" (postings at bytes {start}..{end})")
    });
    format!(
        "the transaction of {} {}{:?}{at}\n  {txn:?}",
        txn.date,
        txn.payee
            .as_ref()
            .map_or_else(String::new, |payee| format!("{:?} ", payee.as_str())),
        txn.narration.as_str(),
    )
}

/// [`pre_book_with`] without the simple fast path: the general pre-booking.
fn pre_book_general(
    txn: &mut Transaction,
    tolerance: &crate::ToleranceOptions<'_>,
    mark_interpolated: bool,
) -> PreBookStage<crate::interpolate::Rollback> {
    let reads_balances = txn
        .postings
        .iter()
        .any(|p| p.cost.is_some() || currency_from_balance(p));
    if reads_balances {
        return PreBookStage::Deferred;
    }
    let tolerances = crate::interpolation_tolerances(txn, tolerance);
    let marked = mark_unsolved_numbers(txn, mark_interpolated);
    match crate::interpolate::interpolate_in_place_undoable_with(txn, &tolerances, tolerance) {
        Ok(undo) => PreBookStage::Interpolated { undo, marked },
        Err(e) => {
            if marked {
                unmark(txn);
            }
            PreBookStage::Failed(e)
        }
    }
}

/// What [`BookingEngine::prepare`] computes from a transaction as written.
struct Prepared {
    /// Its tolerances: the balance check's, and interpolation's grid.
    tolerances: crate::InterpolationTolerances,
    /// The transaction with its currency-less units numbers resolved, or
    /// `None` when it has none.
    resolved: Option<Transaction>,
    /// The currency of each cost spec written without one, where beancount's
    /// rule resolves it (#2571).
    cost_currencies: crate::interpolate::ElidedCosts,
}

/// The price a split posting carries when a reduction priced `price` sells
/// `units_sold` (the written posting's units) across several lots, and this
/// split takes `lot_units` of them (#2569). `None` keeps the price as written.
///
/// A per-unit price (`@`) already is the whole sale's, and an incomplete one
/// has no number to divide, so both are kept. A complete total (`@@ T`)
/// becomes `@ T / |units_sold|` through [`rustledger_core::per_unit_price`], the rule
/// `normalize_prices` applies to an unsplit posting, so a sale shows one price
/// whether or not booking split it, rounded once. When that quotient is not
/// representable (it leaves `Decimal`'s range, or underflows to zero), each
/// split keeps a total of its own instead: its exact pro-rata share
/// `T × lot_units / |units_sold|`, so the splits' totals still add up to
/// what the sale fetched. `normalize_prices` then leaves a share it cannot
/// divide as written, the way it leaves an unsplit `@@` it cannot divide.
fn split_posting_price(
    price: Option<&rustledger_core::PriceAnnotation>,
    units_sold: Decimal,
    lot_units: Decimal,
) -> Option<rustledger_core::PriceAnnotation> {
    use rustledger_core::{PriceAnnotation, PriceKind};
    let price = price?;
    if price.kind != PriceKind::Total {
        return None;
    }
    let total = price.amount.as_ref()?.as_amount()?;
    if let Some(per_unit) = rustledger_core::per_unit_price(total.number, units_sold) {
        return Some(PriceAnnotation::unit(Amount::new(
            per_unit,
            &total.currency,
        )));
    }
    let share = crate::prorate(total.number, lot_units.abs(), units_sold.abs())?;
    Some(PriceAnnotation::total(Amount::new(share, &total.currency)))
}

/// The cost number to book for taking `units` (the posting's, signed) from a
/// lot at `per_unit` whose share cost `basis` (#2417, #2425).
///
/// `PerUnitFromTotal` when the basis is not `|units| × per_unit`: a sale that
/// empties a `{{500 USD}}` lot of 3, or a whole pool, takes the lot's exact
/// total, which the rounded per-unit cost cannot reproduce. Carrying it the
/// way a `{{T}}` augmentation already does (#1026) is what lets the balance
/// weigh it exactly. `PerUnit` otherwise, so every other booked cost, and its
/// `meta.hash`, is unchanged.
///
/// The product is compared EXACTLY. `Decimal`'s `checked_mul` rounds a
/// product past its 28 digits and returns it anyway, so a whole sale of
/// `19.25 VTI {94.94 # 3.83 USD}` (per-unit `95.13896103896103896103896104`,
/// rounded up) compared `1831.425` against the basis `1831.425`, found them
/// equal, and booked `PerUnit`; the precise residual then weighed the exact
/// product `1831.42500000000000000000000002`, and a sale balanced to the
/// tolerance's edge (residual exactly `-0.005`, tolerance `0.005`) was
/// reported unbalanced, where beancount accepts it.
fn booked_cost_number(
    per_unit: Decimal,
    basis: Option<Decimal>,
    units: Decimal,
) -> rustledger_core::CostNumber {
    let exact = basis
        .filter(|b| {
            rustledger_core::to_bigdecimal(units.abs()) * rustledger_core::to_bigdecimal(per_unit)
                != rustledger_core::to_bigdecimal(*b)
        })
        .and_then(|b| rustledger_core::BookedCost::try_new(per_unit, b, units).ok());
    match exact {
        Some(booked) => rustledger_core::CostNumber::PerUnitFromTotal(booked),
        None => rustledger_core::CostNumber::PerUnit { value: per_unit },
    }
}

/// The exact total a booked posting's lot cost, signed like its units.
///
/// That is the total a `{{T}}` or compound cost carries once booked, times the
/// units' sign (#2425). `None` for a per-unit cost, whose `units × per-unit`
/// is already exact.
///
/// This is what booking hands [`rustledger_core::Inventory::add_with_total`]
/// for the posting's lot. A consumer that rebuilds an inventory from booked
/// postings passes it the same way, or the inventory keeps only the rounded
/// per-unit cost (BQL's `sum(position)`, #2430).
#[must_use]
pub fn posting_lot_total(posting: &Posting, units: &rustledger_core::Amount) -> Option<Decimal> {
    // Signed like `units × per-unit`: the written total times the units'
    // sign. Not `abs`: a negative cost's total (E4005, still booked) keeps
    // its sign, or its sale's gain comes out flipped.
    let total = posting.cost.as_deref()?.number?.total()?;
    Some(if units.number.is_sign_negative() {
        -total
    } else {
        total
    })
}

/// Convert a core inventory `BookingError` into the booking-layer error,
/// attaching the account context that the core layer doesn't carry.
///
/// All inventory-level failures funnel into a single
/// [`BookingError::Inventory`] variant. The user-facing wording lives in the
/// `Display` impl on [`AccountedBookingError`] so it cannot drift between
/// the booking layer and the validator (#748 / #750).
fn convert_core_booking_error(
    err: rustledger_core::BookingError,
    account: &rustledger_core::Account,
) -> BookingError {
    BookingError::Inventory(err.with_account(account.clone()))
}

/// Check what a `{*}` spec states against the pool the merge built (#2398).
///
/// `{*}` computes its cost, so everything else in the spec is a claim about
/// the result, and a claim is checked rather than dropped: a cost or currency
/// must be the pool's, and a date or label must not be there at all, since the
/// merge builds one undated, unlabeled lot. Beancount has no merge to compare
/// with (`Cost merging is not supported yet`), so this is the reading that
/// keeps the number the ledger wrote from being thrown away silently.
///
/// A stated cost holds when it IS the pool's cost at the precision written.
/// The pool is a quotient and seldom has a finite decimal a ledger could
/// write: `{*, 106.67 USD}` for a pool of 106.666… is the pool, to cents. So
/// the allowance is half a unit in the last place written, and for a compound
/// cost the sum of both parts' (the per-unit part's times the units). It is
/// not the ledger's balance tolerance: that bounds how far two sides of a
/// transaction may disagree, and this compares one number with itself.
///
/// Both sides carry rounding once the stated number is as long as `Decimal`
/// holds, which only an expression produces (`{{*, 1604500/66 USD}}`). The
/// stated side is then held to the place before its last digit
/// ([`written_allowance`]), since how often an expression rounded depends on
/// how it was written. The pool's side adds its own ([`rounding_bound`]): a
/// total is checked against `units × pool`, and a rounded pool is off by up
/// to half a unit in its last place, once per unit. Without these, 32 of 150
/// generated correct totals were refused, and one of 200 summed from parts.
///
/// A mismatch reports the pool rounded to the places the spec writes, which
/// reads as the number the author should have written; being more than half a
/// unit away, it can never round to the stated one.
///
/// Cost-less lots degrade `{*}` to AVERAGE with no pool cost; there is nothing
/// to hold a stated cost against, so only the date and label are checked.
fn check_merge_spec(
    spec: &CostSpec,
    written: Option<rustledger_core::CostNumber>,
    units: &rustledger_core::Amount,
    result: &rustledger_core::BookingResult,
) -> Result<(), rustledger_core::BookingError> {
    use rustledger_core::{BookingError as B, CostNumber, MergeSpecMismatch as M};
    let mismatch = |detail| B::MergeSpecMismatch {
        currency: units.currency.clone(),
        detail,
    };
    let overflow = |currency: &rustledger_core::Currency| {
        B::Overflow(rustledger_core::OverflowError {
            currency: currency.clone(),
        })
    };
    if let Some(pool) = result.matched.first().and_then(|p| p.cost.as_ref()) {
        let currency = &pool.currency;
        if let Some(stated) = &spec.currency
            && stated != currency
        {
            return Err(mismatch(M::Currency {
                stated: stated.clone(),
                pool: currency.clone(),
            }));
        }
        let reduction = units.number.abs();
        let pool_total = || {
            reduction
                .checked_mul(pool.number)
                .ok_or_else(|| overflow(currency))
        };
        let (stated_total, allowance) = match written {
            None => (None, Decimal::ZERO),
            Some(CostNumber::PerUnit { value }) => {
                let allowance = written_allowance(value)
                    .checked_add(rounding_bound(pool.number))
                    .ok_or_else(|| overflow(currency))?;
                if differ(pool.number, value, allowance) {
                    return Err(mismatch(M::PerUnit {
                        stated: Amount::new(value, currency.clone()),
                        pool: Amount::new(pool.number.round_dp(value.scale()), currency.clone()),
                    }));
                }
                (None, Decimal::ZERO)
            }
            Some(CostNumber::Total { value }) => (Some(value), written_allowance(value)),
            // Not something a ledger writes; booking's own output.
            Some(CostNumber::PerUnitFromTotal(booked)) => {
                (Some(booked.total), written_allowance(booked.total))
            }
            Some(CostNumber::Compound { per_unit, total }) => {
                let combined = reduction
                    .checked_mul(per_unit)
                    .and_then(|v| v.checked_add(total))
                    .ok_or_else(|| overflow(currency))?;
                let allowance = reduction
                    .checked_mul(written_allowance(per_unit))
                    .and_then(|v| v.checked_add(written_allowance(total)))
                    .ok_or_else(|| overflow(currency))?;
                (Some(combined), allowance)
            }
        };
        if let Some(stated) = stated_total {
            let got = pool_total()?;
            // The pool side is `units × pool`: the pool's own rounding,
            // once per unit, then the product's.
            let allowance = reduction
                .checked_mul(rounding_bound(pool.number))
                .and_then(|v| v.checked_add(rounding_bound(got)))
                .and_then(|v| v.checked_add(allowance))
                .ok_or_else(|| overflow(currency))?;
            if differ(got, stated, allowance) {
                return Err(mismatch(M::Total {
                    stated: Amount::new(stated, currency.clone()),
                    pool: Amount::new(got.round_dp(stated.scale()), currency.clone()),
                }));
            }
        }
    }
    if let Some(date) = spec.date {
        return Err(mismatch(M::DateOrLabel {
            stated: date.to_string(),
        }));
    }
    if let Some(label) = &spec.label {
        return Err(mismatch(M::DateOrLabel {
            stated: format!("\"{label}\""),
        }));
    }
    Ok(())
}

/// Check the cost an AVERAGE sale states against the pool it sells from
/// (#2603).
///
/// An AVERAGE sale books at the pool's average, so a cost written on it is a
/// claim about that average. Under every other method a written cost is a
/// filter, and one no lot matches is an error; dropping it here booked
/// `-1 X {99.00 EUR}` at a pool of 11.00 EUR without a word. Beancount has no
/// AVERAGE booking (it refuses the method), so this is rledger's definition,
/// and it is the one a `{*}` claim follows ([`check_merge_spec`], #2398): a
/// claim holds when it is a correct rounding of the pool's exact value at the
/// precision written, inclusive of the half-way case.
///
/// * A per-unit cost `{v}`: `|v - average| <= w(v)`, where `w` is half a unit
///   in `v`'s last written place ([`written_allowance`]). `{106.67 USD}` and
///   `{107 USD}` both hold for 106.666…; `{106.66 USD}` does not.
/// * A total `{{T}}` is compared as a total, not divided first:
///   `|T - average × units sold| <= w(T)`.
/// * A compound `{a # b}` states a total, `a × units + b`, written in two
///   parts each rounded to its own places, so the allowance is each part's:
///   `|a × units + b - average × units| <= units × w(a) + w(b)`, as for
///   `{*, a # b}`.
///
/// The rule depends only on the claim and the pool, never on the
/// transaction's other postings or its tolerance options (robcohen's
/// decision on #2603): a correct rounding is correct beside cash written to
/// any number of places.
///
/// The comparison is [`rustledger_core::average_claim_mismatch`], which
/// [`Inventory::is_booking_reduction`] also asks (#2958): `pool` is the exact
/// `(units, total)` [`rustledger_core::Inventory::reduction_pool_exact`] sums,
/// and the average is never rounded. A total's exact pool total is what #2427
/// keeps on the lots, so `{{500.00 USD}}` for 3 X bought at 100, 200 and 200
/// holds exactly. This adds only the message.
fn check_average_spec(
    written: rustledger_core::CostNumber,
    units: &rustledger_core::Amount,
    pool: &(bigdecimal::BigDecimal, bigdecimal::BigDecimal),
    currency: &rustledger_core::Currency,
) -> Result<(), rustledger_core::BookingError> {
    let Some(miss) = rustledger_core::average_claim_mismatch(written, units.number, pool) else {
        return Ok(());
    };
    Err(rustledger_core::BookingError::AverageSpecMismatch {
        currency: units.currency.clone(),
        stated: Amount::new(miss.stated, currency.clone()),
        pool: Amount::new(
            distinguishing_round(&miss.exact, miss.stated),
            currency.clone(),
        ),
        total: miss.total,
    })
}

/// `exact` rounded to the places `stated` is written to, which reads as the
/// number the author should have written. A refused claim is more than half a
/// unit away there, so it cannot round to the stated number; the loop to more
/// places is a guard that the message never reads "costs 166.67, not the
/// 166.67 stated" whatever the allowance. At most 28 places, and fewer when
/// the integer part leaves no room for them.
fn distinguishing_round(exact: &bigdecimal::BigDecimal, stated: Decimal) -> Decimal {
    let parse = |places: u32| {
        exact
            .with_scale_round(i64::from(places), bigdecimal::RoundingMode::HalfEven)
            .to_string()
            .parse::<Decimal>()
            .ok()
    };
    let mut best = None;
    for places in stated.scale()..=28 {
        match parse(places) {
            Some(rounded) => {
                best = Some(rounded);
                if rounded != stated {
                    break;
                }
            }
            None => break,
        }
    }
    best.unwrap_or(stated)
}

/// Whether `a` and `b` are more than `allowance` apart. Checked, since a
/// stated cost is ledger input and `a - b` can leave `Decimal`'s range (a
/// panic in `rust_decimal`); numbers that far apart differ by any allowance.
fn differ(a: Decimal, b: Decimal, allowance: Decimal) -> bool {
    a.checked_sub(b).is_none_or(|d| d.abs() > allowance)
}

/// How far a computed `number` may be from the value it stands for.
///
/// `Decimal` rounds a result that needs more digits than it holds, and such a
/// result fills them: 28 or 29 significant digits (106.666… is
/// `106.66666666666666666666666667`). One that fills them is treated as
/// rounded, off by up to half a unit in its last place; any shorter one is
/// exact, and gets no allowance, so an exact pool of 110.00 still refuses a
/// stated 110.01. An exact result that happens to be 28 digits long gets a
/// half unit it does not need, at the 28th digit.
fn rounding_bound(number: Decimal) -> Decimal {
    if fills_decimal(number) {
        half_unit_in_last_place(number)
    } else {
        Decimal::ZERO
    }
}

/// The error for a cost whose per-unit value cannot be represented.
///
/// `total / |units|` leaves `Decimal`'s range (~7.9e28) when the total is large
/// and the unit count small -- `79000000000000000000000000000 W {{...}}` over
/// `0.0000000001` units needs 7.9e38. `rust_decimal`'s `Div` PANICS there, so
/// an absurd but parseable ledger took the process down, and any host embedding
/// the engine with it (#2327).
///
/// #1863 made the multiplication at one of these sites checked and left the
/// division beside it bare; this names the currency the same way that fix does.
fn cost_overflow(
    account: &rustledger_core::Account,
    cost_currency: Option<&rustledger_core::Currency>,
    units: &rustledger_core::Amount,
) -> BookingError {
    convert_core_booking_error(
        rustledger_core::BookingError::Overflow(rustledger_core::OverflowError {
            currency: cost_currency
                .cloned()
                .unwrap_or_else(|| units.currency.clone()),
        }),
        account,
    )
}

/// Why a total cost's per-unit quotient (`py_div`, `compound_per_unit`)
/// could not be represented, as the error to report (#2689).
///
/// A quotient fails at either end of the range: below `1e-28` it would round
/// to a zero nobody wrote, past `Decimal::MAX` it does not fit at all. Which
/// end is decided by the operands: `|total| < |units|` is a quotient below
/// one, which cannot overflow, and the converse cannot underflow.
fn per_unit_failure(
    account: &rustledger_core::Account,
    cost_currency: Option<&rustledger_core::Currency>,
    units: &rustledger_core::Amount,
    total: Decimal,
) -> BookingError {
    match cost_currency {
        Some(currency) if !total.is_zero() && total.abs() < units.number.abs() => {
            BookingError::PerUnitCostUnderflow {
                account: account.clone(),
                currency: currency.clone(),
                total,
                units: units.number.abs(),
            }
        }
        _ => cost_overflow(account, cost_currency, units),
    }
}

/// Book and interpolate a list of transactions.
///
/// This processes transactions in order, tracking inventory to enable
/// proper lot matching and capital gains calculation.
pub fn book_transactions(
    transactions: &[Transaction],
    method: BookingMethod,
) -> Vec<Result<InterpolationResult, BookingError>> {
    let mut engine = BookingEngine::with_method(method);
    let mut results = Vec::with_capacity(transactions.len());

    for txn in transactions {
        // An apply-time overflow belongs to THIS transaction's result, so a
        // caller iterating results sees it rather than silently getting a
        // running balance that never absorbed the posting (#1863).
        let result = engine.book_and_interpolate(txn).and_then(|interpolated| {
            // Apply the booked transaction (with filled-in costs), not the original
            engine.apply(&interpolated.transaction)?;
            Ok(interpolated)
        });
        results.push(result);
    }

    results
}

/// Outcome of booking an entire ledger in one shot — see [`book`].
#[derive(Debug, Clone)]
pub struct LedgerBookResult {
    /// Successfully booked directives, in the **original input order**.
    /// Every `Transaction` has its cost specs filled and elided amounts
    /// interpolated; all other directive kinds pass through unchanged.
    pub booked: Vec<Directive>,
    /// Directives whose `Transaction` failed to book, in original input
    /// order, paired with the error. They are left in their pre-booking
    /// shape so a caller can still surface the user's original input.
    pub failed: Vec<(Directive, BookingError)>,
}

/// Book and interpolate every transaction in a ledger in one shot.
///
/// This is the standalone equivalent of the loader's internal booking
/// pass. Transactions are processed in **booking order** — sorted by
/// `(date, priority)`, with same-key transactions left in the caller's order
/// — so lot matching and capital-gains tracking observe inventory in the
/// same sequence Python does (#2093), while
/// the returned [`LedgerBookResult::booked`] / [`LedgerBookResult::failed`]
/// vectors preserve the caller's **original input order**. Non-transaction
/// directives pass through untouched. Per-account booking methods declared
/// via `Open ... "METHOD"` are honored; `method` is the fallback for
/// accounts that declare none.
///
/// Booking is a pure function of its inputs, so calling it twice on the
/// same `(directives, method)` yields equal results — this is the booking
/// half of the #1235 pipeline-boundary invariants.
#[must_use]
pub fn book(directives: &[Directive], method: BookingMethod) -> LedgerBookResult {
    let mut engine = BookingEngine::with_method(method);
    engine.register_account_methods(directives.iter());

    // Stable sort into booking order. Display order — `(date, priority,
    // file position)` — is already encoded in the input's positional order,
    // and a stable sort keeps that as the tiebreak.
    let mut order: Vec<usize> = (0..directives.len()).collect();
    order.sort_by_key(|&i| rustledger_core::booking_sort_key(&directives[i]));

    // Book in booking order, recording each transaction's outcome against
    // its original index so the result can be reassembled in input order.
    let mut booked_txns: Vec<Option<Transaction>> = directives.iter().map(|_| None).collect();
    let mut booking_errors: Vec<Option<BookingError>> = directives.iter().map(|_| None).collect();
    for &i in &order {
        if let Directive::Transaction(txn) = &directives[i] {
            match engine.book_and_interpolate(txn) {
                Ok(result) => {
                    // Apply the booked transaction (filled-in costs), not
                    // the original, so subsequent lot matching is correct.
                    match engine.apply(&result.transaction) {
                        Ok(()) => booked_txns[i] = Some(result.transaction),
                        Err(e) => booking_errors[i] = Some(e),
                    }
                }
                Err(e) => booking_errors[i] = Some(e),
            }
        }
    }

    // Reassemble in original input order, partitioning failures out.
    let mut booked = Vec::with_capacity(directives.len());
    let mut failed = Vec::new();
    for (i, directive) in directives.iter().enumerate() {
        if let Some(e) = booking_errors[i].take() {
            failed.push((directive.clone(), e));
        } else if let Some(txn) = booked_txns[i].take() {
            booked.push(Directive::Transaction(txn));
        } else {
            booked.push(directive.clone());
        }
    }

    LedgerBookResult { booked, failed }
}

/// The cost currency an augmentation of `posting` is booked with: the spec's
/// own, else the currency its price names, else one inferred from the other
/// postings of `txn`.
///
/// One function for both places `book` needs it, the augmentation's fill-in
/// and the reduction-or-augmentation question asked before it, so the two
/// cannot infer differently (#2384 review).
fn inferred_cost_currency(
    posting: &Posting,
    cost_spec: &CostSpec,
    txn: &Transaction,
) -> Option<rustledger_core::Currency> {
    cost_spec.currency.clone().or_else(|| {
        // `kind` (Unit vs Total) doesn't change the currency, so it's
        // irrelevant here: whatever currency the price names, complete or
        // incomplete.
        posting
            .price
            .as_ref()
            .and_then(|p| p.amount.as_ref())
            .and_then(|inc| inc.currency().map(Into::into))
            .or_else(|| crate::infer_cost_currency_from_postings(txn))
    })
}

/// Move each undated lot's posting in a STRICT expansion to just after the
/// last dated posting at the same cost; see its call site in `book` (#2378).
///
/// Postings with no dated twin stay where they are, so an expansion that could
/// not collide keeps its order exactly.
fn sell_undated_lots_after_their_dated_twins<P: std::ops::Deref<Target = Posting>>(
    expanded: &mut Vec<P>,
) {
    let cost_of = |p: &Posting| {
        p.cost
            .as_deref()
            .map(|c| (c.number.and_then(|n| n.per_unit()), c.currency.clone()))
    };
    let undated = |p: &Posting| p.cost.as_deref().is_some_and(|c| c.date.is_none());
    let mut i = 0;
    while i < expanded.len() {
        if undated(&expanded[i]) {
            let cost = cost_of(&expanded[i]);
            let last_twin = (i + 1..expanded.len())
                .rev()
                .find(|&j| !undated(&expanded[j]) && cost_of(&expanded[j]) == cost);
            if let Some(j) = last_twin {
                // Lands at `j`, past every twin; `i` now holds the next
                // posting, so do not advance.
                let moved = expanded.remove(i);
                expanded.insert(j, moved);
                continue;
            }
        }
        i += 1;
    }
}

/// Who answers the booking-order walk's reduction-or-augmentation question
/// (#2390).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Decisions {
    /// Booking, through the decision it recorded on each posting
    /// ([`Posting::reduces`]); a posting without one is asked of live state.
    /// For realizing the booked stream: [`BookingEngine::apply`] and
    /// [`BookingEngine::begin_replay_as_booked`].
    AsBooked,
    /// Live state, whatever booking recorded: a filtered or partial replay
    /// is a different ledger, which booking never saw (#1985).
    Rederive,
}

/// One step of the booking-order walk; see [`BookingEngine::walk_step`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WalkStep {
    /// A reduction: apply it now, as `book` did.
    Reduce,
    /// An augmentation in a transaction that carries a cost: hold it back
    /// until every reduction has run.
    Defer,
    /// An augmentation in a transaction with no cost anywhere: nothing can
    /// reduce, so add it now.
    AddNow,
}

/// A transaction being replayed one posting at a time, in `book`'s order.
///
/// Created by [`BookingEngine::begin_replay`]. Call [`Self::advance`] once per
/// posting, in order, reading [`Self::account_snapshot`] between them, then
/// [`Self::finish`]. After posting `i` the snapshot is the state the whole
/// walk would reach over postings `0..=i`: the reductions among them applied,
/// plus the augmentations among them, which the engine itself only adds at
/// the end.
#[must_use = "a replay applies its held-back augmentations only in `finish`"]
pub struct TransactionReplay<'e, 't> {
    engine: &'e mut BookingEngine,
    txn: &'t Transaction,
    any_cost: bool,
    decisions: Decisions,
    next: usize,
    deferred: smallvec::SmallVec<[usize; 8]>,
}

impl TransactionReplay<'_, '_> {
    /// Replay the next posting of the transaction.
    ///
    /// # Errors
    ///
    /// A reduction that finds no lot to reduce, or an addition that
    /// overflows. Nothing is rolled back.
    ///
    /// # Panics
    ///
    /// If every posting has already been advanced.
    pub fn advance(&mut self) -> Result<(), BookingError> {
        let i = self.next;
        let posting = &self.txn.postings[i];
        self.next += 1;
        match self
            .engine
            .walk_step(posting, self.any_cost, self.decisions)
        {
            WalkStep::Reduce => self.engine.reduce_posting(posting),
            WalkStep::AddNow => self.engine.augment_posting(posting, self.txn.date),
            WalkStep::Defer => {
                self.deferred.push(i);
                Ok(())
            }
        }
    }

    /// `account`'s inventory as of the postings advanced so far, counting
    /// the augmentations still held back.
    ///
    /// Shares the engine's copy when nothing is held back for `account`,
    /// which is every account of a transaction with no reduction after an
    /// augmentation; otherwise builds one.
    ///
    /// # Errors
    ///
    /// [`BookingError::Inventory`] carrying an overflow, if adding a
    /// held-back augmentation overflows.
    pub fn account_snapshot(
        &self,
        account: &rustledger_core::Account,
    ) -> Result<Option<std::sync::Arc<Inventory>>, BookingError> {
        let mut pending = self
            .deferred
            .iter()
            .map(|&i| &self.txn.postings[i])
            .filter(|p| &p.account == account)
            .peekable();
        let base = self.engine.inventory_snapshot(account);
        if pending.peek().is_none() {
            return Ok(base);
        }
        let mut inv = base.map_or_else(Inventory::new, |shared| (*shared).clone());
        for posting in pending {
            // An unfilled posting fails in `finish`; it adds nothing here.
            if let Some(units) = posting.amount() {
                inv.add_with_total(
                    Position::from_posting(units, posting.cost.as_deref(), self.txn.date),
                    posting_lot_total(posting, units),
                )
                .map_err(|e| {
                    convert_core_booking_error(
                        rustledger_core::BookingError::Overflow(e),
                        &posting.account,
                    )
                })?;
            }
        }
        Ok(Some(std::sync::Arc::new(inv)))
    }

    /// Replay any postings not yet advanced, then add the held-back
    /// augmentations.
    ///
    /// # Errors
    ///
    /// As [`Self::advance`], and [`BookingError::NotBooked`] for an
    /// augmentation whose units booking never filled.
    pub fn finish(mut self) -> Result<(), BookingError> {
        while self.next < self.txn.postings.len() {
            self.advance()?;
        }
        for &i in &self.deferred {
            self.engine
                .augment_posting(&self.txn.postings[i], self.txn.date)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;
    use rustledger_core::{NaiveDate, Posting, PriceAnnotation};

    /// The `{:#}`-style chain: the message, then each `source()` in turn.
    fn chain(e: &dyn std::error::Error) -> String {
        let mut out = e.to_string();
        let mut cur = e.source();
        while let Some(s) = cur {
            out.push_str(": ");
            out.push_str(&s.to_string());
            cur = s.source();
        }
        out
    }

    /// #2574: `BookingError::Interpolation` names the interpolation error in
    /// its message and used to return it from `source()` as well, so a
    /// `{:#}` chain printed it twice.
    #[test]
    fn interpolation_error_names_its_cause_once_2574() {
        let inner = InterpolationError::MultipleMissing {
            currency: "USD".into(),
            count: 2,
        };
        let inner_text = inner.to_string();
        let e = BookingError::from(inner);
        let chained = chain(&e);
        assert_eq!(chained, e.to_string(), "the message is the whole chain");
        assert_eq!(chained.matches(&inner_text).count(), 1, "{chained}");
        assert!(chained.starts_with("interpolation failed: "), "{chained}");
    }

    #[test]
    fn rounding_bound_is_zero_for_an_exact_quotient() {
        use super::rounding_bound;
        let d = |s: &str| s.parse::<rust_decimal::Decimal>().unwrap();
        // Exact: 2200/20. No allowance, so a stated 110.01 still differs.
        assert_eq!(rounding_bound(d("2200") / d("20")), d("0"));
        // Rounded: 1600/15 fills the digits; half a unit in the last place.
        let pool = d("1600") / d("15");
        assert_eq!(pool.to_string(), "106.66666666666666666666666667");
        assert_eq!(rounding_bound(pool), d("0.000000000000000000000000005"));
        // Exactly 28 digits counts too: 1/3 is rounded at the 28th place.
        let third = d("1") / d("3");
        assert_eq!(third.mantissa().to_string().len(), 28);
        assert_eq!(rounding_bound(third), rust_decimal::Decimal::new(1, 28));
    }

    fn date(year: i32, month: u32, day: u32) -> NaiveDate {
        rustledger_core::naive_date(year, month, day).unwrap()
    }

    /// `inventory_snapshot` hands back the account's inventory as booked (a
    /// refcount bump on the engine's own), and `None` only for an account
    /// the engine holds nothing for. `account_snapshot` (the deferred-booking
    /// view) builds on it, so a snapshot that came back empty would read
    /// every booked account as holding nothing.
    #[test]
    fn test_inventory_snapshot_returns_the_booked_inventory() {
        let mut engine = BookingEngine::new();
        let txn = Transaction::new(date(2020, 1, 1), "t")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(5.00), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-5.00), "USD")));
        engine.apply(&txn).expect("a cost-less transfer applies");

        let a: rustledger_core::Account = "Assets:A".into();
        let snapshot = engine
            .inventory_snapshot(&a)
            .expect("a booked account has a snapshot");
        assert_eq!(snapshot.units("USD"), dec!(5.00));
        assert_eq!(
            Some(&*snapshot),
            engine.inventory(&a),
            "the snapshot is the engine's inventory"
        );
        assert!(
            engine
                .inventory_snapshot(&"Assets:Untouched".into())
                .is_none()
        );
    }

    /// Only STRICT moves an undated lot; FIFO keeps its consumption order
    /// (#2378).
    ///
    /// FIFO takes a `{*}` pool before a dated lot at the same cost here, and
    /// `apply` re-selects with that same ordering, so there is nothing to fix.
    /// Moving the pool would only change the booked posting order.
    #[test]
    fn fifo_keeps_an_undated_pool_where_it_consumed_it() {
        let mut engine = BookingEngine::with_method(BookingMethod::Fifo);
        let spec = |merge: bool| CostSpec {
            number: (!merge).then_some(rustledger_core::CostNumber::PerUnit { value: dec!(100) }),
            currency: (!merge).then(|| "USD".into()),
            merge,
            ..CostSpec::default()
        };
        let leg = |n: i64, spec: CostSpec| {
            Posting::new("Assets:Stock", Amount::new(Decimal::from(n), "X")).with_cost(spec)
        };
        let mut run = |day: u32, legs: Vec<Posting>| {
            let txn = legs.into_iter().fold(
                Transaction::new(date(2020, 1, day), "t"),
                Transaction::with_synthesized_posting,
            );
            let booked = engine.book(&txn).expect("books").transaction;
            engine.apply(&booked).expect("applies");
            booked
        };
        run(1, vec![leg(2, spec(false))]);
        run(2, vec![leg(2, spec(false))]);
        run(3, vec![leg(-1, spec(true))]);
        run(4, vec![leg(4, spec(false))]);
        let sale = run(5, vec![leg(-7, CostSpec::default())]);

        let dated: Vec<bool> = sale
            .postings
            .iter()
            .map(|p| p.cost.as_deref().is_some_and(|c| c.date.is_some()))
            .collect();
        assert_eq!(
            dated,
            vec![false, true],
            "FIFO sells the pool first, and keeps it first"
        );
    }

    /// An undated lot moves only past a dated lot at its own cost (#2378).
    #[test]
    fn undated_lots_move_only_past_a_dated_twin() {
        let lot = |n: i64, cost: i64, day: Option<u32>| {
            let mut p = Posting::new("Assets:Stock", Amount::new(Decimal::from(n), "X"));
            p.cost = Some(Box::new(CostSpec {
                number: Some(rustledger_core::CostNumber::PerUnit {
                    value: Decimal::from(cost),
                }),
                currency: Some("USD".into()),
                date: day.map(|d| date(2020, 1, d)),
                label: None,
                merge: false,
            }));
            Box::new(p)
        };
        let order = |v: &[Box<Posting>]| -> Vec<(i64, bool)> {
            v.iter()
                .map(|p| {
                    let c = p.cost.as_deref().unwrap();
                    (
                        i64::try_from(c.number.unwrap().per_unit().unwrap().mantissa()).unwrap(),
                        c.date.is_some(),
                    )
                })
                .collect()
        };

        // No twin at the pool's cost: untouched, as main booked it.
        let mut no_twin = vec![lot(-3, 110, None), lot(-4, 130, Some(5))];
        sell_undated_lots_after_their_dated_twins(&mut no_twin);
        assert_eq!(order(&no_twin), vec![(110, false), (130, true)]);

        // A twin: the pool lands just after it, ahead of the unrelated lot.
        let mut twin = vec![
            lot(-1, 100, None),
            lot(-5, 100, Some(10)),
            lot(-2, 120, Some(11)),
        ];
        sell_undated_lots_after_their_dated_twins(&mut twin);
        assert_eq!(order(&twin), vec![(100, true), (100, false), (120, true)]);

        // Already after its twin: untouched.
        let mut done = vec![lot(-5, 100, Some(10)), lot(-1, 100, None)];
        sell_undated_lots_after_their_dated_twins(&mut done);
        assert_eq!(order(&done), vec![(100, true), (100, false)]);
    }

    #[test]
    fn test_book_simple_buy() {
        let mut engine = BookingEngine::new();

        // Buy 10 AAPL at $150
        let buy = Transaction::new(date(2024, 1, 15), "Buy stock")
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

        engine.apply(&buy).expect("fixture fits in Decimal");

        // Check inventory
        let inv = engine.inventory(&"Assets:Stock".into()).unwrap();
        assert_eq!(inv.units("AAPL"), dec!(10));
    }

    #[test]
    fn test_reduction_carries_matched_lot_label() {
        // #1666: reducing a labeled lot must carry that lot's label onto the
        // reduction posting so it nets against the augmenting lot, instead of
        // leaving a phantom unlabeled negative lot in the holdings view.
        let mut engine = BookingEngine::new();

        let buy = |label: &str| {
            let mut cost = CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(10) })
                .with_currency("USD");
            cost.label = Some(label.to_string());
            Transaction::new(date(2020, 2, 1), "buy")
                .with_synthesized_posting(
                    Posting::new("Assets:S", Amount::new(dec!(10), "X")).with_cost(cost),
                )
                .with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(dec!(-100), "USD"),
                ))
        };
        engine
            .apply(&buy("lot-a"))
            .expect("fixture fits in Decimal");
        engine
            .apply(&buy("lot-b"))
            .expect("fixture fits in Decimal");

        // Sell 5 X explicitly from lot-b.
        let mut sell_cost = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(10) })
            .with_currency("USD");
        sell_cost.label = Some("lot-b".to_string());
        let sell = Transaction::new(date(2020, 4, 1), "sell from lot-b")
            .with_synthesized_posting(
                Posting::new("Assets:S", Amount::new(dec!(-5), "X")).with_cost(sell_cost),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(50), "USD")));

        let result = engine
            .book_and_interpolate(&sell)
            .expect("sell should book against lot-b");
        let label = result.transaction.postings[0]
            .cost
            .as_ref()
            .and_then(|c| c.label.clone());
        assert_eq!(
            label.as_deref(),
            Some("lot-b"),
            "reduction posting must carry the matched lot's label (#1666)"
        );
    }

    #[test]
    fn test_book_sell_with_gain() {
        let mut engine = BookingEngine::new();

        // Buy 10 AAPL at $150
        let buy = Transaction::new(date(2024, 1, 15), "Buy stock")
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

        engine.apply(&buy).expect("fixture fits in Decimal");

        // Sell 5 AAPL at $175 with empty cost (needs lot matching)
        let sell = Transaction::new(date(2024, 6, 15), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL"))
                    .with_cost(CostSpec::empty()) // Empty - needs lot matching
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(175.00), "USD"))),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(875.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Income:CapitalGains")); // Elided

        // Check inventory before sell
        let inv = engine.inventory(&"Assets:Stock".into()).unwrap();
        eprintln!("Inventory before sell: {inv:?}");

        let booked = engine.book(&sell).unwrap();
        eprintln!(
            "Booked: gains={:?}, indices={:?}",
            booked.gains, booked.booked_indices
        );
        eprintln!("Booked transaction: {:?}", booked.transaction);

        // Check that gain was calculated
        assert_eq!(
            booked.gains.len(),
            1,
            "Expected 1 gain, got {:?}",
            booked.gains
        );
        let gain = &booked.gains[0];
        // Gain = 5 * (175 - 150) = 125
        assert_eq!((gain.proceeds.number - gain.cost_basis.number), dec!(125));
    }

    #[test]
    fn test_book_with_total_cost() {
        let mut engine = BookingEngine::new();

        // Buy 1.763 VIIIX with total cost of 300 USD (like healthequity file)
        let buy = Transaction::new(date(2016, 1, 16), "Buy stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(1.763), "VIIIX")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total {
                            value: dec!(300.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-300.00), "USD"),
            ));

        engine.apply(&buy).expect("fixture fits in Decimal");

        // Check inventory
        let inv = engine.inventory(&"Assets:Stock".into()).unwrap();
        eprintln!("Inventory after total cost buy: {inv:?}");
        assert_eq!(inv.units("VIIIX"), dec!(1.763));

        // Check cost was calculated correctly (300/1.763 ≈ 170.16)
        let pos = inv.positions().next().unwrap();
        assert!(pos.cost.is_some(), "Expected cost on position");
        eprintln!("Position cost: {:?}", pos.cost);
    }

    /// The compound site (`{a # b}`) reaches the same underflow by a
    /// different route: it sums `|units| * a + b` and divides that by
    /// `|units|`, so `{0 # 2.55 USD}` over `Decimal::MAX` units lands on the
    /// identical unusable quotient (#2340).
    #[test]
    fn an_augmenting_compound_cost_that_underflows_to_zero_is_reported() {
        let engine = BookingEngine::new();

        let cost = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::Compound {
                per_unit: Decimal::ZERO,
                total: dec!(2.55),
            })
            .with_currency("USD");
        let buy = Transaction::new(date(2024, 1, 15), "compound cost over enormous units")
            .with_synthesized_posting(
                Posting::new("Assets:Shares", Amount::new(Decimal::MAX, "SHARES")).with_cost(cost),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-2.55), "USD")));

        let err = engine
            .book(&buy)
            .expect_err("a compound cost that cannot be represented must not be booked");
        // On the VARIANT, not on a substring of the message. A message match
        // is satisfied by any error that happens to use the word, including
        // ones from a different failure entirely, and AGENTS.md names that
        // exact shape as a guard a future divergence cannot trip.
        assert!(
            matches!(
                &err,
                BookingError::PerUnitCostUnderflow { currency, total, units, .. }
                    if currency.as_str() == "USD" && *total == dec!(2.55) && *units == Decimal::MAX
            ),
            "expected the per-unit underflow, named as such (#2689), got {err:?}"
        );
    }

    /// And the reduction filter: a `{{total}}` on a SALE is turned into a
    /// per-unit lot-match filter before any lot is looked at, so the same
    /// underflow is reachable with nothing in the inventory at all (#2340).
    #[test]
    fn a_reducing_total_cost_that_underflows_to_zero_is_reported() {
        let engine = BookingEngine::new();

        let cost = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::Total { value: dec!(2.55) })
            .with_currency("USD");
        let sell = Transaction::new(date(2024, 1, 15), "sell enormous units at a total cost")
            .with_synthesized_posting(
                Posting::new("Assets:Shares", Amount::new(-Decimal::MAX, "SHARES")).with_cost(cost),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(2.55), "USD")));

        let err = engine
            .book(&sell)
            .expect_err("a lot filter that cannot be represented must not be built");
        assert!(
            matches!(
                &err,
                BookingError::PerUnitCostUnderflow { currency, total, units, .. }
                    if currency.as_str() == "USD" && *total == dec!(2.55) && *units == Decimal::MAX
            ),
            "expected the per-unit underflow, named as such (#2689), got {err:?}"
        );
    }

    /// The augmentation site shares the underflow the fuzzer found on the
    /// interpolation site (#2340): `{{2.55 USD}}` over `Decimal::MAX` units
    /// derives a per-unit of 0, which cannot reproduce the 2.55 total.
    /// `checked_div` sees nothing wrong — the quotient underflowed rather
    /// than overflowed — so the construction itself has to be checked.
    #[test]
    fn an_augmenting_total_cost_that_underflows_to_zero_is_reported() {
        let engine = BookingEngine::new();

        let cost = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::Total { value: dec!(2.55) })
            .with_currency("USD");
        let buy = Transaction::new(date(2024, 1, 15), "total cost over enormous units")
            .with_synthesized_posting(
                Posting::new("Assets:Shares", Amount::new(Decimal::MAX, "SHARES")).with_cost(cost),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-2.55), "USD")));

        let err = engine
            .book(&buy)
            .expect_err("a per-unit that cannot reproduce its total must not be booked");
        assert!(
            matches!(
                &err,
                BookingError::PerUnitCostUnderflow { currency, total, units, .. }
                    if currency.as_str() == "USD" && *total == dec!(2.55) && *units == Decimal::MAX
            ),
            "expected the per-unit underflow, named as such (#2689), got {err:?}"
        );
    }

    #[test]
    fn test_book_partial_wildcard_reduction_of_total_cost_lot() {
        // #2048: partial `{}` reduction of a `{{total-cost}}` lot must preserve
        // the exact stored lot cost rather than re-dividing `(take * c) / take`,
        // which loses 96-bit decimal precision and fails subsequent application.
        let mut engine = BookingEngine::new();

        // Buy 0.923641233 ETH {{590645.78 CLP}}
        let mut buy_cost = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::Total {
                value: dec!(590645.78),
            })
            .with_currency("CLP");
        buy_cost.label = Some("eth-batch-1".to_string());
        let buy = Transaction::new(date(2017, 12, 3), "buy with total cost")
            .with_synthesized_posting(
                Posting::new("Assets:ETH", Amount::new(dec!(0.923641233), "ETH"))
                    .with_cost(buy_cost),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:CLP",
                Amount::new(dec!(-590645.78), "CLP"),
            ));

        engine.apply(&buy).expect("buy fits in Decimal");

        // Partial sell 1: -0.02 ETH {} (failed on base: E4001 NoMatchingLot)
        let sell1 = Transaction::new(date(2017, 12, 29), "partial sell 1")
            .with_synthesized_posting(
                Posting::new("Assets:ETH", Amount::new(dec!(-0.02), "ETH"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:CLP", Amount::new(dec!(100000), "CLP")))
            .with_synthesized_posting(Posting::auto("Income:PnL"));

        let booked1 = engine
            .book_and_interpolate(&sell1)
            .expect("booking sell 1 should succeed");

        assert_eq!(
            booked1.transaction.postings[0]
                .cost
                .as_ref()
                .and_then(|c| c.label.as_deref()),
            Some("eth-batch-1"),
            "matched lot label must be preserved on single-lot reduction"
        );

        engine
            .apply(&booked1.transaction)
            .expect("applying booked partial reduction 1 must succeed");

        // Partial sell 2: -0.029 ETH {} (also failed on base)
        let sell2 = Transaction::new(date(2018, 1, 15), "partial sell 2")
            .with_synthesized_posting(
                Posting::new("Assets:ETH", Amount::new(dec!(-0.029), "ETH"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:CLP", Amount::new(dec!(150000), "CLP")))
            .with_synthesized_posting(Posting::auto("Income:PnL"));

        let booked2 = engine
            .book_and_interpolate(&sell2)
            .expect("booking sell 2 should succeed");

        engine
            .apply(&booked2.transaction)
            .expect("applying booked partial reduction 2 must succeed");

        let inv = engine.inventory(&"Assets:ETH".into()).unwrap();
        assert_eq!(inv.units("ETH"), dec!(0.874641233));
    }

    #[test]
    fn test_book_total_cost_then_sell() {
        // Test that book() correctly handles total cost syntax and preserves
        // full precision for accurate capital gains calculation.
        let mut engine = BookingEngine::new();

        // Buy 1.763 VIIIX with total cost {{300.00 USD}}
        let buy = Transaction::new(date(2016, 1, 16), "Buy stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(1.763), "VIIIX")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total {
                            value: dec!(300.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-300.00), "USD"),
            ));

        // Use book() to test the booking path with total cost
        let booked_buy = engine.book(&buy).unwrap();
        engine
            .apply(&booked_buy.transaction)
            .expect("fixture fits in Decimal");

        // Check that per-unit cost was calculated (300/1.763)
        let buy_posting = &booked_buy.transaction.postings[0];
        assert!(buy_posting.cost.is_some());
        let cost_spec = buy_posting.cost.as_deref().unwrap();
        // Booking should have converted the user-written Total into
        // the post-booking PerUnitFromTotal shape — the per-unit value
        // is computed for lot tracking and the total is preserved for
        // exact residual math.
        assert!(matches!(
            cost_spec.number,
            Some(rustledger_core::CostNumber::PerUnitFromTotal(_))
        ));

        // Sell all shares at $191 per unit
        let sell = Transaction::new(date(2016, 6, 15), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-1.763), "VIIIX"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(191.00), "USD"))),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(336.73), "USD"), // 1.763 * 191 = 336.733
            ))
            .with_synthesized_posting(Posting::auto("Income:CapitalGains"));

        let booked_sell = engine.book(&sell).unwrap();

        // Capital gain should be: 336.73 - 300.00 = 36.73
        // With full precision preserved, this should be accurate
        assert_eq!(booked_sell.gains.len(), 1);
        let gain = &booked_sell.gains[0];
        // The gain should be close to 36.73 (sale proceeds - cost basis)
        // Sale: 1.763 * 191 = 336.733, Cost: 300.00, Gain ≈ 36.73
        eprintln!(
            "Capital gain: {:?}",
            gain.proceeds.number - gain.cost_basis.number
        );
    }

    #[test]
    fn test_book_reduction_with_total_cost_syntax() {
        let mut engine = BookingEngine::new();

        // Buy 2 CCCC at 50.00 USD each = 100.00 USD total
        let buy = Transaction::new(date(2026, 1, 1), "Buy stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(2.0), "CCCC")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total {
                            value: dec!(100.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-100.00), "USD"),
            ));

        let booked_buy = engine.book(&buy).unwrap();
        engine.apply(&booked_buy.transaction).unwrap();

        // Sell 2 CCCC by specifying the lot using total cost syntax without explicit date
        let sell = Transaction::new(date(2026, 2, 1), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-2.0), "CCCC")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total {
                            value: dec!(100.00),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(100.00), "USD"),
            ));

        // Before the fix, this would fail because the reduction's cost would be overwritten
        // with a sale date (2026-02-01) date instead of preserving the acquisition date (2026-01-01),
        // causing a "No matching lot" error when apply() tries to find it.
        let booked_sell = engine.book(&sell).unwrap();

        let sell_posting = &booked_sell.transaction.postings[0];
        let cost = sell_posting.cost.as_ref().unwrap();

        // The date on the cost should be the acquisition date (2026, 1, 1), not the sale date
        assert_eq!(cost.date, Some(date(2026, 1, 1)));

        engine.apply(&booked_sell.transaction).unwrap();
    }

    fn tc_total_cost(total: Decimal, on: Option<NaiveDate>) -> CostSpec {
        CostSpec {
            number: Some(rustledger_core::CostNumber::Total { value: total }),
            currency: Some("USD".into()),
            date: on,
            label: None,
            merge: false,
        }
    }

    fn tc_per_unit_cost(value: Decimal) -> CostSpec {
        CostSpec {
            number: Some(rustledger_core::CostNumber::PerUnit { value }),
            currency: Some("USD".into()),
            date: None,
            label: None,
            merge: false,
        }
    }

    fn tc_trade(
        on: NaiveDate,
        account: &str,
        units: Decimal,
        commodity: &str,
        cost: CostSpec,
        cash: Decimal,
    ) -> Transaction {
        Transaction::new(on, "trade")
            .with_synthesized_posting(
                Posting::new(account, Amount::new(units, commodity)).with_cost(cost),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(cash, "USD")))
    }

    fn tc_is_no_matching_lot(result: &Result<BookedTransaction, BookingError>) -> bool {
        matches!(
            result,
            Err(BookingError::Inventory(AccountedBookingError {
                error: rustledger_core::BookingError::NoMatchingLot { .. },
                ..
            }))
        )
    }

    /// A `{{T}}` reduction names its lot by the total. A wrong total must not
    /// match, dated, undated, or partial; the right one still books (#2325).
    #[test]
    fn test_book_total_cost_reduction_rejects_a_wrong_total() {
        let mut engine = BookingEngine::new();
        let buy = tc_trade(
            date(2026, 1, 1),
            "Assets:Stock",
            dec!(2),
            "W1",
            tc_total_cost(dec!(100.00), None),
            dec!(-100.00),
        );
        let booked = engine.book(&buy).unwrap();
        engine.apply(&booked.transaction).unwrap();

        for sell in [
            tc_trade(
                date(2026, 2, 1),
                "Assets:Stock",
                dec!(-2),
                "W1",
                tc_total_cost(dec!(90.00), None),
                dec!(90.00),
            ),
            tc_trade(
                date(2026, 2, 1),
                "Assets:Stock",
                dec!(-2),
                "W1",
                tc_total_cost(dec!(90.00), Some(date(2026, 1, 1))),
                dec!(90.00),
            ),
            tc_trade(
                date(2026, 2, 1),
                "Assets:Stock",
                dec!(-1),
                "W1",
                tc_total_cost(dec!(40.00), None),
                dec!(40.00),
            ),
        ] {
            let result = engine.book(&sell);
            assert!(
                tc_is_no_matching_lot(&result),
                "a wrong total must not match the lot: {:?}",
                result.as_ref().err()
            );
        }

        for sell in [
            tc_trade(
                date(2026, 2, 1),
                "Assets:Stock",
                dec!(-1),
                "W1",
                tc_total_cost(dec!(50.00), None),
                dec!(50.00),
            ),
            tc_trade(
                date(2026, 2, 1),
                "Assets:Stock",
                dec!(-2),
                "W1",
                tc_total_cost(dec!(100.00), Some(date(2026, 1, 1))),
                dec!(100.00),
            ),
        ] {
            let result = engine.book(&sell);
            assert!(
                result.is_ok(),
                "the right total must book: {:?}",
                result.as_ref().err()
            );
        }
    }

    /// The same across lots: before the per-unit filter, a `{{T}}` sale that
    /// spans several lots booked with any total at all (#2325).
    #[test]
    fn test_book_total_cost_reduction_across_lots_rejects_a_wrong_total() {
        let mut engine = BookingEngine::new();
        for day in [1, 2] {
            let buy = tc_trade(
                date(2026, 1, day),
                "Assets:Fifo",
                dec!(1),
                "W3",
                tc_per_unit_cost(dec!(50.00)),
                dec!(-50.00),
            );
            let booked = engine.book(&buy).unwrap();
            engine.apply(&booked.transaction).unwrap();
        }

        let wrong = tc_trade(
            date(2026, 2, 1),
            "Assets:Fifo",
            dec!(-2),
            "W3",
            tc_total_cost(dec!(90.00), None),
            dec!(90.00),
        );
        let result = engine.book(&wrong);
        assert!(
            tc_is_no_matching_lot(&result),
            "a wrong total must not match across lots: {:?}",
            result.as_ref().err()
        );

        let right = tc_trade(
            date(2026, 2, 1),
            "Assets:Fifo",
            dec!(-2),
            "W3",
            tc_total_cost(dec!(100.00), None),
            dec!(100.00),
        );
        let booked = engine
            .book(&right)
            .expect("the right total books across both lots");
        engine.apply(&booked.transaction).unwrap();
        let left = engine
            .inventory(&"Assets:Fifo".into())
            .map_or(Decimal::ZERO, |inv| inv.units("W3"));
        assert_eq!(left, Decimal::ZERO);
    }

    /// The total names the lot: `{{60}}` takes the dear lot and leaves the
    /// cheap one, which is not the lot FIFO would pick. Beancount agrees.
    #[test]
    fn test_book_total_cost_reduction_picks_the_lot_its_total_names() {
        for (total, survivor) in [(dec!(60.00), dec!(40.00)), (dec!(40.00), dec!(60.00))] {
            let mut engine = BookingEngine::new();
            for (day, cost) in [(1, dec!(40.00)), (2, dec!(60.00))] {
                let buy = tc_trade(
                    date(2026, 1, day),
                    "Assets:Pick",
                    dec!(1),
                    "W4",
                    tc_per_unit_cost(cost),
                    -cost,
                );
                let booked = engine.book(&buy).unwrap();
                engine.apply(&booked.transaction).unwrap();
            }

            let sell = tc_trade(
                date(2026, 2, 1),
                "Assets:Pick",
                dec!(-1),
                "W4",
                tc_total_cost(total, None),
                total,
            );
            let booked = engine
                .book(&sell)
                .unwrap_or_else(|e| panic!("the total names one lot: {e:?}"));
            engine.apply(&booked.transaction).unwrap();

            let left: Vec<Decimal> = engine
                .inventory(&"Assets:Pick".into())
                .expect("the account still holds the other lot")
                .positions()
                .filter(|p| p.units.currency == "W4")
                .filter_map(|p| p.cost.as_ref().map(|c| c.number))
                .collect();
            assert_eq!(
                left,
                vec![survivor],
                "the reduction must leave the other lot"
            );
        }
    }

    /// Covering a short names its lot by total too. `units.abs()` is what
    /// lets a positive-units reduction match the negative lot (#2325).
    #[test]
    fn test_book_total_cost_reduction_covers_a_short() {
        let mut engine = BookingEngine::new();
        let short = tc_trade(
            date(2026, 1, 1),
            "Assets:Short",
            dec!(-2),
            "W5",
            tc_total_cost(dec!(100.00), None),
            dec!(100.00),
        );
        let booked = engine.book(&short).unwrap();
        engine.apply(&booked.transaction).unwrap();

        let wrong = tc_trade(
            date(2026, 2, 1),
            "Assets:Short",
            dec!(2),
            "W5",
            tc_total_cost(dec!(90.00), None),
            dec!(-90.00),
        );
        let result = engine.book(&wrong);
        assert!(
            tc_is_no_matching_lot(&result),
            "a wrong total must not cover the short: {:?}",
            result.as_ref().err()
        );

        let right = tc_trade(
            date(2026, 2, 1),
            "Assets:Short",
            dec!(2),
            "W5",
            tc_total_cost(dec!(100.00), None),
            dec!(-100.00),
        );
        let booked = engine
            .book(&right)
            .expect("the right total covers the short");
        engine.apply(&booked.transaction).unwrap();
        let left = engine
            .inventory(&"Assets:Short".into())
            .map_or(Decimal::ZERO, |inv| inv.units("W5"));
        assert_eq!(left, Decimal::ZERO);
    }

    /// A total far larger than the unit count makes `total / |units|` leave
    /// `Decimal`'s range. The division was bare where the multiplication beside
    /// it had been made checked (#1863), so an absurd-but-parseable ledger
    /// panicked the process instead of being diagnosed (#2327).
    ///
    /// `7.9e28` is just under `Decimal::MAX`; over `1e-10` units it needs
    /// `7.9e38`, which does not fit.
    fn tc_huge_total() -> Decimal {
        Decimal::from_str_exact("79000000000000000000000000000").expect("fits in Decimal")
    }

    #[test]
    fn test_book_augmentation_with_unrepresentable_per_unit_errors() {
        let engine = BookingEngine::new();
        let buy = tc_trade(
            date(2026, 1, 1),
            "Assets:Tiny",
            Decimal::from_str_exact("0.0000000001").expect("fits"),
            "W7",
            tc_total_cost(tc_huge_total(), None),
            dec!(-1.00),
        );
        let result = engine.book(&buy);
        assert!(
            result.is_err(),
            "an unrepresentable per-unit cost must be reported, not panicked on"
        );
    }

    #[test]
    fn test_book_total_cost_reduction_with_unrepresentable_per_unit_errors() {
        let mut engine = BookingEngine::new();
        let tiny = Decimal::from_str_exact("0.0000000001").expect("fits");
        let buy = tc_trade(
            date(2026, 1, 1),
            "Assets:Tiny",
            tiny,
            "W8",
            tc_total_cost(dec!(1.00), None),
            dec!(-1.00),
        );
        let booked = engine.book(&buy).expect("a sane total books");
        engine.apply(&booked.transaction).unwrap();

        let sell = tc_trade(
            date(2026, 2, 1),
            "Assets:Tiny",
            -tiny,
            "W8",
            tc_total_cost(tc_huge_total(), None),
            dec!(1.00),
        );
        let result = engine.book(&sell);
        assert!(
            result.is_err(),
            "an unrepresentable per-unit filter must be reported, not panicked on"
        );
    }

    #[test]
    fn test_book_compound_cost_with_unrepresentable_per_unit_errors() {
        let engine = BookingEngine::new();
        let mut spec = tc_total_cost(dec!(0), None);
        spec.number = Some(rustledger_core::CostNumber::Compound {
            per_unit: dec!(0),
            total: tc_huge_total(),
        });
        let buy = tc_trade(
            date(2026, 1, 1),
            "Assets:Tiny",
            Decimal::from_str_exact("0.0000000001").expect("fits"),
            "W9",
            spec,
            dec!(-1.00),
        );
        let result = engine.book(&buy);
        assert!(
            result.is_err(),
            "an unrepresentable compound per-unit must be reported, not panicked on"
        );
    }

    #[test]
    fn test_cost_spec_currency_inference() {
        let mut engine = BookingEngine::new();

        // SELLOPT: -1 AAPL {40.0} @ 0.4 USD — the cost has a number (40.0) but no
        // cost currency. Booking infers it from the price annotation and fills it
        // *into* the cost spec, so by the time `apply` runs the currency is already
        // resolved. The production pipeline books before applying, so this drives
        // that real `book_and_interpolate` → `apply` path rather than calling
        // `apply` standalone.
        let sell = Transaction::new(date(2022, 6, 17), "SELLOPT")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-1), "AAPL"))
                    .with_cost(
                        CostSpec::empty().with_number(rustledger_core::CostNumber::PerUnit {
                            value: dec!(40.0),
                        }),
                    )
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(0.4), "USD"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Stock", Amount::new(dec!(40.0), "USD")));

        let booked = engine
            .book_and_interpolate(&sell)
            .expect("booking should succeed");
        engine
            .apply(&booked.transaction)
            .expect("fixture fits in Decimal");

        let inv = engine.inventory(&"Assets:Stock".into()).unwrap();

        // The AAPL position carries cost with the price-inferred USD currency.
        let aapl_pos = inv
            .positions()
            .find(|p| p.units.currency.as_ref() == "AAPL")
            .expect("Should have AAPL position");

        assert!(aapl_pos.cost.is_some(), "AAPL position should have cost");
        let cost = aapl_pos.cost.as_ref().unwrap();
        assert_eq!(cost.currency.as_ref(), "USD", "Cost currency should be USD");
        assert_eq!(cost.number, dec!(40.0), "Cost number should be 40.0");
    }

    #[test]
    fn test_booking_engine_with_method() {
        // Test that with_method creates engine with specified booking method
        let engine = BookingEngine::with_method(BookingMethod::Lifo);
        assert!(engine.inventories.is_empty());

        // Also test default is FIFO
        let default_engine = BookingEngine::new();
        assert!(default_engine.inventories.is_empty());
    }

    #[test]
    fn test_book_sell_with_total_price() {
        let mut engine = BookingEngine::new();

        // Buy 10 AAPL at $150
        let buy = Transaction::new(date(2024, 1, 15), "Buy stock")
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

        engine.apply(&buy).expect("fixture fits in Decimal");

        // Sell 5 AAPL with total price annotation (not per-unit)
        // Total price = $875 for 5 shares = $175/share
        let sell = Transaction::new(date(2024, 6, 15), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::total(Amount::new(dec!(875.00), "USD"))),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(875.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Income:CapitalGains"));

        let booked = engine.book(&sell).unwrap();

        // Check that gain was calculated correctly
        // Gain = 875 - (5 * 150) = 875 - 750 = 125
        assert_eq!(booked.gains.len(), 1, "Expected 1 gain");
        let gain = &booked.gains[0];
        assert_eq!((gain.proceeds.number - gain.cost_basis.number), dec!(125));
    }

    #[test]
    fn test_book_transactions_multiple() {
        // Buy 10 AAPL at $150
        let buy = Transaction::new(date(2024, 1, 15), "Buy stock")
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

        // Sell 5 AAPL
        let sell = Transaction::new(date(2024, 6, 15), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(175.00), "USD"))),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(875.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Income:CapitalGains"));

        let transactions = vec![buy, sell];
        let results = book_transactions(&transactions, BookingMethod::Fifo);

        assert_eq!(results.len(), 2);
        assert!(results[0].is_ok());
        assert!(results[1].is_ok());
    }

    /// Issue #1705: an augmenting `{}` lot gets its cost inferred from the
    /// residual, and a later `{}` reduction of that lot then books cleanly
    /// (previously the reduction hit a spurious "2 unknowns" error because
    /// the augmenting lot carried no cost basis to match).
    #[test]
    fn test_augmenting_empty_cost_then_reduce() {
        // buy: 1000 USD {} against -900 EUR  → lot booked at 0.90 EUR/unit
        let buy = Transaction::new(date(2024, 1, 2), "buy USD")
            .with_synthesized_posting(
                Posting::new("Assets:Broker", Amount::new(dec!(1000), "USD"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-900), "EUR")));

        // sell: -100 USD {} + 95 EUR + PnL residual  → reduce at 0.90, PnL = -5 EUR
        let sell = Transaction::new(date(2024, 1, 5), "sell part")
            .with_synthesized_posting(
                Posting::new("Assets:Broker", Amount::new(dec!(-100.00), "USD"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Expenses:Misc", Amount::new(dec!(95), "EUR")))
            .with_synthesized_posting(Posting::auto("Income:Trading:PnL"));

        let results = book_transactions(&[buy, sell], BookingMethod::Fifo);
        assert_eq!(results.len(), 2);

        let buy_txn = &results[0].as_ref().expect("buy should book").transaction;
        let buy_cost = buy_txn.postings[0].cost.as_ref().expect("cost present");
        assert_eq!(
            buy_cost
                .number
                .as_ref()
                .and_then(rustledger_core::CostNumber::per_unit),
            Some(dec!(0.90))
        );
        assert_eq!(buy_cost.currency.as_deref(), Some("EUR"));

        // The `{}` reduction booked cleanly and the PnL residual solved to -5 EUR.
        let sell_txn = &results[1].as_ref().expect("sell should book").transaction;
        let pnl = sell_txn
            .postings
            .iter()
            .find(|p| p.account.as_str() == "Income:Trading:PnL")
            .expect("PnL posting present");
        let pnl_amount = pnl
            .units
            .as_ref()
            .and_then(|u| u.as_amount())
            .expect("PnL filled");
        assert_eq!(pnl_amount.number, dec!(-5));
        assert_eq!(pnl_amount.currency.as_str(), "EUR");
    }

    #[test]
    fn test_book_augmentation_not_reduction() {
        let mut engine = BookingEngine::new();

        // First, add existing inventory with positive AAPL
        let buy = Transaction::new(date(2024, 1, 15), "Buy stock")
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

        engine.apply(&buy).expect("fixture fits in Decimal");

        // Now try to book another buy (augmentation, not reduction)
        // This has empty cost but same sign as inventory, so it's not a reduction
        let another_buy = Transaction::new(date(2024, 2, 15), "Buy more")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(5), "AAPL"))
                    .with_cost(CostSpec::empty()), // Empty cost but augmentation
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-750.00), "USD"),
            ));

        // History: originally pinned "should not error - just skip lot
        // matching" (booked the lot UNCOSTED — silent corruption); the
        // #1708 interim guard made it a loud error; the #1705 solver now
        // books it at the residual-inferred cost like beancount. The
        // engine-level book() leaves the {} spec for interpolation, so
        // this remains not-an-error with no booked indices.
        let booked = engine.book(&another_buy).unwrap();
        assert!(
            booked.booked_indices.is_empty(),
            "augmentation books via interpolation, not lot matching"
        );
    }

    #[test]
    fn test_book_no_inventory_for_account() {
        let engine = BookingEngine::new();

        // Try to book a sell without any prior inventory
        let sell = Transaction::new(date(2024, 6, 15), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(875.00), "USD"),
            ));

        // Should succeed but with no booked indices (no inventory to match against)
        let booked = engine.book(&sell).unwrap();
        assert!(
            booked.booked_indices.is_empty(),
            "No inventory means no lot matching"
        );
    }

    #[test]
    fn test_book_booked_indices_in_posting_order() {
        let mut engine = BookingEngine::new();
        let lot = |account: &str, units: Decimal, currency: &str| {
            Posting::new(account, Amount::new(units, currency)).with_cost(
                CostSpec::empty()
                    .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(10) })
                    .with_currency("USD"),
            )
        };
        let buy = Transaction::new(date(2024, 1, 15), "Buy")
            .with_synthesized_posting(lot("Assets:A", dec!(5), "AAA"))
            .with_synthesized_posting(lot("Assets:B", dec!(5), "BBB"))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-100), "USD")));
        engine.apply(&buy).expect("fixture fits in Decimal");

        // Two reductions on different accounts, around a cash posting and
        // followed by a `{{T}}` augmentation: each one booked, in order.
        let sell = Transaction::new(date(2024, 2, 15), "Sell")
            .with_synthesized_posting(
                Posting::new("Assets:A", Amount::new(dec!(-2), "AAA")).with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(40), "USD")))
            .with_synthesized_posting(
                Posting::new("Assets:B", Amount::new(dec!(-2), "BBB")).with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(
                Posting::new("Assets:C", Amount::new(dec!(4), "CCC")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::Total { value: dec!(40) })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-40), "USD")));
        let booked = engine.book(&sell).unwrap();
        assert_eq!(booked.booked_indices, vec![0, 2, 3]);
    }

    #[test]
    fn test_book_zero_gain() {
        let mut engine = BookingEngine::new();

        // Buy 10 AAPL at $150
        let buy = Transaction::new(date(2024, 1, 15), "Buy stock")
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

        engine.apply(&buy).expect("fixture fits in Decimal");

        // Sell at same price - zero gain
        let sell = Transaction::new(date(2024, 6, 15), "Sell stock")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(150.00), "USD"))),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(750.00), "USD"),
            ));

        let booked = engine.book(&sell).unwrap();

        // A break-even sale is still a reportable disposal (a Form 8949 line), so it
        // IS recorded — with a zero gain, the lot's units/basis/proceeds, and the
        // acquisition date. (`CapitalGain` records disposals, not only non-zero
        // gains; this is the shape the capital-gains report consumes.)
        assert_eq!(booked.gains.len(), 1, "the disposal is recorded");
        let g = &booked.gains[0];
        assert_eq!(
            (g.proceeds.number - g.cost_basis.number),
            dec!(0),
            "zero gain"
        );
        assert_eq!(g.units, dec!(5));
        assert_eq!(g.cost_basis.number, dec!(750.00));
        assert_eq!(g.proceeds.number, dec!(750.00));
        assert_eq!(g.acquired_date, Some(date(2024, 1, 15)));
    }

    /// A sale crossing MULTIPLE lots yields one `CapitalGain` per matched lot, each
    /// with its own acquisition date, cost basis, and pro-rated proceeds (Form 8949
    /// shape). Previously a multi-lot reduction recorded no gains at all.
    #[test]
    fn test_book_gain_across_multiple_lots() {
        let mut engine = BookingEngine::new(); // FIFO
        let lot = |d, n, cost| {
            Transaction::new(d, "buy")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(n, "AAPL")).with_cost(
                        CostSpec::empty()
                            .with_number(rustledger_core::CostNumber::PerUnit { value: cost })
                            .with_currency("USD"),
                    ),
                )
                .with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(-n * cost, "USD"),
                ))
        };
        engine
            .apply(&lot(date(2020, 1, 1), dec!(5), dec!(100)))
            .expect("fixture fits in Decimal");
        engine
            .apply(&lot(date(2020, 6, 1), dec!(5), dec!(120)))
            .expect("fixture fits in Decimal");

        // Sell 8 @ 150: FIFO takes 5 from lot 1 (@100) then 3 from lot 2 (@120).
        let sell = Transaction::new(date(2021, 1, 1), "sell")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-8), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(150), "USD"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(1200), "USD")));
        let g = engine.book(&sell).unwrap().gains;

        assert_eq!(g.len(), 2, "one disposal per matched lot");
        // Lot 1: 5 units, acquired 2020-01-01, basis 500, proceeds 750, gain 250.
        assert_eq!(g[0].units, dec!(5));
        assert_eq!(g[0].acquired_date, Some(date(2020, 1, 1)));
        assert_eq!(g[0].cost_basis.number, dec!(500));
        assert_eq!(g[0].proceeds.number, dec!(750));
        assert_eq!((g[0].proceeds.number - g[0].cost_basis.number), dec!(250));
        // Lot 2: 3 units, acquired 2020-06-01, basis 360, proceeds 450, gain 90.
        assert_eq!(g[1].units, dec!(3));
        assert_eq!(g[1].acquired_date, Some(date(2020, 6, 1)));
        assert_eq!(g[1].cost_basis.number, dec!(360));
        assert_eq!(g[1].proceeds.number, dec!(450));
        assert_eq!((g[1].proceeds.number - g[1].cost_basis.number), dec!(90));
    }

    /// A single-lot `@@` (total) sale records the stated total as proceeds
    /// EXACTLY, with no `total / units × units` division tail — even when the
    /// total does not divide evenly by the units.
    #[test]
    fn test_book_total_price_single_lot_exact() {
        let mut engine = BookingEngine::new();
        // Buy 3 AAPL at $30 (basis 90).
        engine
            .apply(
                &Transaction::new(date(2024, 1, 1), "buy")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(3), "AAPL")).with_cost(
                            CostSpec::empty()
                                .with_number(rustledger_core::CostNumber::PerUnit {
                                    value: dec!(30),
                                })
                                .with_currency("USD"),
                        ),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-90), "USD"),
                    )),
            )
            .expect("fixture fits in Decimal");
        // Sell all 3 for a TOTAL of $100 (100 / 3 does not terminate).
        let sell = Transaction::new(date(2024, 6, 1), "sell")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-3), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::total(Amount::new(dec!(100), "USD"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(100), "USD")));
        let g = engine.book(&sell).unwrap().gains;
        assert_eq!(g.len(), 1);
        // Exact — NOT 99.9999…28dp — because the last (only) lot takes the remainder.
        assert_eq!(g[0].proceeds.number, dec!(100));
        assert_eq!(g[0].cost_basis.number, dec!(90));
        assert_eq!((g[0].proceeds.number - g[0].cost_basis.number), dec!(10));
    }

    /// A multi-lot `@@` (total) sale pro-rates the stated total across lots so the
    /// per-lot proceeds sum EXACTLY to the total (no over- or under-counting).
    #[test]
    fn test_book_total_price_multi_lot_sums_to_total() {
        let mut engine = BookingEngine::new(); // FIFO
        let lot = |d, n, cost| {
            Transaction::new(d, "buy")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(n, "AAPL")).with_cost(
                        CostSpec::empty()
                            .with_number(rustledger_core::CostNumber::PerUnit { value: cost })
                            .with_currency("USD"),
                    ),
                )
                .with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(-n * cost, "USD"),
                ))
        };
        engine
            .apply(&lot(date(2020, 1, 1), dec!(5), dec!(100)))
            .expect("fixture fits in Decimal");
        engine
            .apply(&lot(date(2020, 6, 1), dec!(5), dec!(120)))
            .expect("fixture fits in Decimal");
        // Sell 8 for a TOTAL of $1200: FIFO 5 from lot 1, 3 from lot 2.
        let sell = Transaction::new(date(2021, 1, 1), "sell")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-8), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::total(Amount::new(dec!(1200), "USD"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(1200), "USD")));
        let g = engine.book(&sell).unwrap().gains;
        assert_eq!(g.len(), 2);
        assert_eq!(g[0].proceeds.number, dec!(750)); // 1200 × 5/8
        assert_eq!(g[1].proceeds.number, dec!(450)); // remainder: 1200 − 750
        assert_eq!(
            g[0].proceeds.number + g[1].proceeds.number,
            dec!(1200),
            "per-lot proceeds sum exactly to the stated total"
        );
    }

    /// A multi-lot `@@` (total) sale whose total does NOT divide evenly gives each
    /// lot its EXACT pro-rata share (`total × units / total_units`) — never rounded
    /// or forced (which distorts round-dollar totals and can go negative). The
    /// shares are exact fractions that round to the expected cents and sum to the
    /// stated total.
    #[test]
    fn test_book_total_price_uneven_split_is_exact_prorata() {
        let mut engine = BookingEngine::new(); // FIFO
        let lot = |d, n, cost| {
            Transaction::new(d, "buy")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(n, "AAPL")).with_cost(
                        CostSpec::empty()
                            .with_number(rustledger_core::CostNumber::PerUnit { value: cost })
                            .with_currency("USD"),
                    ),
                )
                .with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(-n * cost, "USD"),
                ))
        };
        engine
            .apply(&lot(date(2020, 1, 1), dec!(1), dec!(10)))
            .expect("fixture fits in Decimal");
        engine
            .apply(&lot(date(2020, 6, 1), dec!(2), dec!(10)))
            .expect("fixture fits in Decimal");
        // Sell 3 for a round-dollar TOTAL of 100 (scale 0): FIFO 1 + 2. 100/3 does
        // not terminate — the shares must NOT be rounded to whole dollars.
        let sell = Transaction::new(date(2021, 1, 1), "sell")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-3), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::total(Amount::new(dec!(100), "USD"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(100), "USD")));
        let g = engine.book(&sell).unwrap().gains;
        assert_eq!(g.len(), 2);
        // Exact pro-rata: 100 × 1/3 and 100 × 2/3 (NOT 33 and 67 whole-dollar).
        assert_eq!(g[0].proceeds.number, dec!(100) * dec!(1) / dec!(3));
        assert_eq!(g[1].proceeds.number, dec!(100) * dec!(2) / dec!(3));
        // Positive (never a negative last-lot remainder), rounding to the true cents.
        assert!(g[0].proceeds.number > dec!(0) && g[1].proceeds.number > dec!(0));
        assert_eq!(g[0].proceeds.number.round_dp(2), dec!(33.33));
        assert_eq!(g[1].proceeds.number.round_dp(2), dec!(66.67));
        assert_eq!(
            (g[0].proceeds.number + g[1].proceeds.number).round_dp(2),
            dec!(100.00),
            "shares sum to the stated total at cent precision"
        );
    }

    /// A coarse-scale `@@` total split across MANY lots never produces a negative
    /// per-lot proceeds (the old round-to-scale-plus-remainder scheme could:
    /// `@@ 2 USD` over four lots rounded the first three UP past the total, driving
    /// the last lot negative). Exact pro-rata keeps every lot positive.
    #[test]
    fn test_book_total_price_coarse_scale_never_negative() {
        let mut engine = BookingEngine::new(); // FIFO
        let lot = |d, n: Decimal| {
            Transaction::new(d, "buy")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(n, "AAPL")).with_cost(
                        CostSpec::empty()
                            .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(1) })
                            .with_currency("USD"),
                    ),
                )
                .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(-n, "USD")))
        };
        engine
            .apply(&lot(date(2020, 1, 1), dec!(3)))
            .expect("fixture fits in Decimal");
        engine
            .apply(&lot(date(2020, 2, 1), dec!(3)))
            .expect("fixture fits in Decimal");
        engine
            .apply(&lot(date(2020, 3, 1), dec!(3)))
            .expect("fixture fits in Decimal");
        engine
            .apply(&lot(date(2020, 4, 1), dec!(1)))
            .expect("fixture fits in Decimal");
        // Sell all 10 for a round-dollar total of 2 (scale 0), FIFO 3+3+3+1.
        let sell = Transaction::new(date(2021, 1, 1), "sell")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-10), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::total(Amount::new(dec!(2), "USD"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(2), "USD")));
        let g = engine.book(&sell).unwrap().gains;
        assert_eq!(g.len(), 4);
        assert!(
            g.iter().all(|x| x.proceeds.number >= dec!(0)),
            "no lot has negative proceeds: {:?}",
            g.iter().map(|x| x.proceeds.number).collect::<Vec<_>>()
        );
        let total: Decimal = g.iter().map(|x| x.proceeds.number).sum();
        assert_eq!(total.round_dp(2), dec!(2.00), "shares sum to the total");
    }

    /// A `{}` sale priced in another currency than its lot's cost takes the
    /// price's currency as its cost currency, so no lot matches and nothing is
    /// recorded (#2571). This used to record a disposal with proceeds in EUR and
    /// a basis in USD, whose gain has no value without an FX rate.
    #[test]
    fn test_book_cross_currency_disposal_is_refused() {
        let mut engine = BookingEngine::new();
        // Buy 3 AAPL at cost 30 USD.
        engine
            .apply(
                &Transaction::new(date(2024, 1, 1), "buy")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(3), "AAPL")).with_cost(
                            CostSpec::empty()
                                .with_number(rustledger_core::CostNumber::PerUnit {
                                    value: dec!(30),
                                })
                                .with_currency("USD"),
                        ),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-90), "USD"),
                    )),
            )
            .expect("fixture fits in Decimal");
        // Sell priced in EUR.
        let sell = Transaction::new(date(2024, 6, 1), "sell")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-3), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(50), "EUR"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(150), "EUR")));
        match engine.book(&sell) {
            Err(BookingError::NoLotInInferredCostCurrency { cost, .. }) => {
                assert_eq!(cost.as_str(), "EUR");
            }
            other => panic!("expected NoLotInInferredCostCurrency(EUR), got {other:?}"),
        }
    }

    /// A `{}` sale priced in USD from lots held in USD and EUR sells only from
    /// the USD lots, even when the EUR lot is older and the method is FIFO
    /// (#2571), so every disposal recorded has proceeds and basis in one
    /// currency. It used to take the older EUR lot first and record a disposal
    /// across the two.
    #[test]
    fn test_book_priced_sale_takes_only_lots_in_the_price_currency() {
        let mut engine = BookingEngine::new(); // FIFO
        // Lot 1: 5 AAPL at 90 EUR (2020). Lot 2: 5 AAPL at 100 USD (2021).
        engine
            .apply(
                &Transaction::new(date(2020, 1, 1), "buy eur")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(5), "AAPL")).with_cost(
                            CostSpec::empty()
                                .with_number(rustledger_core::CostNumber::PerUnit {
                                    value: dec!(90),
                                })
                                .with_currency("EUR"),
                        ),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-450), "EUR"),
                    )),
            )
            .expect("fixture fits in Decimal");
        engine
            .apply(
                &Transaction::new(date(2021, 1, 1), "buy usd")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(5), "AAPL")).with_cost(
                            CostSpec::empty()
                                .with_number(rustledger_core::CostNumber::PerUnit {
                                    value: dec!(100),
                                })
                                .with_currency("USD"),
                        ),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-500), "USD"),
                    )),
            )
            .expect("fixture fits in Decimal");
        let sell = |n| {
            Transaction::new(date(2023, 1, 1), "sell")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(n, "AAPL"))
                        .with_cost(CostSpec::empty())
                        .with_price(PriceAnnotation::unit(Amount::new(dec!(150), "USD"))),
                )
                .with_synthesized_posting(Posting::auto("Assets:Cash"))
        };
        let g = engine.book(&sell(dec!(-5))).unwrap().gains;
        assert_eq!(g.len(), 1, "only the USD lot: {g:?}");
        assert_eq!(g[0].units, dec!(5));
        assert_eq!(g[0].cost_basis, Amount::new(dec!(500), "USD"));
        assert_eq!(g[0].proceeds, Amount::new(dec!(750), "USD"));
        // Eight is more than the USD lots hold: the EUR lot does not make up
        // the difference.
        assert!(matches!(
            engine.book(&sell(dec!(-8))),
            Err(BookingError::Inventory(_))
        ));
    }

    /// Closing a SHORT position: the gain sign and proceeds/basis are the mirror of
    /// a long disposal — you profit when you cover BELOW the price you shorted at.
    /// Sold 5 @ 100 (received 500), cover 5 @ 80 (paid 400) => +100 gain.
    #[test]
    fn test_book_short_cover_gain_sign_and_flag() {
        let mut engine = BookingEngine::new();
        // Open the short: sell 5 not held, at cost 100 (the price shorted at).
        engine
            .apply(
                &Transaction::new(date(2020, 1, 1), "open short")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL")).with_cost(
                            CostSpec::empty()
                                .with_number(rustledger_core::CostNumber::PerUnit {
                                    value: dec!(100),
                                })
                                .with_currency("USD"),
                        ),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(500), "USD"),
                    )),
            )
            .expect("fixture fits in Decimal");
        // Cover: buy 5 back at 80.
        let cover = Transaction::new(date(2020, 6, 1), "cover")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(5), "AAPL"))
                    .with_cost(CostSpec::empty())
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(80), "USD"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-400), "USD")));
        let g = engine.book(&cover).unwrap().gains;
        assert_eq!(g.len(), 1);
        assert!(g[0].short_sale, "closing a short is flagged");
        assert_eq!(
            g[0].proceeds.number,
            dec!(500),
            "short-open value is the proceeds"
        );
        assert_eq!(g[0].cost_basis.number, dec!(400), "cover cost is the basis");
        assert_eq!(
            (g[0].proceeds.number - g[0].cost_basis.number),
            dec!(100),
            "gain = proceeds - basis = +100"
        );
        assert_eq!(g[0].acquired_date, Some(date(2020, 1, 1)));
    }

    /// Test cost currency inference from other postings (issue #230).
    ///
    /// When a cost is specified without a currency (e.g., `{1}`), the currency
    /// should be inferred from simple postings in the same transaction.
    #[test]
    fn test_cost_currency_inference_from_other_postings() {
        let mut engine = BookingEngine::new();

        // Opening balance with cost without currency - should infer USD from other posting
        // 2026-01-01 * "Opening balance"
        //   Assets:Abc   1 ABC {1}           <- no currency, should infer USD
        //   Equity:Opening-Balances -1 USD
        let open = Transaction::new(date(2026, 1, 1), "Opening balance")
            .with_synthesized_posting(
                Posting::new("Assets:Abc", Amount::new(dec!(1), "ABC")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(1) }),
                ), // No currency!
            )
            .with_synthesized_posting(Posting::new(
                "Equity:Opening-Balances",
                Amount::new(dec!(-1), "USD"),
            ));

        // Book and apply the opening
        let booked = engine.book(&open).unwrap();
        engine
            .apply(&booked.transaction)
            .expect("fixture fits in Decimal");

        // Check that the cost spec was filled in with USD
        let cost_spec = booked.transaction.postings[0].cost.as_ref().unwrap();
        assert_eq!(
            cost_spec.currency.as_deref(),
            Some("USD"),
            "Cost currency should be inferred as USD from other posting"
        );

        // Check inventory has the position with correct cost
        let inv = engine.inventory(&"Assets:Abc".into()).unwrap();
        let pos = inv.positions().next().unwrap();
        assert!(pos.cost.is_some(), "Position should have cost");
        let cost = pos.cost.as_ref().unwrap();
        assert_eq!(cost.currency.as_ref(), "USD", "Cost currency should be USD");
        assert_eq!(cost.number, dec!(1), "Cost number should be 1");

        // Now sell with explicit cost currency - should match the lot
        // 2026-01-02 * "Sale"
        //   Assets:Abc  -1 ABC {1 USD}
        //   Expenses:Abc
        let sell = Transaction::new(date(2026, 1, 2), "Sale")
            .with_synthesized_posting(
                Posting::new("Assets:Abc", Amount::new(dec!(-1), "ABC")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(1) })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::auto("Expenses:Abc"));

        // This should succeed - the lot with {1 USD} should be found
        let booked_sell = engine.book(&sell).unwrap();

        // Check that the lot was matched
        assert!(
            !booked_sell.booked_indices.is_empty(),
            "Sale should match the lot created in opening"
        );
    }

    #[test]
    fn test_multi_posting_crosses_lot_boundary() {
        // Regression test: Multiple postings in the same transaction reducing
        // the same commodity should correctly track inventory state across postings.
        // Previously, each posting would see the original inventory instead of
        // the updated state after processing previous postings.

        let mut engine = BookingEngine::new();

        // Create two lots of ADA with different costs
        // Lot 1: 100 ADA at $0.50 (2021-01-01)
        let buy1 = Transaction::new(date(2021, 1, 1), "Buy lot 1")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(100), "ADA")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(0.50) })
                        .with_currency("USD")
                        .with_date(date(2021, 1, 1)),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-50), "USD")));
        engine.apply(&buy1).expect("fixture fits in Decimal");

        // Lot 2: 100 ADA at $0.52 (2022-05-19)
        let buy2 = Transaction::new(date(2022, 5, 19), "Buy lot 2")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(100), "ADA")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(0.52) })
                        .with_currency("USD")
                        .with_date(date(2022, 5, 19)),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-52), "USD")));
        engine.apply(&buy2).expect("fixture fits in Decimal");

        // Verify initial inventory: 200 ADA total
        let inv = engine.inventory(&"Assets:Crypto".into()).unwrap();
        assert_eq!(inv.units("ADA"), dec!(200));

        // Consume half of lot 1 first
        let sell1 = Transaction::new(date(2022, 5, 20), "Sell 50 ADA")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(-50), "ADA"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(25), "USD")));
        let booked1 = engine.book(&sell1).unwrap();
        engine
            .apply(&booked1.transaction)
            .expect("fixture fits in Decimal");

        // Verify: 150 ADA remaining (50 in lot 1, 100 in lot 2)
        let inv = engine.inventory(&"Assets:Crypto".into()).unwrap();
        assert_eq!(inv.units("ADA"), dec!(150));

        // Now the critical test: TWO postings in the same transaction
        // that together cross the lot boundary.
        // - Posting 1: -75 ADA {} → takes 50 from lot 1 + 25 from lot 2
        // - Posting 2: -5 ADA {} → should take from lot 2 (continuing)
        let sell2 = Transaction::new(date(2022, 5, 22), "Sell 80 ADA (multi-posting)")
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(-75), "ADA"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(
                Posting::new("Assets:Crypto", Amount::new(dec!(-5), "ADA"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(42), "USD")));

        // This should succeed - the bug was that the second posting would fail
        // with "No matching lot" because it was trying to match against lot 1
        // which was already exhausted by the first posting.
        let booked2 = engine.book(&sell2);
        assert!(
            booked2.is_ok(),
            "Multi-posting transaction should succeed: {:?}",
            booked2.err()
        );

        // Apply and verify final inventory: 70 ADA remaining (all in lot 2)
        engine
            .apply(&booked2.unwrap().transaction)
            .expect("fixture fits in Decimal");
        let inv = engine.inventory(&"Assets:Crypto".into()).unwrap();
        assert_eq!(
            inv.units("ADA"),
            dec!(70),
            "Should have 70 ADA remaining in lot 2"
        );
    }

    #[test]
    fn test_book_no_cost_specs_fast_path() {
        // Test that the fast path for transactions without cost specs
        // returns correct empty gains and booked_indices.
        let engine = BookingEngine::new();

        // Simple expense transaction with no cost specs
        let txn = Transaction::new(date(2024, 1, 15), "Groceries")
            .with_synthesized_posting(Posting::new("Expenses:Food", Amount::new(dec!(50), "USD")))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-50), "USD")));

        let result = engine.book(&txn).unwrap();

        // Fast path should return empty gains and booked_indices
        assert!(result.gains.is_empty(), "Should have no capital gains");
        assert!(
            result.booked_indices.is_empty(),
            "Should have no booked indices"
        );

        // Transaction should be unchanged
        assert_eq!(result.transaction.postings.len(), 2);
        assert_eq!(
            result.transaction.postings[0].units,
            Some(IncompleteAmount::Complete(Amount::new(dec!(50), "USD")))
        );
    }

    /// Regression test for #748.
    ///
    /// The pta-standards `reduction-exceeds-inventory` conformance test
    /// asserts on `error_contains: ["not enough"]`. PR #745 made the booking
    /// layer propagate `InsufficientUnits` directly to the user instead of
    /// letting the validator's "Not enough units in ..." message win, which
    /// dropped the "not enough" phrasing. This test pins the user-facing
    /// Display string so the conformance assertion (and any downstream user
    /// tooling that greps the message) cannot regress silently again.
    ///
    /// After #750, the canonical Display lives on
    /// [`rustledger_core::AccountedBookingError`] and `BookingError::Inventory`
    /// delegates to it transparently — so this test exercises the same path
    /// the validator and `cmd/check.rs` use.

    // =========================================================================
    // Issue #875's ledger, decided as beancount decides it
    //
    // Buy at a cost, sell without a cost spec (leaving a simple negative
    // position), then buy at a cost again. bean-check 3.2.3 refuses the third
    // transaction (`No position matches`): its `is_reduced_by` sees the
    // opposite-sign simple position, so the purchase is a reduction that
    // matches no lot. #875 made it an augmentation; the maintainer chose
    // beancount's answer (question 3 of the semantic differential, #3071).
    // =========================================================================

    #[test]
    fn test_purchase_at_cost_after_sell_without_cost_spec_is_refused() {
        let mut engine = BookingEngine::new();
        let buy1 = Transaction::new(date(2024, 1, 10), "Buy 100 HOOG")
            .with_synthesized_posting(
                Posting::new("Assets:Stocks", Amount::new(dec!(100), "HOOG")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(1.50) })
                        .with_currency("EUR"),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(dec!(-150), "EUR")));
        engine.apply(&buy1).expect("fixture fits in Decimal");
        let sell = Transaction::new(date(2024, 1, 15), "Sell 25 HOOG without cost spec")
            .with_synthesized_posting(
                Posting::new("Assets:Stocks", Amount::new(dec!(-25), "HOOG"))
                    .with_price(PriceAnnotation::unit(Amount::new(dec!(1.60), "EUR"))),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(dec!(40), "EUR")));
        engine.apply(&sell).expect("fixture fits in Decimal");
        let buy2 = Transaction::new(date(2024, 1, 20), "Buy 50 more HOOG")
            .with_synthesized_posting(
                Posting::new("Assets:Stocks", Amount::new(dec!(50), "HOOG")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(1.70) })
                        .with_currency("EUR"),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(dec!(-85), "EUR")));
        assert!(
            engine.book(&buy2).is_err(),
            "a purchase at a cost against an opposite uncosted position is a reduction \
             that matches no lot, as in beancount"
        );
    }

    #[test]
    fn test_insufficient_units_display_contains_not_enough() {
        let err = BookingError::Inventory(
            rustledger_core::BookingError::InsufficientUnits {
                currency: "AAPL".into(),
                requested: dec!(15),
                available: dec!(10),
            }
            .with_account("Assets:Stock".into()),
        );
        let rendered = format!("{err}");
        assert!(
            rendered.contains("not enough"),
            "InsufficientUnits Display must contain 'not enough' for beancount \
             compatibility (#748). Got: {rendered}"
        );
        assert!(
            rendered.contains("Assets:Stock"),
            "InsufficientUnits Display must include the account name. Got: {rendered}"
        );
        assert!(
            rendered.contains("15") && rendered.contains("10"),
            "InsufficientUnits Display must include requested and available amounts. Got: {rendered}"
        );
    }

    /// Helper: does any posting still have an unfilled (elided) amount?
    fn has_elided_posting(txn: &Transaction) -> bool {
        txn.postings.iter().any(|p| p.units.is_none())
    }

    /// #2386: `for_ledger` takes the ledger's default for accounts with no
    /// declared method and each `open`'s own method for its account. The
    /// default is the point: `new()` would give FIFO, and realizing a
    /// NONE-booked ledger with it fails.
    #[test]
    fn for_ledger_uses_the_ledger_default_and_each_opens_method() {
        let opens = [
            Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Assets:Plain")),
            Directive::Open(
                rustledger_core::Open::new(date(2024, 1, 1), "Assets:Fifo").with_booking("FIFO"),
            ),
        ];
        let engine = BookingEngine::for_ledger(BookingMethod::None, opens.iter());
        assert_eq!(
            engine.method_for(&"Assets:Plain".into()),
            BookingMethod::None
        );
        assert_eq!(
            engine.method_for(&"Assets:Fifo".into()),
            BookingMethod::Fifo
        );
        assert_eq!(
            engine.method_for(&"Assets:Unopened".into()),
            BookingMethod::None
        );
    }

    #[test]
    fn book_interpolates_elided_posting_and_preserves_order() {
        use rustledger_core::Open;

        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Lunch")
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Food",
                        Amount::new(dec!(50.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::auto("Assets:Cash")),
            ),
        ];

        let result = book(&directives, BookingMethod::Strict);
        assert!(result.failed.is_empty(), "nothing should fail to book");
        assert_eq!(result.booked.len(), 3, "all directives preserved");

        // Order preserved: the two Opens come first, unchanged.
        assert_eq!(result.booked[0], directives[0]);
        assert_eq!(result.booked[1], directives[1]);

        // The transaction's elided posting got filled in.
        let Directive::Transaction(booked_txn) = &result.booked[2] else {
            panic!("third directive should still be a transaction");
        };
        assert!(
            !has_elided_posting(booked_txn),
            "the auto posting should have been interpolated"
        );
    }

    #[test]
    fn book_is_deterministic() {
        use rustledger_core::Open;

        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Stock")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Buy")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL"))
                            .with_price(PriceAnnotation::unit(Amount::new(dec!(150.00), "USD"))),
                    )
                    .with_synthesized_posting(Posting::auto("Assets:Cash")),
            ),
        ];

        let first = book(&directives, BookingMethod::Strict);
        let second = book(&directives, BookingMethod::Strict);
        assert_eq!(
            first.booked, second.booked,
            "booking the same ledger twice must produce identical output"
        );
    }

    #[test]
    fn book_partitions_failed_transaction() {
        use rustledger_core::Open;

        // Buy a lot at $150, then sell against a cost basis ($200) that
        // matches no existing lot. Under Strict this is a no-matching-lot
        // error, so the sell is partitioned into `failed`.
        let buy_cost = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::PerUnit {
                value: dec!(150.00),
            })
            .with_currency("USD");
        let sell_cost = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::PerUnit {
                value: dec!(200.00),
            })
            .with_currency("USD");

        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Stock")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 10), "Buy")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL"))
                            .with_cost(buy_cost),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-1500.00), "USD"),
                    )),
            ),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Sell at phantom cost basis")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL"))
                            .with_cost(sell_cost),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(1000.00), "USD"),
                    )),
            ),
        ];

        let result = book(&directives, BookingMethod::Strict);
        assert_eq!(result.failed.len(), 1, "the mismatched sell should fail");
        // The two Opens and the successful buy survive; the sell is dropped.
        assert_eq!(result.booked.len(), 3, "Opens + buy remain in booked");
        assert!(
            !result.booked.iter().any(|d| matches!(
                d,
                Directive::Transaction(t) if t.narration.as_ref() == "Sell at phantom cost basis"
            )),
            "failed sell must not appear in booked"
        );
    }

    /// The snapshot is skipped for ordinary transactions and kept whenever
    /// overflow cannot be ruled out (#1897).
    ///
    /// Both directions matter. Skipping when overflow IS possible is silent
    /// corruption; keeping it always is the 2.4x heap churn this guard exists
    /// to remove. The third case is the one a naive guard gets wrong: the
    /// posting is tiny, but the account it lands in already sits at the
    /// ceiling, so the add still overflows.
    /// Two reducing postings on the SAME account in one transaction: the
    /// second must see what the first took.
    ///
    /// This is the case the working-copy clone exists for, and the only one
    /// that still gets a copy — everything else previews against the live
    /// inventory without copying. If the "does this account need a working
    /// copy" gate ever drifts toward cloning less, both postings would match
    /// against the full 10-unit lot and a 6+6 oversell would book cleanly.
    ///
    /// 10 AAPL held; sell 6 and 6 in one transaction. The second reduction
    /// must fail on insufficient units.
    #[test]
    fn two_reducing_postings_on_one_account_see_each_other() {
        let mut engine = BookingEngine::new();

        let buy = Transaction::new(date(2024, 1, 1), "buy 10")
            .with_synthesized_posting(
                Posting::new("Assets:Stocks", Amount::new(dec!(10), "AAPL")).with_cost(
                    CostSpec::empty()
                        .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(100) })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(dec!(-1000), "USD")));
        engine.apply(&buy).expect("buy applies");

        let oversell = Transaction::new(date(2024, 1, 2), "sell 6 then 6")
            .with_synthesized_posting(
                Posting::new("Assets:Stocks", Amount::new(dec!(-6), "AAPL"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(
                Posting::new("Assets:Stocks", Amount::new(dec!(-6), "AAPL"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(dec!(1200), "USD")));

        let result = engine.book(&oversell);
        assert!(
            result.is_err(),
            "6 + 6 against a 10-unit lot must fail: the second posting has to \
             see the first one's reduction. Got {result:?}",
        );

        // And the control: 6 + 4 exactly drains the lot and must succeed.
        let mut engine = BookingEngine::new();
        engine.apply(&buy).expect("buy applies");
        let exact = Transaction::new(date(2024, 1, 2), "sell 6 then 4")
            .with_synthesized_posting(
                Posting::new("Assets:Stocks", Amount::new(dec!(-6), "AAPL"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(
                Posting::new("Assets:Stocks", Amount::new(dec!(-4), "AAPL"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(dec!(1000), "USD")));
        assert!(
            engine.book(&exact).is_ok(),
            "6 + 4 exactly drains the lot and must book",
        );
    }

    /// `book_with_live` (the pipeline's path: the live inventory under a
    /// scratch session) books exactly what `book` (a copy) books, success or
    /// failure, and leaves the engine's inventory as it found it, under STRICT
    /// sales that name one posting per lot and under FIFO.
    #[test]
    fn test_book_with_live_matches_the_copying_path() {
        let per_unit = |cost: Decimal, day: u32| {
            CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnit { value: cost })
                .with_currency("USD")
                .with_date(date(2024, 1, day))
        };
        for method in [BookingMethod::Strict, BookingMethod::Fifo] {
            let mut engine = BookingEngine::with_method(method);
            for (day, cost) in [
                (1, dec!(100)),
                (2, dec!(110)),
                (3, dec!(120)),
                (4, dec!(130)),
            ] {
                let buy = Transaction::new(date(2024, 1, day), "buy")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stocks", Amount::new(dec!(10), "AAPL")).with_cost(
                            CostSpec::empty()
                                .with_number(rustledger_core::CostNumber::PerUnit { value: cost })
                                .with_currency("USD"),
                        ),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(-cost * dec!(10), "USD"),
                    ));
                engine.apply(&buy).expect("buy applies");
            }
            let sell = |postings: &[(Decimal, Decimal, u32)]| {
                let mut txn = Transaction::new(date(2024, 2, 1), "sell");
                for &(units, cost, day) in postings {
                    txn = txn.with_synthesized_posting(
                        Posting::new("Assets:Stocks", Amount::new(-units, "AAPL"))
                            .with_cost(per_unit(cost, day)),
                    );
                }
                txn.with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(dec!(1), "USD"),
                ))
                .with_synthesized_posting(Posting::auto("Income:Gains"))
            };
            let cases = [
                // Drains one lot and part of the next.
                sell(&[(dec!(10), dec!(100), 1), (dec!(4), dec!(110), 2)]),
                // Three lots, the last partly.
                sell(&[
                    (dec!(10), dec!(110), 2),
                    (dec!(10), dec!(120), 3),
                    (dec!(1), dec!(130), 4),
                ]),
                // The second posting oversells the lot the first drained.
                sell(&[(dec!(10), dec!(100), 1), (dec!(1), dec!(100), 1)]),
                // The third posting names no lot.
                sell(&[
                    (dec!(5), dec!(100), 1),
                    (dec!(5), dec!(110), 2),
                    (dec!(1), dec!(999), 9),
                ]),
            ];
            let account: rustledger_core::Account = "Assets:Stocks".into();
            let mut failed = 0;
            for txn in &cases {
                let before = format!("{:?}", engine.inventory(&account));
                let copied = engine.book(txn);
                let live = engine.book_with_live(txn, &crate::interpolate::ElidedCosts::default());
                failed += usize::from(live.is_err());
                assert_eq!(
                    format!("{copied:?}"),
                    format!("{live:?}"),
                    "{method:?}: {txn:?}"
                );
                assert_eq!(
                    format!("{:?}", engine.inventory(&account)),
                    before,
                    "{method:?}: the live inventory changed: {txn:?}",
                );
            }
            assert_eq!(failed, 2, "{method:?}: the two bad sales must fail");
        }
    }

    #[test]
    fn the_snapshot_is_skipped_only_when_overflow_is_impossible() {
        let mut engine = BookingEngine::new();

        let ordinary = Transaction::new(date(2024, 1, 1), "groceries")
            .with_synthesized_posting(Posting::new(
                "Assets:Bank",
                Amount::new(dec!(-42.50), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(42.50), "USD"),
            ));
        assert!(
            !engine.overflow_is_possible(&ordinary),
            "a two-posting transaction of ordinary magnitudes must take the \
             fast path, or the guard buys nothing"
        );
        engine.apply(&ordinary).expect("applies");
        assert!(
            !engine.overflow_is_possible(&ordinary),
            "and still does once the accounts hold a balance"
        );

        // Magnitudes alone exceed the range.
        let huge = Transaction::new(date(2024, 1, 2), "huge")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(Decimal::MAX, "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(Decimal::MAX, "USD")));
        assert!(engine.overflow_is_possible(&huge));

        // The case that makes the guard non-trivial: a SMALL posting into an
        // account already parked at the ceiling.
        let park = Transaction::new(date(2024, 1, 3), "park").with_synthesized_posting(
            Posting::new("Assets:Full", Amount::new(Decimal::MAX, "USD")),
        );
        engine.apply(&park).expect("one MAX position fits");
        let small_but_doomed = Transaction::new(date(2024, 1, 4), "small")
            .with_synthesized_posting(Posting::new("Assets:Full", Amount::new(dec!(1.00), "USD")));
        assert!(
            engine.overflow_is_possible(&small_but_doomed),
            "the posting is tiny but the destination is at the ceiling — a \
             guard that looked only at the transaction would miss this"
        );
        // ...and the currency it cannot reach is unaffected.
        let other_currency = Transaction::new(date(2024, 1, 4), "eur")
            .with_synthesized_posting(Posting::new("Assets:Full", Amount::new(dec!(1.00), "EUR")));
        assert!(
            !engine.overflow_is_possible(&other_currency),
            "the ceiling is per currency; EUR has room"
        );
    }

    #[test]
    fn test_magnitude_bound_is_the_mantissa() {
        assert_eq!(magnitude_bound(dec!(-123.45)), 12_345);
        assert_eq!(magnitude_bound(dec!(7)), 7);
        assert_eq!(magnitude_bound(Decimal::ZERO), 0);
        assert_eq!(
            magnitude_bound(Decimal::MAX),
            Decimal::MAX.mantissa().unsigned_abs()
        );
    }

    /// The engine-wide bound must count every posting it applies, so an
    /// account walked up to the ceiling by many postings, none of them large
    /// alone, still reaches the per-account headroom test.
    #[test]
    fn test_overflow_is_possible_after_many_small_postings_reach_the_ceiling() {
        let mut engine = BookingEngine::new();
        // 80 x 9.9e26 = 7.92e28, just under `Decimal::MAX` (~7.9228e28).
        let step = Decimal::from_i128_with_scale(990_000_000_000_000_000_000_000_000, 0);
        let fill = Transaction::new(date(2024, 1, 1), "fill")
            .with_synthesized_posting(Posting::new("Assets:Full", Amount::new(step, "USD")));
        for _ in 0..80 {
            engine.apply(&fill).expect("still below the ceiling");
        }
        let small = Transaction::new(date(2024, 1, 2), "small")
            .with_synthesized_posting(Posting::new("Assets:Full", Amount::new(dec!(1.00), "USD")));
        assert!(
            engine.overflow_is_possible(&small),
            "the account sits at the ceiling, so a small posting into it \
             cannot be proven safe"
        );
        // An engine that has applied only ordinary magnitudes answers from
        // the bound alone.
        let mut ordinary = BookingEngine::new();
        ordinary.apply(&small).expect("applies");
        assert!(!ordinary.overflow_is_possible(&small));
    }

    /// A transaction whose `apply` overflows partway must leave the running
    /// balances exactly as it found them.
    ///
    /// The loader DROPS such a transaction (`run_booking`'s `failed_indices`),
    /// so any posting applied before the failing one is a mutation from an
    /// entry the user is told was rejected. Every later transaction then books
    /// against it — wrong lot matching and wrong balances, reported as fact.
    /// Found in review of #1863; the pad path had the identical defect.
    #[test]
    fn a_failed_apply_leaves_no_partial_mutation() {
        let mut engine = BookingEngine::new();

        // Park an account at the ceiling so the SECOND posting overflows.
        let load = Transaction::new(date(2024, 1, 5), "load")
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(Decimal::MAX, "USD")));
        engine.apply(&load).expect("one MAX position fits");

        let bad = Transaction::new(date(2024, 2, 1), "partial")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(10.00), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(Decimal::MAX, "USD")));
        engine
            .apply(&bad)
            .expect_err("the second posting overflows");

        let inventories = engine.into_inventories();
        assert!(
            !inventories.contains_key(&rustledger_core::Account::from("Assets:A")),
            "an account first seen in the failed transaction must not survive it"
        );
        assert_eq!(
            inventories
                .get(&rustledger_core::Account::from("Assets:B"))
                .expect("Assets:B predates the failed transaction")
                .units(&rustledger_core::Currency::from("USD")),
            Decimal::MAX,
            "an account that predates the failed transaction must be restored to \
             its prior value, not left doubled or cleared"
        );
    }

    /// #2554, review round 5: `add` now refuses an exact total past `MAX`
    /// near the ceiling, and `overflow_is_possible` summed the transaction
    /// with a rounding `checked_add` (`MAX + 0.3 == MAX`) and called an
    /// account with no inventory safe. So `apply` ran without its undo log,
    /// the second add failed, and the "guard is unsound" `assert!` aborted --
    /// in release too. It must be an error.
    ///
    /// The lot's total is `MAX × 1e-28`, so its per-unit cost is exactly
    /// `1e-28`. It was `1e-28`, whose per-unit (`1e-28 / MAX`, about
    /// `1.3e-57`) rounded to a zero the booker accepted; `py_div` now refuses
    /// that zero (#2652), which would stop this transaction in booking before
    /// `apply` is reached.
    #[test]
    fn apply_near_the_ceiling_fails_cleanly() {
        use rustledger_core::{Amount, CostNumber, CostSpec, IncompleteAmount};
        let date = rustledger_core::naive_date(2020, 1, 2).unwrap();
        let txn = Transaction::new(date, "t")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(Decimal::MAX, "CORP")).with_cost(
                    CostSpec::empty()
                        .with_number(CostNumber::Total {
                            value: Decimal::from_i128_with_scale(Decimal::MAX.mantissa(), 28),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Stock", Amount::new(dec!(0.3), "CORP")))
            .with_synthesized_posting(Posting::with_incomplete(
                "Assets:Cash",
                IncompleteAmount::CurrencyOnly("USD".into()),
            ))
            .with_synthesized_posting(Posting::new("Equity:Bal", Amount::new(dec!(-0.3), "CORP")));
        let mut engine = BookingEngine::new();
        let booked = engine.book_and_interpolate(&txn).expect("books");
        let r = engine.apply(&booked.transaction);
        assert!(r.is_err(), "got {r:?}");
    }

    // ===== A refused transaction after the zero-fill prune (#3196) =====

    /// `posting` at its own source span, so a restore that puts a posting
    /// back in the wrong place is told apart even from an equal one.
    fn at_span(posting: Posting, start: usize) -> rustledger_core::Spanned<Posting> {
        rustledger_core::Spanned::new(posting, rustledger_core::Span::new(start, start + 1))
    }

    /// `5e28`: two of these are past `Decimal::MAX` (about `7.9e28`).
    fn half_past_max() -> Decimal {
        Decimal::from_i128_with_scale(50_000_000_000_000_000_000_000_000_000, 0)
    }

    /// `units EUR @@ 0 USD` to `Assets:Fx`: no weight, so two of them leave a
    /// zero USD residual, while their units overflow the account's EUR
    /// inventory in `apply`.
    fn free_eur(units: Decimal) -> Posting {
        use rustledger_core::Amount;
        Posting::new("Assets:Fx", Amount::new(units, "EUR"))
            .with_price(PriceAnnotation::total(Amount::new(dec!(0), "USD")))
    }

    /// Postings, each at its own span, as one transaction.
    fn spanned_txn(postings: Vec<Posting>) -> Transaction {
        postings.into_iter().enumerate().fold(
            Transaction::new(rustledger_core::naive_date(2024, 1, 2).unwrap(), "t"),
            |t, (i, p)| t.with_posting(at_span(p, 10 * i)),
        )
    }

    /// `txn` is `written` exactly: every posting, in order, at its span.
    fn assert_as_written(txn: &Transaction, written: &Transaction) {
        assert_eq!(txn, written);
        let spans = |t: &Transaction| t.postings.iter().map(|p| p.span).collect::<Vec<_>>();
        assert_eq!(spans(txn), spans(written));
        assert_eq!(format!("{txn:?}"), format!("{written:?}"));
    }

    /// Book `written` through both entry points — `book_interpolate_apply`,
    /// and the pre-booked path whose undo record crosses threads boxed —
    /// marks off and on, asserting each refuses it and leaves it as written.
    fn assert_refused_as_written(written: &Transaction) {
        for marks in [false, true] {
            let mut engine = BookingEngine::new().with_interpolated_marks(marks);
            let mut txn = written.clone();
            let r = engine.book_interpolate_apply(&mut txn);
            assert!(r.is_err(), "the EUR sum is past Decimal::MAX: {r:?}");
            assert_as_written(&txn, written);

            let mut engine = BookingEngine::new().with_interpolated_marks(marks);
            let mut txn = written.clone();
            let pre = engine.pre_booker().pre_book(&mut txn);
            let r = engine.book_interpolate_apply_pre_booked(&mut txn, pre);
            assert!(r.is_err(), "pre-booked: {r:?}");
            assert_as_written(&txn, written);
        }
    }

    /// #3196: `apply` overflowing after interpolation pruned a zero fill
    /// handed `Rollback::restore` a shorter posting vector, which tripped its
    /// removal assertion in debug builds and, in release, wrote the saved
    /// posting over another one, so the refused transaction lost a posting.
    /// The elided posting at every position.
    #[test]
    fn test_book_interpolate_apply_refused_after_prune_restores_as_written() {
        for elided_at in 0..3 {
            let mut postings = vec![free_eur(half_past_max()), free_eur(half_past_max())];
            postings.insert(elided_at, Posting::auto("Equity:Plug"));
            assert_refused_as_written(&spanned_txn(postings));
        }
    }

    /// The same with an append beside the prune: a currency-only `USD`
    /// posting filled from the zero USD residual is pruned, while the elided
    /// posting splits across GBP and CHF, appending one. The old restore's
    /// truncate to the pre-append length cut a written posting here.
    #[test]
    fn test_book_interpolate_apply_refused_after_prune_and_append_restores_as_written() {
        use rustledger_core::{Amount, IncompleteAmount};
        let postings = |second: Decimal| {
            vec![
                Posting::with_incomplete(
                    "Assets:Usd",
                    IncompleteAmount::CurrencyOnly("USD".into()),
                ),
                free_eur(half_past_max()),
                Posting::auto("Equity:Plug"),
                Posting::new("Assets:Gbp", Amount::new(dec!(10), "GBP")),
                free_eur(second),
                Posting::new("Assets:Chf", Amount::new(dec!(20), "CHF")),
            ]
        };
        // Without the overflow it books with the USD fill pruned and the
        // plug split in two, so the refused case exercises both edits.
        let mut ok = spanned_txn(postings(-half_past_max()));
        BookingEngine::new()
            .book_interpolate_apply(&mut ok)
            .expect("books without the overflow");
        let accounts: Vec<&str> = ok.postings.iter().map(|p| p.account.as_str()).collect();
        assert_eq!(
            accounts,
            [
                "Assets:Fx",
                "Equity:Plug",
                "Assets:Gbp",
                "Assets:Fx",
                "Assets:Chf",
                "Equity:Plug"
            ]
        );

        assert_refused_as_written(&spanned_txn(postings(half_past_max())));
    }

    // ===== Interpolation marks (#2653) =====

    /// Which postings of `txn` carry the interpolation mark, as
    /// `account units`.
    fn marked(txn: &Transaction) -> Vec<String> {
        txn.postings
            .iter()
            .filter(|p| p.meta.contains_key(rustledger_core::AUTOMATIC_META))
            .map(|p| {
                assert_eq!(
                    p.meta[rustledger_core::AUTOMATIC_META],
                    rustledger_core::MetaValue::Bool(true)
                );
                format!(
                    "{} {}",
                    p.account,
                    p.amount()
                        .map_or_else(|| "?".to_string(), ToString::to_string)
                )
            })
            .collect()
    }

    fn usd(n: Decimal) -> Amount {
        Amount::new(n, "USD")
    }

    /// Book `txn` with marks on, as the loader does when plugins run.
    fn book_marked(engine: &mut BookingEngine, mut txn: Transaction) -> Transaction {
        engine.book_interpolate_apply(&mut txn).expect("books");
        txn
    }

    /// Every way beancount marks `__automatic__`: elided units, a price or
    /// cost number solved from the residual, and an elided posting split
    /// across currencies (each split marked). A written posting, and a
    /// reduction's lot matched by booking, are not interpolation.
    #[test]
    fn booking_marks_the_postings_it_interpolates() {
        let mut engine = BookingEngine::new().with_interpolated_marks(true);
        let units = Transaction::new(date(2024, 1, 2), "units")
            .with_synthesized_posting(Posting::new("Expenses:Food", usd(dec!(3.00))))
            .with_synthesized_posting(Posting::auto("Assets:Bank"));
        assert_eq!(
            marked(&book_marked(&mut engine, units)),
            ["Assets:Bank -3.00 USD"]
        );

        let price = Transaction::new(date(2024, 1, 3), "price")
            .with_synthesized_posting(
                Posting::new("Assets:Eur", Amount::new(dec!(10.00), "EUR")).with_price(
                    PriceAnnotation {
                        kind: rustledger_core::PriceKind::Unit,
                        amount: Some(IncompleteAmount::CurrencyOnly("USD".into())),
                    },
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(-12.00))));
        assert_eq!(
            marked(&book_marked(&mut engine, price)),
            ["Assets:Eur 10.00 EUR"]
        );

        let cost = Transaction::new(date(2024, 1, 4), "cost")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(3), "AAA"))
                    .with_cost(CostSpec::empty().with_currency("USD")),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(-30.00))));
        assert_eq!(
            marked(&book_marked(&mut engine, cost)),
            ["Assets:Stock 3 AAA"]
        );

        let split = Transaction::new(date(2024, 1, 5), "split")
            .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(10.00))))
            .with_synthesized_posting(Posting::new("Assets:Eur", Amount::new(dec!(5.00), "EUR")))
            .with_synthesized_posting(Posting::auto("Equity:Open"));
        assert_eq!(
            marked(&book_marked(&mut engine, split)),
            ["Equity:Open -10.00 USD", "Equity:Open -5.00 EUR"]
        );

        // The lot bought above, sold with its cash written: booking matches
        // the lot, it interpolates nothing.
        let sale = Transaction::new(date(2024, 1, 6), "sale")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-3), "AAA"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(30.00))));
        assert!(marked(&book_marked(&mut engine, sale)).is_empty());

        // Written in full: nothing to mark.
        let written = Transaction::new(date(2024, 1, 7), "written")
            .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(1.00))))
            .with_synthesized_posting(Posting::new("Equity:Open", usd(dec!(-1.00))));
        assert!(marked(&book_marked(&mut engine, written)).is_empty());
    }

    /// Which postings of `txn` booking flagged interpolated, and which number
    /// it solved ([`Posting::solved`], #3414, #3423), as `account units {KIND}`.
    fn flagged(txn: &Transaction) -> Vec<String> {
        txn.postings
            .iter()
            .filter(|p| p.is_interpolated())
            .map(|p| {
                format!(
                    "{} {} {:?}",
                    p.account,
                    p.amount()
                        .map_or_else(|| "?".to_string(), ToString::to_string),
                    p.solved
                )
            })
            .collect()
    }

    /// Booking flags the postings it interpolates whether or not it marks
    /// them for plugins: the balance check reads the flag (#3414). The same
    /// postings as the marks, in every shape.
    #[test]
    fn test_book_interpolate_apply_flags_interpolated_postings_marks_off_or_on() {
        for marks in [false, true] {
            let mut engine = BookingEngine::new().with_interpolated_marks(marks);
            let units = Transaction::new(date(2024, 1, 2), "units")
                .with_synthesized_posting(Posting::new("Expenses:Food", usd(dec!(3.00))))
                .with_synthesized_posting(Posting::auto("Assets:Bank"));
            let booked = book_marked(&mut engine, units);
            assert_eq!(
                flagged(&booked),
                ["Assets:Bank -3.00 USD {UNITS}"],
                "marks {marks}"
            );
            assert_eq!(
                marked(&booked).len(),
                usize::from(marks),
                "marks {marks}: the metadata key only when asked"
            );

            let cost = Transaction::new(date(2024, 1, 4), "cost")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(dec!(3), "AAA"))
                        .with_cost(CostSpec::empty().with_currency("USD")),
                )
                .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(-30.00))));
            assert_eq!(
                flagged(&book_marked(&mut engine, cost)),
                ["Assets:Stock 3 AAA {COST}"],
                "marks {marks}"
            );

            let split = Transaction::new(date(2024, 1, 5), "split")
                .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(10.00))))
                .with_synthesized_posting(Posting::new(
                    "Assets:Eur",
                    Amount::new(dec!(5.00), "EUR"),
                ))
                .with_synthesized_posting(Posting::auto("Equity:Open"));
            assert_eq!(
                flagged(&book_marked(&mut engine, split)),
                [
                    "Equity:Open -10.00 USD {UNITS}",
                    "Equity:Open -5.00 EUR {UNITS}"
                ],
                "marks {marks}"
            );

            let sale = Transaction::new(date(2024, 1, 6), "sale")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(dec!(-3), "AAA"))
                        .with_cost(CostSpec::empty()),
                )
                .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(30.00))));
            assert!(flagged(&book_marked(&mut engine, sale)).is_empty());

            let mut refused = Transaction::new(date(2024, 1, 7), "ambiguous")
                .with_synthesized_posting(Posting::new("Expenses:Food", usd(dec!(3.00))))
                .with_synthesized_posting(Posting::auto("Assets:Bank"))
                .with_synthesized_posting(Posting::auto("Assets:Cash"));
            assert!(engine.book_interpolate_apply(&mut refused).is_err());
            assert!(flagged(&refused).is_empty(), "marks {marks}");
        }
    }

    /// `book_and_interpolate_with_gains` copies a transaction to mark it only
    /// when plugins will read the key, yet flags the same postings as
    /// `book_interpolate_apply` with marks off or on (#3414): interpolation
    /// flags what it solves, `with_solved_units` an elided-units sale and
    /// `mark_unsolved_costs` a solved `{}`.
    #[test]
    fn test_book_and_interpolate_with_gains_flags_as_apply_marks_off_or_on() {
        let lot = || {
            CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(10) })
                .with_currency("USD")
        };
        let mut elided_sale = Posting::new("Assets:Stock", Amount::new(dec!(0), "AAA"))
            .with_cost(lot())
            .with_price(PriceAnnotation::unit(usd(dec!(15.00))));
        elided_sale.units = Some(IncompleteAmount::CurrencyOnly("AAA".into()));
        let shapes = [
            Transaction::new(date(2024, 1, 3), "units")
                .with_synthesized_posting(Posting::new("Expenses:Food", usd(dec!(3.00))))
                .with_synthesized_posting(Posting::auto("Assets:Bank")),
            Transaction::new(date(2024, 1, 3), "price")
                .with_synthesized_posting(
                    Posting::new("Assets:Eur", Amount::new(dec!(10.00), "EUR")).with_price(
                        PriceAnnotation {
                            kind: rustledger_core::PriceKind::Unit,
                            amount: Some(IncompleteAmount::CurrencyOnly("USD".into())),
                        },
                    ),
                )
                .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(-12.00)))),
            Transaction::new(date(2024, 1, 3), "cost")
                .with_synthesized_posting(
                    Posting::new("Assets:Other", Amount::new(dec!(3), "BBB"))
                        .with_cost(CostSpec::empty().with_currency("USD")),
                )
                .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(-30.00)))),
            Transaction::new(date(2024, 1, 3), "split")
                .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(10.00))))
                .with_synthesized_posting(Posting::new(
                    "Assets:Eur",
                    Amount::new(dec!(5.00), "EUR"),
                ))
                .with_synthesized_posting(Posting::auto("Equity:Open")),
            Transaction::new(date(2024, 1, 3), "elided sale")
                .with_synthesized_posting(elided_sale)
                .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(30.00))))
                .with_synthesized_posting(Posting::new("Income:Gains", usd(dec!(-10.00)))),
        ];
        for marks in [false, true] {
            let mut engine = BookingEngine::new().with_interpolated_marks(marks);
            let buy = Transaction::new(date(2024, 1, 2), "buy")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(dec!(3), "AAA")).with_cost(lot()),
                )
                .with_synthesized_posting(Posting::auto("Assets:Bank"));
            book_marked(&mut engine, buy);
            // Which number each shape solves (#3423): the price, the cost,
            // and the elided-units sale's units, each recorded as such.
            let kinds = ["{UNITS}", "{PRICE}", "{COST}", "{UNITS}", "{UNITS}"];
            for (txn, kind) in shapes.iter().zip(kinds) {
                let (result, _) = engine.book_and_interpolate_with_gains(txn).expect("books");
                let applied = flagged(&book_marked(&mut engine.clone(), txn.clone()));
                assert!(!applied.is_empty(), "{}: marks {marks}", txn.narration);
                assert!(
                    applied.iter().all(|p| p.ends_with(kind)),
                    "{}: marks {marks}: {applied:?}",
                    txn.narration
                );
                assert_eq!(
                    flagged(&result.transaction),
                    applied,
                    "{}: marks {marks}",
                    txn.narration
                );
            }
        }
    }

    /// Removing the plugins' marks keeps what they say in the flag, for a
    /// posting the plugin wire format rebuilt without it (#3414). The mark
    /// does not say which number was solved, so neither does the flag
    /// (#3423).
    #[test]
    fn test_clear_interpolated_marks_keeps_the_flag() {
        let mut txn = Transaction::new(date(2024, 1, 2), "units")
            .with_synthesized_posting(Posting::new("Expenses:Food", usd(dec!(3.00))))
            .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(-3.00))));
        txn.postings[1].meta.insert(
            rustledger_core::AUTOMATIC_META.to_string(),
            rustledger_core::MetaValue::Bool(true),
        );
        clear_interpolated_marks(&mut txn);
        assert!(marked(&txn).is_empty());
        assert_eq!(flagged(&txn), ["Assets:Bank -3.00 USD {UNRECORDED}"]);
    }

    /// A posting that kept its flag through the plugins (they passed the
    /// transaction back untouched) keeps the number booking recorded when
    /// its mark is removed (#3423).
    #[test]
    fn test_clear_interpolated_marks_keeps_a_recorded_number() {
        let mut engine = BookingEngine::new().with_interpolated_marks(true);
        let price = Transaction::new(date(2024, 1, 3), "price")
            .with_synthesized_posting(
                Posting::new("Assets:Eur", Amount::new(dec!(10.00), "EUR")).with_price(
                    PriceAnnotation {
                        kind: rustledger_core::PriceKind::Unit,
                        amount: Some(IncompleteAmount::CurrencyOnly("USD".into())),
                    },
                ),
            )
            .with_synthesized_posting(Posting::new("Assets:Bank", usd(dec!(-12.00))));
        let mut booked = book_marked(&mut engine, price);
        assert_eq!(marked(&booked), ["Assets:Eur 10.00 EUR"]);
        clear_interpolated_marks(&mut booked);
        assert!(marked(&booked).is_empty());
        assert_eq!(flagged(&booked), ["Assets:Eur 10.00 EUR {PRICE}"]);
    }

    /// Off by default: a booking engine nobody asked for marks marks nothing,
    /// so no consumer but the plugin pass ever sees one.
    #[test]
    fn booking_marks_nothing_unless_asked() {
        let mut engine = BookingEngine::new();
        let units = Transaction::new(date(2024, 1, 2), "units")
            .with_synthesized_posting(Posting::new("Expenses:Food", usd(dec!(3.00))))
            .with_synthesized_posting(Posting::auto("Assets:Bank"));
        assert!(marked(&book_marked(&mut engine, units)).is_empty());
    }

    /// A transaction booking refuses reads as written: the marks put on
    /// before booking come off again (the loader hands it back to the
    /// ledger), on both booking paths.
    #[test]
    fn a_refused_transaction_keeps_no_marks() {
        let mut engine = BookingEngine::new().with_interpolated_marks(true);
        // Two elided postings in one currency: ambiguous.
        let mut ambiguous = Transaction::new(date(2024, 1, 2), "ambiguous")
            .with_synthesized_posting(Posting::new("Expenses:Food", usd(dec!(3.00))))
            .with_synthesized_posting(Posting::auto("Assets:Bank"))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));
        let before = ambiguous.clone();
        assert!(engine.book_interpolate_apply(&mut ambiguous).is_err());
        assert_eq!(ambiguous, before);
        assert!(marked(&ambiguous).is_empty());

        // A sale of more than the lot held, its cash elided (the slow path).
        let lot = || {
            CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(10) })
                .with_currency("USD")
        };
        let mut strict = BookingEngine::with_method(rustledger_core::BookingMethod::Strict)
            .with_interpolated_marks(true);
        let buy = Transaction::new(date(2024, 1, 3), "buy")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(3), "ZZZ")).with_cost(lot()),
            )
            .with_synthesized_posting(Posting::auto("Assets:Bank"));
        book_marked(&mut strict, buy);
        let mut oversold = Transaction::new(date(2024, 1, 4), "oversold")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-5), "ZZZ")).with_cost(lot()),
            )
            .with_synthesized_posting(Posting::auto("Assets:Bank"));
        let before = oversold.clone();
        assert!(strict.book_interpolate_apply(&mut oversold).is_err());
        assert_eq!(oversold, before);
        assert!(marked(&oversold).is_empty());
    }

    /// The LSP's path, `book_and_interpolate`, marks its result the same way
    /// and leaves the transaction it was given alone.
    #[test]
    fn book_and_interpolate_marks_its_result_not_its_input() {
        let engine = BookingEngine::new().with_interpolated_marks(true);
        let txn = Transaction::new(date(2024, 1, 2), "units")
            .with_synthesized_posting(Posting::new("Expenses:Food", usd(dec!(3.00))))
            .with_synthesized_posting(Posting::auto("Assets:Bank"));
        let result = engine.book_and_interpolate(&txn).expect("books");
        assert_eq!(marked(&result.transaction), ["Assets:Bank -3.00 USD"]);
        assert!(marked(&txn).is_empty());

        let mut booked = result.transaction;
        clear_interpolated_marks(&mut booked);
        assert!(marked(&booked).is_empty());
    }

    /// A marked posting widens no tolerance, as in beancount's
    /// `infer_tolerances`, which skips `__automatic__` postings: booking's
    /// `40.0` gives USD no tolerance, the same `40.0` written gives 0.05.
    #[test]
    fn a_marked_posting_widens_no_tolerance() {
        let policy = crate::TolerancePolicy::default();
        let mut txn = Transaction::new(date(2024, 1, 5), "sale")
            .with_synthesized_posting(Posting::new("Assets:Cash", usd(dec!(40.0))))
            .with_synthesized_posting(Posting::new("Income:Gains", usd(dec!(-40))));
        let usd_tolerance = |t: &Transaction| {
            crate::transaction_tolerances(t, &policy.options())
                .get(&rustledger_core::Currency::from("USD"))
                .copied()
        };
        assert_eq!(usd_tolerance(&txn), Some(dec!(0.05)));
        txn.postings[0].meta.insert(
            rustledger_core::AUTOMATIC_META.to_string(),
            rustledger_core::MetaValue::Bool(true),
        );
        assert_eq!(usd_tolerance(&txn), None);
        // The flag booking sets in the mark's place does the same (#3414).
        txn.postings[0].meta.remove(rustledger_core::AUTOMATIC_META);
        assert_eq!(usd_tolerance(&txn), Some(dec!(0.05)));
        txn.postings[0].solved = SolvedNumbers::UNITS;
        assert_eq!(usd_tolerance(&txn), None);
    }

    // --- Recorded booking decisions (#2390) --------------------------------

    fn usd_lot(units: Decimal, cost: Decimal) -> Posting {
        Posting::new("Assets:Stock", Amount::new(units, "X")).with_cost(
            CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnit { value: cost })
                .with_currency("USD"),
        )
    }

    fn holding(lots: &[(Decimal, Decimal, NaiveDate)]) -> BookingEngine {
        let mut engine = BookingEngine::new();
        for &(units, cost, on) in lots {
            let mut buy = Transaction::new(on, "buy")
                .with_synthesized_posting(usd_lot(units, cost))
                .with_synthesized_posting(Posting::auto("Assets:Cash"));
            engine
                .book_interpolate_apply(&mut buy)
                .expect("fixture buy books");
        }
        engine
    }

    fn decisions(txn: &Transaction) -> Vec<BookingDecision> {
        txn.postings.iter().map(|p| p.booking).collect()
    }

    #[test]
    fn book_records_its_decision_on_each_posting() {
        use BookingDecision::{Augment, Reduce, Undecided};
        let engine = holding(&[
            (dec!(5), dec!(100), date(2024, 1, 1)),
            (dec!(5), dec!(110), date(2024, 1, 2)),
        ]);
        // A sale across both lots splits into one posting per lot, each a
        // reduction; the buy beside it is an augmentation; cash carries no
        // cost and no decision.
        let txn = Transaction::new(date(2024, 2, 1), "sell 7, buy 1")
            .with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(dec!(-7), "X"))
                    .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(usd_lot(dec!(1), dec!(120)))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(600), "USD")));
        let booked = engine.book(&txn).expect("books");
        assert_eq!(
            decisions(&booked.transaction),
            [Reduce, Reduce, Augment, Undecided]
        );

        // Under NONE nothing reduces.
        let mut none = BookingEngine::with_method(BookingMethod::None);
        let buy = Transaction::new(date(2024, 1, 1), "buy")
            .with_synthesized_posting(usd_lot(dec!(5), dec!(100)))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-500), "USD")));
        none.apply(&buy).expect("buy applies");
        let sale = Transaction::new(date(2024, 2, 1), "sell")
            .with_synthesized_posting(usd_lot(dec!(-2), dec!(100)))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(200), "USD")));
        let booked = none.book(&sale).expect("books");
        assert_eq!(decisions(&booked.transaction), [Augment, Undecided]);
    }

    /// A sale past the end of a lot an earlier posting of the same
    /// transaction emptied opens a short, which is an augmentation and is
    /// dated like one (#2390). The date fill asked the reduction question a
    /// second time, of the inventory before the transaction, where the lot
    /// was still there, and left the short undated. Beancount dates it.
    #[test]
    fn a_sale_past_a_lot_its_transaction_emptied_is_dated() {
        let engine = holding(&[(dec!(2), dec!(100), date(2024, 1, 2))]);
        let txn = Transaction::new(date(2024, 1, 3), "sell past")
            .with_synthesized_posting(usd_lot(dec!(-2), dec!(100)))
            .with_synthesized_posting(usd_lot(dec!(-2), dec!(100)))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(400), "USD")));
        let booked = engine.book(&txn).expect("books");
        let dates: Vec<Option<NaiveDate>> = booked
            .transaction
            .postings
            .iter()
            .take(2)
            .map(|p| p.cost.as_ref().and_then(|c| c.date))
            .collect();
        assert_eq!(
            dates,
            [Some(date(2024, 1, 2)), Some(date(2024, 1, 3))],
            "the sale takes the lot's date, the short its transaction's"
        );
        assert_eq!(
            decisions(&booked.transaction)[..2],
            [BookingDecision::Reduce, BookingDecision::Augment]
        );
    }

    /// A booked buy of 2 beside a held lot of 5, carrying `decision`. The
    /// inventory reads it as an augmentation; recording it as a reduction is
    /// the one way to see whose answer a consumer takes.
    fn buy_recorded_as(decision: BookingDecision) -> (BookingEngine, Transaction) {
        let engine = holding(&[(dec!(5), dec!(100), date(2024, 1, 1))]);
        let mut buy = usd_lot(dec!(2), dec!(100));
        if let Some(cost) = buy.cost.as_deref_mut() {
            cost.date = Some(date(2024, 2, 1));
        }
        buy.booking = decision;
        let txn = Transaction::new(date(2024, 2, 1), "buy")
            .with_synthesized_posting(buy)
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-200), "USD")));
        (engine, txn)
    }

    fn stock_lots(engine: &BookingEngine) -> Vec<Decimal> {
        let mut lots: Vec<Decimal> =
            engine
                .inventory(&"Assets:Stock".into())
                .map_or_default(|inv| {
                    inv.positions()
                        .filter(|p| !p.is_empty())
                        .map(|p| p.units.number)
                        .collect()
                });
        lots.sort();
        lots
    }

    /// `apply` takes booking's word: a posting recorded as a reduction is
    /// reduced (and here finds no lot to reduce) even where the inventory
    /// reads it as an augmentation, and one booking never decided is asked of
    /// the inventory (#2390).
    #[test]
    fn apply_realizes_the_decision_booking_recorded() {
        let (mut engine, txn) = buy_recorded_as(BookingDecision::Reduce);
        assert!(
            engine.apply(&txn).is_err(),
            "a recorded reduction is reduced"
        );
        assert_eq!(stock_lots(&engine), [dec!(5)], "and rolled back whole");

        let (mut engine, txn) = buy_recorded_as(BookingDecision::Undecided);
        engine.apply(&txn).expect("applies");
        assert_eq!(stock_lots(&engine), [dec!(2), dec!(5)]);

        let (mut engine, txn) = buy_recorded_as(BookingDecision::Augment);
        engine.apply(&txn).expect("applies");
        assert_eq!(stock_lots(&engine), [dec!(2), dec!(5)]);
    }

    /// The replay of the whole booked stream reads the decision; the
    /// filtered replay asks its own state, whatever booking recorded.
    #[test]
    fn only_the_as_booked_replay_reads_the_decision() {
        let (mut engine, txn) = buy_recorded_as(BookingDecision::Reduce);
        assert!(engine.replay_transaction_as_booked(&txn).is_err());

        let (mut engine, txn) = buy_recorded_as(BookingDecision::Reduce);
        engine.replay_transaction(&txn).expect("replays");
        assert_eq!(stock_lots(&engine), [dec!(2), dec!(5)]);
    }
}
