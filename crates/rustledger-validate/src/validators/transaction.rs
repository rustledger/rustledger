//! Transaction validation.

use rust_decimal::Decimal;
use rustc_hash::FxHashMap;
use rustledger_core::{Amount, BookingMethod, Inventory, NaiveDate, Posting, Transaction};

use super::helpers::push_account_not_open;
use crate::error::{ErrorCode, ValidationError};
use crate::{AccountState, LedgerState, PendingPostingError, ValidationOptions};

/// Early-phase transaction validation — runs on pre-booking directives.
///
/// Reports the structural checks that need the pre-booking shape (posting
/// count, multiple elided amounts, negative costs). Account errors on the
/// postings — presence (E1001) and the open/close dates — are judged
/// against the provisional pre-plugin table and HELD under the
/// transaction's source identity (`location`), not reported: the late
/// phase judges every posting it sees against the post-plugin accounts and
/// drops the held errors, so only a posting late never sees (booking
/// dropped it, or booking refused its transaction) is reported from here.
/// See `LedgerState::pending_posting_errors`.
///
/// Currency-constraint checking (which calls `posting.amount()`) is
/// deliberately deferred to the late phase, since elided postings have
/// `units: None` here.
///
/// It reads `state` and writes nothing to it: the judgments it holds come
/// back, with the transaction's source identity they are held under, for
/// the caller to add to `LedgerState::pending_posting_errors` in the
/// stream's order. So the early walk can run it on many transactions at
/// once (`FastPath::ParallelValidation`).
pub fn validate_transaction_early(
    state: &LedgerState,
    txn: &Transaction,
    location: Option<(rustledger_parser::Span, u16)>,
    errors: &mut Vec<ValidationError>,
) -> Option<((u16, rustledger_parser::Span), Vec<PendingPostingError>)> {
    if !validate_transaction_structure(txn, errors) {
        return None;
    }
    // Only a transaction with a real source identity can be matched up in
    // late. A synthesized one shares the `(SYNTHESIZED_FILE_ID, Span::ZERO)`
    // sentinel, one at a placeholder location (#2713) shares its
    // placeholder's id, and an unspanned caller has no identity; all hand
    // late the same list (no booking or plugins in between), so late covers
    // them.
    let (span, file_id) = location?;
    if !rustledger_core::is_source_file_id(file_id) {
        return None;
    }
    let mut held = Vec::new();
    for (i, posting) in txn.postings.iter().enumerate() {
        let mut found = Vec::new();
        match state.early_accounts.get(&posting.account) {
            Some(&(opened, closed)) => {
                lifecycle_errors(txn, posting, opened, closed, &mut found);
            }
            None => push_account_not_open(state, &posting.account, txn.date, "Account", &mut found),
        }
        // One judgment per account per transaction, as late makes.
        if !found.is_empty() && !first_posting_to_account(txn, i) {
            continue;
        }
        for mut error in found {
            error.span = Some(span);
            error.file_id = Some(file_id);
            held.push(PendingPostingError {
                posting: (posting.file_id, posting.span),
                account: posting.account.clone(),
                // Booking can drop any posting whose amount it has to
                // interpolate: fully elided, or a currency with no number.
                elided: posting.amount().is_none(),
                error,
            });
        }
    }
    (!held.is_empty()).then_some(((file_id, span), held))
}

/// Late-phase transaction validation — runs on post-booking, post-plugin
/// directives.
///
/// The authority on every posting it sees: account presence (E1001), the
/// open/close dates, and the currency constraint, against the accounts the
/// post-plugin stream opened. Then the balance residual and the inventory
/// updates (lot matching, capital gains).
///
/// `index` is the transaction's index in the late stream, by which booking's
/// record ([`rustledger_booking::BookingRecord`]) names it.
pub fn validate_transaction_late(
    state: &mut LedgerState,
    txn: &Transaction,
    index: usize,
    location: Option<(rustledger_parser::Span, u16)>,
    errors: &mut Vec<ValidationError>,
) {
    // This transaction's account errors (presence, open/close dates), each
    // with its account: listed in account order once the postings are read,
    // as beancount lists them (it checks the sorted set of accounts an entry
    // references: `Liabilities:X` then `Assets:Y` written is `Assets:Y`
    // first; #3231). Empty, and so free, on a clean transaction.
    let mut account_errors: Vec<(&str, ValidationError)> = Vec::new();
    for (i, posting) in txn.postings.iter().enumerate() {
        // Presence and the open/close dates are judged once per account per
        // transaction, as beancount does (it checks the set of accounts an
        // entry references). Booking can split one posting into several to
        // the same account (a reduction across lots, an elided posting
        // absorbing two currencies), which must not multiply the error.
        //
        // The duplicate check runs only once an error was found, so the
        // clean path pays nothing for it.
        let before = errors.len();
        let account_state = state.accounts.get(&posting.account);
        match account_state {
            Some(account_state) => validate_account_lifecycle(txn, posting, account_state, errors),
            None => push_account_not_open(state, &posting.account, txn.date, "Account", errors),
        }
        if errors.len() > before {
            if first_posting_to_account(txn, i) {
                account_errors.extend(
                    errors
                        .drain(before..)
                        .map(|e| (posting.account.as_str(), e)),
                );
            } else {
                errors.truncate(before);
            }
        }
        if let Some(account_state) = account_state {
            validate_posting_currency(state, txn, posting, account_state, errors);
        }
    }
    if !account_errors.is_empty() {
        // Stable: one account's errors keep their order.
        account_errors.sort_by(|a, b| a.0.cmp(b.0));
        errors.extend(account_errors.into_iter().map(|(_, e)| e));
    }

    // The early phase's held judgments of this transaction's postings: late
    // just judged every posting still here, so drop them — except an elided
    // posting booking removed (a zero-value interpolation), which only early
    // saw. That is the elided-zero-to-unopened-account case beancount misses
    // (#877), which rustledger reports on purpose.
    //
    // A posting is "removed" when no posting here carries its source
    // identity or its account. The account half matters when the identity
    // is gone for another reason: the Python plugin bridge does not carry
    // posting spans, so after a Python plugin no posting has its identity,
    // and a posting still naming the account was just judged above. (A
    // Python plugin that RENAMES an elided posting therefore still gets the
    // old name reported, as before #2648; a native plugin keeps the
    // posting's identity, so its renames are clean.)
    if let Some((span, file_id)) = location
        && !state.pending_posting_errors.is_empty()
        && let Some(held) = state.pending_posting_errors.remove(&(file_id, span))
    {
        for pending in held {
            if pending.elided
                && !txn
                    .postings
                    .iter()
                    .any(|p| (p.file_id, p.span) == pending.posting || p.account == pending.account)
            {
                errors.push(pending.error);
            }
        }
    }

    // A transaction beancount's grammar discards (`Assets:A  1 $ USD`, an
    // invalid token in a posting) is built nowhere there: it checks no
    // balance for it, and its postings move no inventory, so a later
    // `balance` sees the account without them. Asked only where a parse
    // error is known to be in the transaction (casc3). The loader leaves
    // such a transaction out of the ledger it loads
    // (`rustledger_parser::directives_beancount_drops`, the same rule), so
    // this catches it on the surfaces that validate a parse directly (the
    // LSP's edited buffer).
    if holds_a_parse_error(&state.options, location)
        && dropped_by_beancount(&state.options, location)
    {
        return;
    }

    // Check transaction balance, computing the tolerances only if the
    // check reads them. Skipped when booking found this very transaction's
    // residual exactly zero in every currency (`crate::BookingReuse`): the
    // check's fast tier, which would return before reporting anything.
    // Interpolation computes that sum as a by-product, the same weights in
    // the same order (`rustledger_booking::Rollback::residual_zero`); the
    // drift guards (debug builds, and verify mode) recompute it here and
    // assert agreement.
    let booked_zero = state
        .booking
        .as_ref()
        .filter(|reuse| reuse.record.residual_zero(index));
    if let Some(reuse) = booked_zero {
        if reuse.checking {
            check_booked_zero_residual(txn);
        }
    } else {
        let before = errors.len();
        validate_transaction_balance(
            txn,
            || std::borrow::Cow::Owned(calculate_tolerances(txn, &state.options)),
            errors,
        );
        if errors.len() > before && kept_under_error_recovery(&state.options, location) {
            errors.truncate(before);
        }
    }

    // Update inventories with booking validation
    update_inventories(state, txn, errors);
}

/// Whether the transaction at `location` holds an invalid token, read from
/// its source text by the parser's own rule
/// ([`rustledger_parser::transaction_holds_invalid_token`]).
///
/// Such a transaction is kept under error recovery (#2932) with what recovery
/// could read of it, so a posting's price or cost after the invalid token is
/// gone (`1 HOOL <BOM>{2 USD}` keeps `1 HOOL`). beancount's grammar never
/// builds it, so it checks no balance there; a residual here would be an
/// artifact of the recovery, not a finding about the ledger, beside the parse
/// error already reported for the token (#2954). A transaction whose block a
/// line led by a mid-file BOM breaks into is one too: beancount discards that
/// statement whole, while here it keeps the postings above the line (#2956).
/// So it is for a parse error on the transaction's own lines, and for a line
/// right after it that builds no directive (#2987), which is why the line
/// after the span is read too ([`line_at`]).
/// The balance check asks this only once it has found a residual, so a
/// ledger that balances never reads its source here. `false` without a
/// location or without the text
/// ([`crate::SourceLines::with_text`]), where the residual is reported as
/// before.
fn kept_under_error_recovery(
    options: &crate::ValidationOptions,
    location: Option<(rustledger_parser::Span, u16)>,
) -> bool {
    directive_text(options, location)
        .is_some_and(|text| rustledger_parser::transaction_holds_invalid_token(&text))
}

/// Whether a parse error starts in the directive at `location` or on the line
/// after it (where beancount's statement may fail too, #2987; see
/// [`line_at`]). `false` where the parse errors' places were not given
/// ([`crate::SourceLines::with_parse_errors`]) or there is no location.
fn holds_a_parse_error(
    options: &crate::ValidationOptions,
    location: Option<(rustledger_parser::Span, u16)>,
) -> bool {
    let (Some((span, file_id)), Some(lines)) = (location, options.source_lines.as_ref()) else {
        return false;
    };
    match lines.parse_error_in(file_id, span.start()..span.end()) {
        Some(true) => true,
        Some(false) => {
            // Only read the line after when an error starts at its start or
            // later.
            lines.parse_error_in(file_id, span.end()..usize::MAX) == Some(true) && {
                let next = line_at(lines, file_id, span.end()).len();
                lines.parse_error_in(file_id, span.end()..span.end() + next.max(1)) == Some(true)
            }
        }
        None => false,
    }
}

/// Whether beancount discards the directive at `location`, read from its
/// source text ([`rustledger_parser::beancount_drops_directive`]): it builds
/// nothing there, so it checks nothing either. Asked only once a check has
/// found something. `false` without a location or without the text.
pub fn dropped_by_beancount(
    options: &crate::ValidationOptions,
    location: Option<(rustledger_parser::Span, u16)>,
) -> bool {
    directive_text(options, location)
        .is_some_and(|text| rustledger_parser::beancount_drops_directive(&text))
}

/// The text of the directive at `location` and the line after it
/// ([`line_at`]), if the source text is at hand.
fn directive_text(
    options: &crate::ValidationOptions,
    location: Option<(rustledger_parser::Span, u16)>,
) -> Option<String> {
    let (span, file_id) = location?;
    let lines = options.source_lines.as_ref()?;
    lines
        .text(file_id, span.start()..span.end())
        .map(|mut text| {
            text.push_str(&line_at(lines, file_id, span.end()));
            text
        })
}

/// The line of file `file_id` that starts at byte `start`, with its line
/// break, or as much of it as the text gives (none at the file's end).
///
/// A directive's span runs to the next directive's start, so a line after a
/// transaction that builds no directive (`2024-02-30 open Assets:B`, a date
/// that is no calendar date) is outside the span when nothing follows it;
/// beancount's statement fails at that line all the same (#2987), so the
/// parser's rule reads it too. Read in chunks, and a character at a time
/// where a chunk would run past the file's end or split a character, since
/// [`crate::SourceLines::text`] gives no slice it cannot cut there.
fn line_at(lines: &crate::SourceLines, file_id: u16, start: usize) -> String {
    const CHUNK: usize = 64;
    let mut line = String::new();
    let mut at = start;
    loop {
        let piece = lines
            .text(file_id, at..at + CHUNK)
            .or_else(|| (1..=4).find_map(|width| lines.text(file_id, at..at + width)));
        let Some(piece) = piece else {
            return line;
        };
        if let Some(end) = piece.find('\n') {
            line.push_str(&piece[..=end]);
            return line;
        }
        at += piece.len();
        line.push_str(&piece);
    }
}

/// Whether `txn.postings[i]` is the first posting in `txn` to its account.
/// A scan of the earlier postings: transactions have a handful, and this
/// allocates nothing.
fn first_posting_to_account(txn: &Transaction, i: usize) -> bool {
    let account = &txn.postings[i].account;
    !txn.postings[..i].iter().any(|p| &p.account == account)
}

/// Whether a posting has a source location to put a diagnostic on. A
/// synthesized posting does not, and its error stays on the transaction.
fn is_located(posting: &rustledger_core::Spanned<Posting>) -> bool {
    rustledger_core::is_source_file_id(posting.file_id)
        && posting.span != rustledger_core::Span::ZERO
}

/// Validate transaction structure.
/// Returns false if validation should stop (no postings to validate).
///
/// Note: Python beancount allows transactions with zero postings (metadata-only transactions).
/// Single-posting transactions are allowed structurally but will fail balance checking.
pub fn validate_transaction_structure(
    txn: &Transaction,
    errors: &mut Vec<ValidationError>,
) -> bool {
    if txn.postings.is_empty() {
        // Python beancount allows transactions with no postings (metadata-only).
        // No error, but skip further validation since there's nothing to validate.
        return false;
    }

    // Warn about single posting (structurally valid but will fail balance check).
    // Skip if the single posting has an explicit zero-cost spec — this indicates
    // the counterpart was interpolated to zero and removed during booking,
    // matching Python beancount behavior.
    let is_zero_cost_single = txn.postings.len() == 1
        && txn.postings[0].cost.as_ref().is_some_and(|c| {
            // Either per-unit or total carrying zero counts.
            c.number.is_some_and(|cn| {
                cn.per_unit().is_some_and(|n| n.is_zero())
                    || cn.total().is_some_and(|n| n.is_zero())
            })
        });
    if txn.postings.len() == 1 && !is_zero_cost_single {
        errors.push(ValidationError::new(
            ErrorCode::SinglePosting,
            "Transaction has only one posting".to_string(),
            txn.date,
        ));
    }

    // Check for multiple missing amounts per currency (E3002).
    //
    // Interpolation solves one unknown per currency group, so two elided
    // postings are only ambiguous when they compete for the SAME residual.
    // The grouping comes from `rustledger_booking::elided_unknown_groups` --
    // the same function `interpolate` solves by -- rather than being re-derived
    // here. It cannot be eyeballed from the posting: a per-unit cost or price
    // redenominates the weight, so `HOOL {300.00 USD}` is an unknown in USD,
    // not in HOOL (#1911).
    //
    // This block previously grouped by the units currency and then summed
    // across every group, rejecting two elided postings that were in different
    // currencies entirely (#1914). The grouping was also never populated: the
    // hint used `as_amount()`, which is `None` for exactly the partial-units
    // postings the rule is about, so everything landed in one bucket.
    //
    // A fully-elided posting has no currency of its own, so it can absorb any
    // residual -- including one another unknown is already claiming. Beancount
    // refuses the combination outright ("CategorizationError"), and so do we.
    // The condition, and the posting it is reported on (beancount's: the last
    // fully-elided posting, else the first unknown of the crowded group), are
    // `rustledger_booking::ambiguous_elision`'s, which the booking surfaces
    // also ask so they do not report the same refusal again as a `BOOK`
    // "interpolation failed" (#2998).
    if let Some(ambiguity) = rustledger_booking::ambiguous_elision(txn) {
        let detail = ambiguity
            .crowded
            .iter()
            .map(|(c, n)| format!("{n} in {c}"))
            .collect::<Vec<_>>()
            .join(", ");
        let message = if detail.is_empty() {
            format!(
                "Transaction has {} postings with missing amounts; at most one is allowed \
                 when any of them has no currency to interpolate in",
                ambiguity.unknowns
            )
        } else {
            format!(
                "Transaction has multiple postings with missing amounts in the same \
                 currency ({detail}); at most one per currency is allowed"
            )
        };
        let mut error = ValidationError::new(ErrorCode::MultipleInterpolation, message, txn.date);
        // On the posting itself when it has a source location (#2998);
        // a synthesized posting leaves the error on the transaction.
        if let Some(posting) = ambiguity.located_posting(txn) {
            error = error.at_location(posting);
        }
        errors.push(error);
    }

    // Check for negative cost amounts. One error per posting, even
    // when the spec is `PerUnitFromTotal` and carries both halves: by
    // `BookedCost`'s invariant `per_unit * |units| = total`, the two
    // values share sign, so reporting both would be two errors for
    // one underlying problem. Prefer the user-written value
    // (`total` for `PerUnitFromTotal`, since that's the literal
    // `{{ total }}` the user typed and what they can fix). Fall back
    // to per-unit for raw `PerUnit` specs.
    for posting in &txn.postings {
        if let Some(cost) = &posting.cost
            && let Some(cn) = cost.number
        {
            // Read-only destructure: the `BookedCost { total: value, .. }`
            // pattern pulls the user-written `total` out for the negative
            // check, but does NOT construct a new `BookedCost`. Do not
            // copy this pattern to *build* a `BookedCost` — that would
            // bypass the consistency invariant enforced by
            // `BookedCost::new` / `try_new`.
            // Compound carries two independently-signed components; take
            // the first negative one (per-unit checked first) so the
            // diagnostic names the offending part.
            let (label, value) = match cn {
                rustledger_core::CostNumber::PerUnit { value } => ("per-unit", value),
                rustledger_core::CostNumber::Total { value }
                | rustledger_core::CostNumber::PerUnitFromTotal(rustledger_core::BookedCost {
                    total: value,
                    ..
                }) => ("total", value),
                rustledger_core::CostNumber::Compound { per_unit, total } => {
                    if per_unit < Decimal::ZERO {
                        ("per-unit", per_unit)
                    } else {
                        ("total", total)
                    }
                }
            };
            // Zero units at a cost that states a number (E4006),
            // beancount's "Amount is zero" (`booking_full.interpolate_group`).
            // Only a written zero: an elided number has no amount here (this
            // runs before booking), and beancount drops a posting whose
            // units interpolate to zero. A cost with no number (`0 HOOL {}`)
            // is skipped by the `let` above, as beancount drops that posting
            // too. On the posting, where beancount reports it.
            if let Some(units) = posting.amount()
                && units.number.is_zero()
            {
                let mut error = ValidationError::new(
                    ErrorCode::ZeroUnitsAtCost,
                    format!(
                        "Amount is zero: \"{} {}\" held at a cost in posting to {}",
                        units.number, units.currency, posting.account
                    ),
                    txn.date,
                );
                if is_located(posting) {
                    error = error.at_location(posting);
                }
                errors.push(error);
            }
            if value < Decimal::ZERO {
                let units_str = posting.amount().map_or_else(
                    || "?".to_string(),
                    |a| format!("{} {}", a.number, a.currency),
                );
                let cost_currency = cost.currency.as_ref().map_or("?", |c| c.as_str());
                let mut error = ValidationError::new(
                    ErrorCode::NegativeCost,
                    format!(
                        "Cost is negative: {label} cost ({value} {cost_currency}) for {units_str} in posting to {}",
                        posting.account
                    ),
                    txn.date,
                );
                // On the posting, as beancount reports its "Cost is
                // negative"; it was on the transaction's first line.
                if is_located(posting) {
                    error = error.at_location(posting);
                }
                errors.push(error);
            }
        }
    }

    true
}

/// Validate that an account is open at transaction time and not closed.
pub fn validate_account_lifecycle(
    txn: &Transaction,
    posting: &Posting,
    account_state: &AccountState,
    errors: &mut Vec<ValidationError>,
) {
    lifecycle_errors(
        txn,
        posting,
        account_state.opened,
        account_state.closed,
        errors,
    );
}

/// The open/close date check behind [`validate_account_lifecycle`], on bare
/// dates so the early phase's provisional table can share it.
fn lifecycle_errors(
    txn: &Transaction,
    posting: &Posting,
    opened: NaiveDate,
    closed: Option<NaiveDate>,
    errors: &mut Vec<ValidationError>,
) {
    if txn.date < opened {
        errors.push(ValidationError::new(
            ErrorCode::AccountNotOpen,
            super::helpers::not_yet_open_message("Account", &posting.account, txn.date, opened),
            txn.date,
        ));
    }

    // A posting ON the close date is allowed: beancount walks the entries in
    // booking order, where a `close` sorts after every transaction of its
    // day, so the account is still active for them. Both phases register
    // every close before walking the transactions, so the order has to be
    // expressed as the date comparison: strictly after.
    if let Some(closed) = closed
        && txn.date > closed
    {
        errors.push(ValidationError::new(
            ErrorCode::AccountClosed,
            format!(
                "Posting to inactive account {} on {} (closed on {})",
                posting.account, txn.date, closed
            ),
            txn.date,
        ));
    }
}

/// Validate currency constraints and commodity declarations for a posting.
pub fn validate_posting_currency(
    state: &LedgerState,
    txn: &Transaction,
    posting: &Posting,
    account_state: &AccountState,
    errors: &mut Vec<ValidationError>,
) {
    let Some(units) = posting.amount() else {
        return;
    };

    // Check currency constraints
    if !account_state.currencies.is_empty() && !account_state.currencies.contains(&units.currency) {
        errors.push(ValidationError::new(
            ErrorCode::CurrencyNotAllowed,
            format!(
                "Invalid currency {} not allowed in account {}",
                units.currency, posting.account
            ),
            txn.date,
        ));
    }

    // Check commodity declaration
    if state.options.require_commodities && !state.commodities.contains(&units.currency) {
        errors.push(ValidationError::new(
            ErrorCode::UndeclaredCurrency,
            format!("Currency {} not declared", units.currency),
            txn.date,
        ));
    }
}

/// Validate that the transaction balances within tolerance.
///
/// Tolerance is calculated per-currency based on:
/// 1. The quantum (precision) of amounts in postings
/// 2. Cost-based tolerance when `infer_tolerance_from_cost` is enabled:
///    each cost or price contributes
///    `min(units_quantum * tolerance_multiplier * number, 0.5)`, summed per
///    currency (see [`rustledger_booking::transaction_tolerances`])
///
/// `tolerances` is called only when they are read: only a transaction whose
/// `rust_decimal` residual is not exactly zero is compared against them, and
/// that is almost none. The validator's walk passes [`calculate_tolerances`],
/// so a balanced transaction no longer builds a tolerance map it never reads
/// (~2% of `rledger check`). The tolerances are a pure function of the
/// transaction, so when they are computed cannot change the result.
pub fn validate_transaction_balance<'t>(
    txn: &Transaction,
    tolerances: impl FnOnce() -> std::borrow::Cow<'t, FxHashMap<rustledger_core::Currency, Decimal>>,
    errors: &mut Vec<ValidationError>,
) {
    // Skip balance checking if there are any empty cost specs (e.g., `{}`).
    // Empty cost specs will have their cost filled in by lot matching during booking,
    // and if there's no matching lot, that error will be reported separately.
    // This matches Python beancount behavior where booking runs before balance checking.
    let has_empty_cost_spec = txn.postings.iter().any(|p| {
        if let Some(cost) = &p.cost {
            cost.number.is_none()
        } else {
            false
        }
    });
    if has_empty_cost_spec {
        return;
    }

    // Same rule, other cause: a posting whose units interpolation never filled
    // in. The residual of a half-filled transaction is an artifact of the
    // failure, not a fact about the user's file — reporting it sends them
    // hunting for an imbalance that would not exist once the real error is
    // fixed.
    //
    // Unreachable from `rledger check`, whose pipeline books BEFORE Late
    // validation and drops failed transactions (`run_booking`'s
    // `failed_indices`), so every posting it sees is filled. The LSP used to
    // validate transactions whose booking failed, and without this reported
    // "does not balance: residual 1e29 USD" where `check` reported that the
    // posting amount could not be computed at all (#1863). It now leaves
    // them out of Late validation as `check` does (#2510), so this guard is
    // reached only by callers that validate an unbooked ledger.
    //
    // Returning silently is right ONLY because something else has already
    // spoken: `check` reports the booking error, and the LSP surfaces it
    // directly (`ErrorCode::for_booking_failure`). One case is not covered — a
    // post-booking plugin that emits a posting with no units. Nothing in-tree
    // does, and the plugin wire format permitting it is the deeper problem,
    // but such a transaction would now pass silently where it previously drew
    // a (misleading) E3001. Fixing it properly means the caller telling this
    // validator whether booking succeeded, rather than it inferring from the
    // postings.
    if txn.postings.iter().any(|p| p.amount().is_none()) {
        return;
    }

    // Fast path: use rust_decimal first. If ALL residuals are exactly zero,
    // the transaction definitely balances — skip the expensive BigDecimal
    // calculation. We only skip on exact zero (not "within tolerance")
    // because Decimal arithmetic can lose precision during cost/price
    // multiplication, potentially under-reporting a non-zero residual.
    // An exact zero is only a zero if no product was rounded to reach it:
    // `1e-18 BTC @ 1e-11 EUR` weighs `1E-29 EUR`, which `rust_decimal` rounds
    // to `0`, so a residual of exactly zero passed a transaction bean-check
    // reports (#3460). `residual_is_zero` counts a rounded product as
    // "unknown", as it does a sum that left `rust_decimal`'s range (#1863),
    // and either falls through to the exact tier rather than skipping.
    if rustledger_booking::residual_is_zero(txn) {
        return;
    }

    // Slow path: the residual as beancount computes it, in Python's
    // 28-significant-digit arithmetic with no exponent floor and in posting
    // order (`rustledger_booking::calculate_residual_beancount_with_allowance`,
    // the same residual booking's underflow refusal reads). It keeps what a
    // `Decimal` cannot hold (a `1E-29` residual, #3460; an over-precise one
    // among written amounts, #1240) and loses what Python loses: `1000 USD`,
    // a `1E-29 USD` product, `-1000 USD` balances there, because `1000 +
    // 1E-29` is `1000.000000000000000000000000`, and bean-check 3.2.3 passes
    // it. The exact residual reported that `1E-29`.
    //
    // The verdict is made here, so this is where a number booking solved is
    // judged by its own rounding (#3421): each currency's tolerance is
    // widened by half a unit in the last place of every solved number that
    // weighs in it, times its weight factor
    // (`rustledger_booking::calculate_residual_precise_with_allowance`).
    // Written numbers add nothing, so an over-precise imbalance among them
    // (#1240) is reported as before.
    //
    // Python's arithmetic rounds a product of a solved number too, by up to
    // half a unit in the product's 28th significant digit, which its own
    // half ulp need not cover: `LOT {124751 USD}` solved against `5335977
    // USD` and `-8443008 USD` books `24.90586047406433615762599097 LOT`, as
    // beancount does, whose product rounds to a `-1E-21 USD` residual
    // (bean-check 3.2.3 reports it). A number booking solved is not to draw
    // an `E3001` (#3421, B-20), so a currency a solved number weighs in
    // is reported only when its exact residual is outside the allowance
    // too: a correctly rounded solved number passes as it always did. One
    // that is not is reported, with beancount's residual.
    //
    // Only reached off a non-zero (or rounded) fast-tier residual, so a
    // balanced transaction pays nothing for it, and the booking-reuse skip
    // in `validate_transaction_late` (a zero residual) is a pass either way.
    let rustledger_booking::PreciseResidual {
        residuals,
        allowances,
    } = rustledger_booking::calculate_residual_beancount_with_allowance(txn);
    let tolerances = tolerances();
    // The exact residual, for a currency a solved number weighs in whose
    // beancount residual is outside the allowance; computed at most once.
    let mut exact: Option<FxHashMap<rustledger_core::Currency, bigdecimal::BigDecimal>> = None;

    for (currency, residual) in &residuals {
        // Get the tolerance for this currency, defaulting to 0 (exact balance).
        // Python beancount uses 0 as default when no posting contributes decimal
        // precision for a currency (all integer amounts → exact balance required).
        let tolerance: bigdecimal::BigDecimal = tolerances
            .get(currency)
            .map(|d| {
                use std::str::FromStr;
                bigdecimal::BigDecimal::from_str(&d.to_string()).unwrap_or_default()
            })
            .unwrap_or_default();
        let allowed = match allowances.get(currency) {
            Some(allowance) => tolerance + allowance,
            None => tolerance,
        };

        if residual.abs() <= allowed {
            continue;
        }
        if allowances.contains_key(currency) {
            let exact =
                exact.get_or_insert_with(|| rustledger_booking::calculate_residual_precise(txn));
            if exact
                .get(currency)
                .is_some_and(|exact| exact.abs() <= allowed)
            {
                continue;
            }
        }
        errors.push(ValidationError::new(
            ErrorCode::TransactionUnbalanced,
            format!("Transaction does not balance: residual {residual} {currency}"),
            txn.date,
        ));
    }
}
/// Calculate per-currency balance tolerances for a transaction.
///
/// Thin wrapper over the canonical
/// [`rustledger_booking::transaction_tolerances`], wiring in the
/// ledger-driven knobs from [`ValidationOptions`]. The semantics live in
/// `rustledger-booking` so every consumer (validator, embedders) shares one
/// implementation.
#[must_use]
pub fn calculate_tolerances(
    txn: &Transaction,
    options: &ValidationOptions,
) -> FxHashMap<rustledger_core::Currency, Decimal> {
    rustledger_booking::transaction_tolerances(
        txn,
        &rustledger_booking::ToleranceOptions {
            multiplier: options.tolerance_multiplier,
            infer_from_cost: options.infer_tolerance_from_cost,
            defaults: &options.inferred_tolerance_default,
        },
    )
}

/// Update inventories with booking validation for each posting.
///
/// Reductions are applied in textual order and augmentations after all of
/// them, the same walk as `BookingEngine::apply` (#2368). Booking classifies
/// each posting against the inventory as it stood before the transaction,
/// threaded with earlier REDUCTIONS only, so an augmentation earlier in the
/// transaction never turns a later posting into a reduction. Adding it first
/// would make `+10 X {100}` then `-20 X {100}` reduce 20 from 10 and fail,
/// where booking (and beancount) open a short of 10. The walk in
/// `BookingEngine::apply` documents the reasoning; change one and change the
/// other. Which of the two each posting is comes from booking's recorded
/// decision ([`rustledger_core::Posting::reduces`], #2390).
///
/// With booking's record (`crate::BookingReuse`) only the accounts whose
/// inventory the walk reads are replayed (`crate::TrackedAccounts`): booking's
/// engine made these same calls for every other account, in this order, and
/// refused every transaction one of them failed for, so here they could
/// report nothing. Debug builds replay those too, into a shadow, and assert
/// that they report nothing. Per-account inventories are independent (a
/// posting reads and writes only its own account's), so leaving some out
/// changes nothing in the others.
pub fn update_inventories(
    state: &mut LedgerState,
    txn: &Transaction,
    errors: &mut Vec<ValidationError>,
) {
    let LedgerState {
        accounts,
        inventories,
        inventory_accounts,
        options,
        booking,
        ..
    } = state;
    let default_method = options.default_booking_method;
    let Some(reuse) = booking else {
        apply_postings(
            inventories,
            inventory_accounts,
            accounts,
            default_method,
            txn,
            errors,
            |_| true,
        );
        return;
    };
    let crate::BookingReuse {
        tracked,
        shadow,
        shadow_index,
        checking,
        ..
    } = reuse;
    if !tracked.is_empty() {
        apply_postings(
            inventories,
            inventory_accounts,
            accounts,
            default_method,
            txn,
            errors,
            |account| tracked.tracks(account),
        );
    }
    // The drift guard (debug builds, and verify mode): what was skipped,
    // replayed as it used to be, must report nothing.
    if *checking {
        check_skipped_updates(shadow, shadow_index, accounts, default_method, txn, tracked);
    }
}

/// [`update_inventories`]' drift guard: the updates late skipped on
/// booking's record (`crate::BookingReuse`), replayed on its shadow
/// inventories, report nothing. Out of line, so the walk it guards keeps its
/// shape when the guard does not run.
#[cold]
#[inline(never)]
fn check_skipped_updates(
    shadow: &mut FxHashMap<rustledger_core::Account, Inventory>,
    shadow_index: &mut std::collections::BTreeSet<rustledger_core::Account>,
    accounts: &FxHashMap<rustledger_core::Account, crate::AccountState>,
    default_method: BookingMethod,
    txn: &Transaction,
    tracked: &mut crate::TrackedAccounts,
) {
    let mut skipped_errors = Vec::new();
    apply_postings(
        shadow,
        shadow_index,
        accounts,
        default_method,
        txn,
        &mut skipped_errors,
        |account| !tracked.tracks(account),
    );
    rustledger_core::verify_assert!(
        rustledger_core::fast_paths::FastPath::ValidateBookingReuse,
        skipped_errors.is_empty(),
        "an inventory update late skipped on booking's record would have \
         reported {skipped_errors:?} (the drift guard of crate::BookingReuse): \
         the transaction of {} {:?}\n  {txn:?}",
        txn.date,
        txn.narration.as_str()
    );
}

/// [`validate_transaction_late`]'s drift guard: a transaction booking
/// recorded as balanced exactly (`rustledger_booking::Rollback::residual_zero`)
/// has every currency's fast-tier residual zero. Out of line, as above.
#[cold]
#[inline(never)]
fn check_booked_zero_residual(txn: &Transaction) {
    rustledger_core::verify_assert!(
        rustledger_core::fast_paths::FastPath::ValidateBookingReuse,
        rustledger_booking::residual_is_zero(txn),
        "booking recorded a zero residual the balance check does not find \
         (the drift guard of rustledger_booking::Rollback::residual_zero): \
         the transaction of {} {:?}\n  {txn:?}",
        txn.date,
        txn.narration.as_str()
    );
}

/// [`update_inventories`]' walk over the postings `replays` admits, against
/// the given inventories (the validator's own, or a debug shadow).
fn apply_postings(
    inventories: &mut FxHashMap<rustledger_core::Account, Inventory>,
    inventory_accounts: &mut std::collections::BTreeSet<rustledger_core::Account>,
    accounts: &FxHashMap<rustledger_core::Account, crate::AccountState>,
    default_method: BookingMethod,
    txn: &Transaction,
    errors: &mut Vec<ValidationError>,
    mut replays: impl FnMut(&rustledger_core::Account) -> bool,
) {
    let any_cost = txn.postings.iter().any(|p| p.cost.is_some());
    let mut deferred: smallvec::SmallVec<[(&Posting, &Amount); 8]> = smallvec::SmallVec::new();
    for posting in &txn.postings {
        let Some(units) = posting.amount() else {
            continue;
        };
        if !replays(&posting.account) {
            continue;
        }
        // An account with no `open` (reported as E1001) is booked under the
        // file's default method, as the booking engine books it.
        let booking_method = accounts
            .get(&posting.account)
            .map_or(default_method, |a| a.booking);
        // Every account is tracked, opened or not, as beancount sums every
        // posting: a balance or a pad on an unopened account reads it (#2896).
        let inv = crate::account_inventory(inventories, inventory_accounts, &posting.account);

        // Reduction vs augmentation — booking's decision, recorded on the
        // posting (#2390), exactly as `BookingEngine::apply` reads it. Asking
        // again of the booked posting, whose cost and date booking rewrote,
        // is how the consumers came to disagree with booking (#2368, #2384).
        // A posting booking never decided (standalone validation, or a
        // stream a plugin changed, whose decisions the loader forgets) is
        // asked of this inventory through `Inventory::is_booking_reduction`,
        // the one rule `book` asks, including the #1182 NONE gate.
        let is_reduction = posting.reduces(units, Some(inv), booking_method);

        if is_reduction {
            process_inventory_reduction(inv, posting, units, booking_method, txn, errors);
        } else if !any_cost {
            // No cost spec anywhere, so nothing can reduce and textual order
            // is `book`'s order; saves the second map lookup. Not for a
            // cost-less posting in general: `AVERAGE` pools cost-less
            // positions too, so adding one ahead of a sale moves its basis.
            add_posting(inv, posting, units, txn, errors);
        } else {
            deferred.push((posting, units));
        }
    }

    for (posting, units) in deferred {
        let inv = crate::account_inventory(inventories, inventory_accounts, &posting.account);
        add_posting(inv, posting, units, txn, errors);
    }
}

/// Add `posting` to `inv`, reporting an overflow as a validation error.
fn add_posting(
    inv: &mut Inventory,
    posting: &Posting,
    units: &Amount,
    txn: &Transaction,
    errors: &mut Vec<ValidationError>,
) {
    if let Err(e) = process_inventory_addition(inv, posting, units, txn) {
        errors.push(
            ValidationError::new(
                ErrorCode::ArithmeticOverflow,
                rustledger_core::BookingError::Overflow(e.clone())
                    .with_account(posting.account.clone())
                    .to_string(),
                txn.date,
            )
            .with_context(format!("currency: {}", e.currency)),
        );
    }
}

/// Process an inventory reduction (selling/removing units).
///
/// On pre-booked directives (the normal pipeline), every reduction posting has
/// a fully-resolved cost spec naming its lot, so `inv.reduce_booked()` is a
/// trivial exact match.
///
/// If the cost spec has no cost amount (booking failed or wasn't run), we skip
/// inventory processing entirely — booking already reported the error, and
/// re-running lot matching here would either double-report or diverge from the
/// booking engine's decisions.
pub fn process_inventory_reduction(
    inv: &mut Inventory,
    posting: &Posting,
    units: &Amount,
    booking_method: BookingMethod,
    txn: &Transaction,
    errors: &mut Vec<ValidationError>,
) {
    // Skip reductions whose cost spec has no cost amount (e.g., `{}`, `{2024-01-15}`,
    // `{"lot1"}`). These are unbooked postings where either:
    //   - Booking wasn't run (standalone validation), or
    //   - Booking failed and already reported the error (normal pipeline).
    // If booking succeeded, it would have filled in a per-unit cost
    // from the matched lot. Re-running lot matching here would
    // double-report or diverge from the booking engine's decisions.
    // This mirrors `validate_transaction_balance`, which also skips
    // balance checking when a posting has an unresolved cost.
    if let Some(cost) = &posting.cost
        && cost.number.is_none()
    {
        return;
    }

    match inv.reduce_booked(units, posting.cost.as_deref(), booking_method) {
        Ok(_) => {}
        Err(err) => {
            // On pre-booked directives, reduce() with a fully-specified cost
            // should not fail. If it does, report the error — this catches
            // bugs in the booking engine or standalone validation without booking.
            // Code from the canonical mapping (shared with the LSP); only the
            // CONTEXT string is local, since it draws on this posting.
            let code = ErrorCode::for_booking_error(&err);
            let context = match &err {
                rustledger_core::BookingError::InsufficientUnits { .. } => {
                    format!("currency: {}", units.currency)
                }
                rustledger_core::BookingError::AmbiguousMatch { .. } => {
                    "Specify cost, date, or label to disambiguate".to_string()
                }
                rustledger_core::BookingError::NoMatchingLot { .. }
                | rustledger_core::BookingError::CurrencyMismatch { .. }
                | rustledger_core::BookingError::MergeMismatch { .. }
                | rustledger_core::BookingError::MergeSpecMismatch { .. }
                | rustledger_core::BookingError::AverageSpecMismatch { .. }
                | rustledger_core::BookingError::AverageSpecDateOrLabel { .. } => {
                    format!("cost spec: {:?}", posting.cost)
                }
                rustledger_core::BookingError::Overflow(e) => {
                    format!("currency: {}", e.currency)
                }
            };
            errors.push(
                ValidationError::new(
                    code,
                    format!("{}", err.with_account(posting.account.clone())),
                    txn.date,
                )
                .with_context(context),
            );
        }
    }
}

/// Process an inventory addition (buying/adding units).
///
/// # Errors
///
/// [`rustledger_core::OverflowError`] when the account's running total leaves
/// `rust_decimal`'s range (#1863).
pub fn process_inventory_addition(
    inv: &mut Inventory,
    posting: &Posting,
    units: &Amount,
    txn: &Transaction,
) -> Result<(), rustledger_core::OverflowError> {
    let position =
        rustledger_core::Position::from_posting(units, posting.cost.as_deref(), txn.date);

    inv.add(position)
}

/// [`validate_transaction_balance`] against a map computed up front, for the
/// tests that pin its verdicts.
#[cfg(test)]
fn balance_with_map(
    txn: &Transaction,
    tolerances: &FxHashMap<rustledger_core::Currency, Decimal>,
    errors: &mut Vec<ValidationError>,
) {
    validate_transaction_balance(txn, || std::borrow::Cow::Borrowed(tolerances), errors);
}

#[cfg(test)]
mod tolerance_tests {
    //! Direct unit tests for `calculate_tolerances` (#1309 cluster 3).
    //! The semantics now live in `rustledger_booking::transaction_tolerances`;
    //! these tests exercise the full path through the `ValidationOptions`
    //! wrapper, pinning the tolerance arithmetic and the per-currency
    //! default/floor logic against drift on either side.
    use super::*;
    use rust_decimal_macros::dec;

    fn cur(s: &str) -> rustledger_core::Currency {
        rustledger_core::Currency::from(s)
    }

    fn mk_txn(postings: Vec<Posting>) -> Transaction {
        let mut t = Transaction::new(rustledger_core::naive_date(2024, 1, 1).unwrap(), "t");
        for p in postings {
            t = t.with_synthesized_posting(p);
        }
        t
    }

    #[test]
    fn decimal_quantum_reflects_scale() {
        assert_eq!(
            rustledger_booking::decimal_quantum(dec!(100.00)),
            dec!(0.01)
        ); // scale 2
        assert_eq!(
            rustledger_booking::decimal_quantum(dec!(10.436)),
            dec!(0.001)
        ); // scale 3
        assert_eq!(rustledger_booking::decimal_quantum(dec!(5)), dec!(1)); // scale 0 -> ONE
    }

    #[test]
    fn tolerance_base_is_quantum_times_multiplier_max() {
        // 10.00 USD -> 0.01 * 0.5 = 0.005; 5.000 USD -> 0.001 * 0.5 = 0.0005;
        // per-currency max = 0.005. An integer (scale-0) amount contributes
        // nothing, so CAD gets no tolerance entry at all.
        let t = calculate_tolerances(
            &mk_txn(vec![
                Posting::new("Assets:A", Amount::new(dec!(10.00), "USD")),
                Posting::new("Assets:B", Amount::new(dec!(5.000), "USD")),
                Posting::new("Assets:C", Amount::new(dec!(100), "CAD")),
            ]),
            &ValidationOptions::default(),
        );
        assert_eq!(t.get(&cur("USD")), Some(&dec!(0.005)));
        assert!(
            !t.contains_key(&cur("CAD")),
            "integer-only currency gets no tolerance"
        );
        assert_eq!(t.len(), 1);
    }

    /// An interpolated posting widens nothing and so leaves its currency to
    /// the `*` default, as beancount's `infer_tolerances` skips an
    /// `__automatic__` posting (#3414): the booked `41.662 EUR` would give
    /// EUR `0.001 x 0.4 = 0.0004`, below the `0.0005` it was rounded by.
    #[test]
    fn test_calculate_tolerances_skips_interpolated_posting() {
        let opts = ValidationOptions {
            tolerance_multiplier: dec!(0.4),
            inferred_tolerance_default: std::iter::once(("*".to_string(), dec!(0.001))).collect(),
            ..ValidationOptions::default()
        };
        let mut auto = Posting::new("Expenses:Travel", Amount::new(dec!(41.662), "EUR"));
        let txn = |auto: Posting| {
            mk_txn(vec![
                Posting::new("Assets:Cash", Amount::new(dec!(-11.11), "USD")).with_price(
                    rustledger_core::PriceAnnotation::unit(Amount::new(dec!(3.75), "EUR")),
                ),
                auto,
            ])
        };
        let written = calculate_tolerances(&txn(auto.clone()), &opts);
        assert_eq!(written.get(&cur("EUR")), Some(&dec!(0.0004)));
        auto.solved = rustledger_core::SolvedNumbers::UNITS;
        let booked = calculate_tolerances(&txn(auto), &opts);
        assert_eq!(booked.get(&cur("EUR")), Some(&dec!(0.001)));
        assert_eq!(booked.get(&cur("USD")), Some(&dec!(0.004)));
    }

    #[test]
    fn tolerance_cost_inferred_is_units_quantum_times_mult_times_cost() {
        // infer_from_cost: 10.00 STK {2.00 USD}
        //   units_quantum 0.01 * 0.5 = 0.005; * cost_per_unit 2.00 = 0.01.
        let opts = ValidationOptions {
            infer_tolerance_from_cost: true,
            ..ValidationOptions::default()
        };
        let p = Posting::new("Assets:Stock", Amount::new(dec!(10.00), "STK")).with_cost(
            rustledger_core::CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(2.00) })
                .with_currency("USD"),
        );
        let t = calculate_tolerances(&mk_txn(vec![p]), &opts);
        // USD from the cost; STK from the units-quantum base (0.01 * 0.5).
        // Assert the whole map so an unexpected/missing entry is caught.
        assert_eq!(t.get(&cur("USD")), Some(&dec!(0.01)));
        assert_eq!(t.get(&cur("STK")), Some(&dec!(0.005)));
        assert_eq!(t.len(), 2);
    }

    #[test]
    fn tolerance_price_inferred_is_units_quantum_times_mult_times_price() {
        // Price inference (still gated by `infer_tolerance_from_cost`):
        // 10.00 STK @ 3.00 USD -> USD 0.005 * 3.00 = 0.015; STK keeps its
        // 0.01 * 0.5 = 0.005 units-quantum base.
        let opts = ValidationOptions {
            infer_tolerance_from_cost: true,
            ..ValidationOptions::default()
        };
        let p = Posting::new("Assets:Stock", Amount::new(dec!(10.00), "STK")).with_price(
            rustledger_core::PriceAnnotation::unit(Amount::new(dec!(3.00), "USD")),
        );
        let t = calculate_tolerances(&mk_txn(vec![p]), &opts);
        assert_eq!(t.get(&cur("USD")), Some(&dec!(0.015)));
        assert_eq!(t.get(&cur("STK")), Some(&dec!(0.005)));
        assert_eq!(t.len(), 2);
    }

    #[test]
    fn tolerance_per_currency_default_acts_as_floor() {
        // Default 0.1 for USD exceeds the computed 0.005 -> floor wins.
        let mut opts = ValidationOptions::default();
        opts.inferred_tolerance_default
            .insert("USD".to_string(), dec!(0.1));
        let t = calculate_tolerances(
            &mk_txn(vec![Posting::new(
                "Assets:A",
                Amount::new(dec!(10.00), "USD"),
            )]),
            &opts,
        );
        assert_eq!(t.get(&cur("USD")), Some(&dec!(0.1)));
        assert_eq!(t.len(), 1, "only the USD currency should appear");
    }

    /// #2685: `*` is beancount's fallback for a currency with no tolerance,
    /// not a floor: it reaches integer-only USD but leaves cents-written USD
    /// at its inferred 0.005.
    #[test]
    fn tolerance_wildcard_default_is_the_fallback_for_currencies_without_one() {
        let mut opts = ValidationOptions::default();
        opts.inferred_tolerance_default
            .insert("*".to_string(), dec!(0.2));
        let t = calculate_tolerances(
            &mk_txn(vec![Posting::new("Assets:A", Amount::new(dec!(10), "USD"))]),
            &opts,
        );
        assert_eq!(t.get(&cur("USD")), Some(&dec!(0.2)));
        assert_eq!(t.len(), 1, "only the USD currency should appear");
        let t = calculate_tolerances(
            &mk_txn(vec![Posting::new(
                "Assets:A",
                Amount::new(dec!(10.00), "USD"),
            )]),
            &opts,
        );
        assert_eq!(t.get(&cur("USD")), Some(&dec!(0.005)));
    }

    /// #2554 pinned the `Decimal::MAX` clamp of a cost/price tolerance past
    /// the range here: 22 prices of `MAX` gave a true USD tolerance of
    /// `22 x 0.05 x MAX = 1.1 MAX`. Since #2717 each contribution is capped
    /// at beancount's `MAXIMUM_TOLERANCE`, so the tolerance is `22 x 0.5 =
    /// 11`, exactly, end to end through the balance validator, whose residual
    /// is EXACT and can itself pass `MAX`:
    /// - a residual of 11 passes, and one of 11.1 fails;
    /// - residuals of `0.5 MAX`, `MAX` and past `MAX` all fail.
    #[test]
    fn the_capped_tolerance_never_passes_an_imbalance_the_true_one_fails() {
        let max = Decimal::MAX;
        let opts = ValidationOptions {
            infer_tolerance_from_cost: true,
            ..ValidationOptions::default()
        };
        let unbalanced = |cash: &[Decimal]| {
            let mut postings: Vec<Posting> = (0..22)
                .map(|i| {
                    let units = if i % 2 == 0 { dec!(0.1) } else { dec!(-0.1) };
                    Posting::new("Assets:Stock", Amount::new(units, "CORP")).with_price(
                        rustledger_core::PriceAnnotation::unit(Amount::new(max, "USD")),
                    )
                })
                .collect();
            for &n in cash {
                postings.push(Posting::new("Assets:Cash", Amount::new(n, "USD")));
            }
            let txn = mk_txn(postings);
            let tolerances = calculate_tolerances(&txn, &opts);
            assert_eq!(
                tolerances.get(&cur("USD")),
                Some(&dec!(11)),
                "22 capped 0.5s"
            );
            let mut errors = Vec::new();
            balance_with_map(&txn, &tolerances, &mut errors);
            errors
                .iter()
                .filter(|e| e.code == ErrorCode::TransactionUnbalanced)
                .count()
        };
        let half = Decimal::from_str_exact("39614081257132168796771975167").unwrap();
        let twentieth = Decimal::from_str_exact("3961408125713216879677197517").unwrap();
        assert_eq!(unbalanced(&[dec!(11)]), 0, "within the capped sum");
        assert_eq!(unbalanced(&[dec!(11.1)]), 1, "past the capped sum");
        assert_eq!(unbalanced(&[half]), 1, "0.5 MAX");
        assert_eq!(unbalanced(&[max]), 1, "MAX");
        assert_eq!(unbalanced(&[max, twentieth]), 1, "past MAX");
    }
}

#[cfg(test)]
mod validator_comparison_tests {
    //! #1309 follow-up: kill the comparison-operator mutants in the
    //! structure / lifecycle / balance validators (the survivors in
    //! transaction.rs outside `calculate_tolerances`). Each test pins a
    //! boundary case so a `<`/`>` -> `<=`/`>=`/`==` mutation flips an
    //! observable error.
    use super::*;
    use crate::AccountState;
    use rust_decimal_macros::dec;

    fn d(y: i32, m: u32, day: u32) -> rustledger_core::NaiveDate {
        rustledger_core::naive_date(y, m, day).unwrap()
    }

    fn acct(opened: rustledger_core::NaiveDate) -> AccountState {
        AccountState {
            opened,
            closed: None,
            currencies: rustc_hash::FxHashSet::default(),
            booking: BookingMethod::default(),
        }
    }

    fn has(errs: &[ValidationError], code: ErrorCode) -> bool {
        errs.iter().any(|e| e.code == code)
    }

    // ---- validate_account_lifecycle: `txn.date < account_state.opened`

    #[test]
    fn lifecycle_posting_on_open_date_is_allowed() {
        // date == opened must NOT error. Kills `<` -> `<=` and `<` -> `==`
        // (both flag the open-date posting that the correct `<` allows).
        let a = acct(d(2024, 1, 1));
        let p = Posting::new("Assets:A", Amount::new(dec!(1), "USD"));
        let txn = Transaction::new(d(2024, 1, 1), "on open date");
        let mut errs = Vec::new();
        validate_account_lifecycle(&txn, &p, &a, &mut errs);
        assert!(
            !has(&errs, ErrorCode::AccountNotOpen),
            "a posting on the open date must be allowed: {errs:?}"
        );
    }

    #[test]
    fn lifecycle_posting_before_open_errors() {
        // date < opened must error. Kills `<` -> `==` (which would not flag
        // a strictly-before-open date).
        let a = acct(d(2024, 1, 10));
        let p = Posting::new("Assets:A", Amount::new(dec!(1), "USD"));
        let txn = Transaction::new(d(2024, 1, 1), "before open");
        let mut errs = Vec::new();
        validate_account_lifecycle(&txn, &p, &a, &mut errs);
        assert!(
            has(&errs, ErrorCode::AccountNotOpen),
            "a posting before the open date must error: {errs:?}"
        );
    }

    // ---- validate_transaction_balance: `residual.abs() > tolerance`

    fn usd_tol(t: Decimal) -> FxHashMap<rustledger_core::Currency, Decimal> {
        let mut m = FxHashMap::default();
        m.insert(rustledger_core::Currency::from("USD"), t);
        m
    }

    #[test]
    fn balance_residual_equal_to_tolerance_is_ok() {
        // residual exactly == tolerance must NOT error. Kills `>` -> `>=`.
        let txn = Transaction::new(d(2024, 1, 1), "edge")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(0.01), "USD")));
        let mut errs = Vec::new();
        balance_with_map(&txn, &usd_tol(dec!(0.01)), &mut errs);
        assert!(
            !has(&errs, ErrorCode::TransactionUnbalanced),
            "a residual exactly at tolerance must pass: {errs:?}"
        );
    }

    #[test]
    fn balance_residual_above_tolerance_errors() {
        let txn = Transaction::new(d(2024, 1, 1), "unbalanced")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(0.02), "USD")));
        let mut errs = Vec::new();
        balance_with_map(&txn, &usd_tol(dec!(0.01)), &mut errs);
        assert!(
            has(&errs, ErrorCode::TransactionUnbalanced),
            "a residual above tolerance must error: {errs:?}"
        );
    }

    /// `units EUR @ 17374 USD` beside `-3552760 USD`, the units marked
    /// solved by booking or not.
    fn eur_at_17374(units: Decimal, interpolated: bool) -> Transaction {
        let mut eur = Posting::new("Assets:Eur", Amount::new(units, "EUR")).with_price(
            rustledger_core::PriceAnnotation::unit(Amount::new(dec!(17374), "USD")),
        );
        if interpolated {
            eur.solved = rustledger_core::SolvedNumbers::UNITS;
        }
        Transaction::new(d(2024, 1, 2), "t")
            .with_synthesized_posting(eur)
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-3552760), "USD"),
            ))
    }

    fn unbalanced(txn: &Transaction) -> bool {
        let mut errs = Vec::new();
        validate_transaction_balance(
            txn,
            || std::borrow::Cow::Owned(calculate_tolerances(txn, &ValidationOptions::default())),
            &mut errs,
        );
        has(&errs, ErrorCode::TransactionUnbalanced)
    }

    /// The correctly rounded quotient booking solves (#3421) balances, and a
    /// solved number off by more than half a unit in its last place does
    /// not, however small the miss (a booking that stored it wrongly).
    ///
    /// Written by the author, the same number balances too: its weight is
    /// `3552759.99999999999999999991…`, which beancount's 28 significant
    /// digits round to `3552760`, and the residual is summed as beancount sums
    /// it, so bean-check 3.2.3 is clean. One unit in its last place higher,
    /// written, is not: bean-check 3.2.3 reports `(0.000000000000000000002
    /// USD)`.
    #[test]
    fn test_validate_transaction_balance_allows_a_solved_number_its_own_rounding() {
        let rounded = dec!(204.4871647289052607344307586);
        assert!(!unbalanced(&eur_at_17374(rounded, true)));
        assert!(!unbalanced(&eur_at_17374(rounded, false)));
        assert!(unbalanced(&eur_at_17374(
            rounded + dec!(0.0000000000000000000000001),
            false
        )));
        // One unit in the last place off: up to ~1.8e-21 USD, past the
        // allowance of ½ × 1e-25 × 17374 ≈ 8.7e-22 USD.
        let one_ulp = dec!(0.0000000000000000000000001);
        assert!(unbalanced(&eur_at_17374(rounded + one_ulp, true)));
        assert!(unbalanced(&eur_at_17374(rounded - one_ulp, true)));
        // Rounded to fewer places, the half ulp of the shorter number covers
        // what it leaves: still the correctly rounded quotient.
        assert!(!unbalanced(&eur_at_17374(
            dec!(204.48716472890526073443076),
            true
        )));
        // But not one of them off by more than half its own ulp.
        assert!(unbalanced(&eur_at_17374(
            dec!(204.48716472890526073443075),
            true
        )));
    }

    /// The validator's walk computes the tolerances only for a transaction
    /// whose residual is not exactly zero, and its verdict is the one the
    /// eagerly computed map gives.
    #[test]
    fn test_validate_transaction_balance_reads_tolerances_only_off_zero() {
        let balanced = Transaction::new(d(2024, 1, 1), "balanced")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(0.02), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(-0.02), "USD")));
        let mut errs = Vec::new();
        validate_transaction_balance(
            &balanced,
            || panic!("a zero residual must not compute tolerances"),
            &mut errs,
        );
        assert!(errs.is_empty(), "{errs:?}");

        let opts = ValidationOptions::default();
        for second in [dec!(-0.015), dec!(-0.025), dec!(-0.026), dec!(-0.03)] {
            let txn = Transaction::new(d(2024, 1, 1), "off zero")
                .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(0.02), "USD")))
                .with_synthesized_posting(Posting::new("Assets:B", Amount::new(second, "USD")));
            let mut eager = Vec::new();
            balance_with_map(&txn, &calculate_tolerances(&txn, &opts), &mut eager);
            let mut called = false;
            let mut lazy = Vec::new();
            validate_transaction_balance(
                &txn,
                || {
                    called = true;
                    std::borrow::Cow::Owned(calculate_tolerances(&txn, &opts))
                },
                &mut lazy,
            );
            assert!(called, "{second}");
            assert_eq!(format!("{eager:?}"), format!("{lazy:?}"), "{second}");
        }
    }

    // ---- validate_transaction_structure: `value < Decimal::ZERO` (cost)

    fn cost_posting(cost: Decimal) -> Posting {
        Posting::new("Assets:Stock", Amount::new(dec!(10), "STK")).with_cost(
            rustledger_core::CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnit { value: cost })
                .with_currency("USD"),
        )
    }

    #[test]
    fn structure_zero_cost_is_not_negative() {
        // A zero cost must NOT raise NegativeCost. Kills `<` -> `<=`.
        let txn = Transaction::new(d(2024, 1, 1), "zero cost")
            .with_synthesized_posting(cost_posting(dec!(0)));
        let mut errs = Vec::new();
        validate_transaction_structure(&txn, &mut errs);
        assert!(
            !has(&errs, ErrorCode::NegativeCost),
            "a zero cost is not negative: {errs:?}"
        );
    }

    #[test]
    fn structure_negative_cost_errors() {
        let txn = Transaction::new(d(2024, 1, 1), "neg cost")
            .with_synthesized_posting(cost_posting(dec!(-5)));
        let mut errs = Vec::new();
        validate_transaction_structure(&txn, &mut errs);
        assert!(
            has(&errs, ErrorCode::NegativeCost),
            "a negative cost must error: {errs:?}"
        );
    }

    /// Zero units at a cost with a number is beancount's "Amount is zero"
    /// (E4006); zero units at a cost with no number (`{}`) or at a price
    /// only are not, as in beancount (bean-check 3.2.3).
    #[test]
    fn test_validate_transaction_structure_zero_units_at_cost() {
        let at_cost = |units: Decimal, spec: rustledger_core::CostSpec| {
            Transaction::new(d(2024, 1, 1), "zero").with_synthesized_posting(
                Posting::new("Assets:Stock", Amount::new(units, "STK")).with_cost(spec),
            )
        };
        let per_unit = |v: Decimal| {
            rustledger_core::CostSpec::empty()
                .with_number(rustledger_core::CostNumber::PerUnit { value: v })
                .with_currency("USD")
        };
        for (label, txn, expected) in [
            (
                "zero units at 10 USD",
                at_cost(dec!(0), per_unit(dec!(10))),
                true,
            ),
            (
                "zero units at zero cost",
                at_cost(dec!(0), per_unit(dec!(0))),
                true,
            ),
            (
                "zero units, empty cost",
                at_cost(dec!(0), rustledger_core::CostSpec::empty()),
                false,
            ),
            (
                "ten units at 10 USD",
                at_cost(dec!(10), per_unit(dec!(10))),
                false,
            ),
            (
                "zero units at a price",
                Transaction::new(d(2024, 1, 1), "zero").with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(dec!(0), "STK")).with_price(
                        rustledger_core::PriceAnnotation::unit(Amount::new(dec!(10), "USD")),
                    ),
                ),
                false,
            ),
        ] {
            let mut errs = Vec::new();
            validate_transaction_structure(&txn, &mut errs);
            assert_eq!(
                has(&errs, ErrorCode::ZeroUnitsAtCost),
                expected,
                "{label}: {errs:?}"
            );
        }
    }
}
