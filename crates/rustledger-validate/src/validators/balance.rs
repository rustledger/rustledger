//! Balance and pad validation.

// ratchet: fxhash-only — hot path; use FxHashMap/FxHashSet, not std SipHash collections (#1237).
use rustledger_booking::balance_tolerance;
use rustledger_core::{Amount, Balance, Pad, Position};

use super::helpers::require_account_open;
use crate::LedgerState;
use crate::error::{ErrorCode, ValidationError};

/// Validate a Pad directive, and apply its padding (the late stream's
/// [`crate::PadState`] plan; `index` is the pad's index in that stream).
pub fn validate_pad(
    state: &mut LedgerState,
    pad: &Pad,
    index: usize,
    location: Option<(rustledger_parser::Span, u16)>,
    errors: &mut Vec<ValidationError>,
) {
    // Check that both accounts exist. Both are checked before either fails
    // the pad, as beancount reports each (`Invalid account name` or `unknown
    // account`): stopping at an unopened target hid an invalid source name
    // (#2809).
    require_account_open(state, &pad.account, pad.date, "Pad target account", errors);
    require_account_open(
        state,
        &pad.source_account,
        pad.date,
        "Pad source account",
        errors,
    );
    // Deliberate, known divergence in COUNT (decided in #2895): each account
    // is reported once, here at the pad. bean-check reports an unknown or
    // inactive pad account a second time, against the padding transaction it
    // synthesizes, whenever the padding is non-zero; rledger adds the padding
    // to its inventories below, with no such transaction, and the second
    // error would say nothing the first does not. The error lines agree.
    // Pinned by `test_validate_pad_reports_a_closed_account` and
    // `test_validate_pad_with_an_unopened_account_still_pads`.
    //
    // A pad dated after an account's close references an inactive account,
    // as beancount reports it (`Invalid reference to inactive account`). On
    // the close date itself the account is still active: a `close` sorts
    // after the other entries of its day, as for a posting
    // (`lifecycle_errors`).
    for (account, subject) in [
        (&pad.account, "Pad target account"),
        (&pad.source_account, "Pad source account"),
    ] {
        if let Some(closed) = state.accounts.get(account).and_then(|a| a.closed)
            && pad.date > closed
        {
            errors.push(ValidationError::new(
                ErrorCode::AccountClosed,
                format!(
                    "{subject} {account} is inactive on {} (closed on {closed})",
                    pad.date
                ),
                pad.date,
            ));
        }
    }

    // The padding applies whatever the accounts' state: beancount inserts it
    // before it validates anything, so a balance after the pad is checked
    // against the padded amount, and an unopened or closed account in the
    // pad is reported above but adds no balance failure. Both halves land
    // whatever the accounts' state, as beancount's padding entry posts to
    // both.
    //
    // It applies HERE, at the pad, as beancount dates and inserts its
    // padding entry: a balance on the source account between the pad and
    // the balance it satisfies sees it. The amounts are
    // `rustledger_booking::plan_pads`', the same `process_pads` writes out
    // (`crate::PadState`).
    // Neither when the built-in `pad` plugin does not run (raw mode,
    // #3239): beancount inserts no padding and reports no unused pad then.
    let runs = state.options.builtin_plugins;
    if !runs.pads() {
        return;
    }
    // A `balance` run before the first `pad` run compares unpadded: what the
    // padding added is kept apart to take back out, only when one does.
    let tally_padding = runs.unpadded_balance_runs > 0;
    let mut applied = Vec::new();
    let LedgerState {
        pads,
        inventories,
        inventory_accounts,
        ..
    } = state;
    for padding in pads.padding_of(index) {
        let number = padding.units.number;
        let currency = &padding.units.currency;
        // A pad amount that cannot be represented is reported, not clamped:
        // padding to a clamped figure would silently satisfy the very
        // assertion being checked (#1863).
        let mut pad_into = |account, number| {
            crate::account_inventory(inventories, inventory_accounts, account)
                .add(Position::simple(Amount::new(number, currency)))
                .err()
        };
        // Add to the target account, subtract from the source. A pad is two
        // halves of one entry, so if the source half overflows the target
        // half is UNDONE; otherwise the target carries a credit with no
        // matching debit, and a later assertion on it could pass off a pad
        // that never happened. The undo restores a total that existed a
        // moment ago, so it cannot itself overflow.
        let overflow = pad_into(&padding.target, number).or_else(|| {
            pad_into(&padding.source, -number).inspect(|_| {
                drop(pad_into(&padding.target, -number));
            })
        });
        if let Some(e) = overflow {
            errors.push(
                ValidationError::new(ErrorCode::ArithmeticOverflow, e.to_string(), pad.date)
                    .with_context(format!("account: {}", padding.target)),
            );
        } else if tally_padding {
            applied.push((padding.target.clone(), currency.clone(), number));
            applied.push((padding.source.clone(), currency.clone(), -number));
        }
    }
    for (account, currency, number) in applied {
        let tally = pads.applied.entry((account, currency)).or_default();
        *tally = tally.saturating_add(number);
    }
    // Unused in the first run. Each later run finds every balance this pad
    // served already met (the first run padded it exactly), so it reports
    // the pad unused once more, as bean-check 3.2.3 does when the file
    // declares `beancount.ops.pad` in the default mode.
    let unused = u32::from(pads.is_unused(index)) + (runs.pad_runs - 1);
    for _ in 0..unused {
        pads.unused_found.push(crate::UnusedPadFound {
            date: pad.date,
            target: pad.account.clone(),
            source: pad.source_account.clone(),
            location,
        });
    }
}

/// Balance account checks — account presence (E1001) and the open's
/// currency constraint (E5002). Runs in the late phase's walk, on the
/// post-plugin stream, immediately before [`validate_balance_late`]'s
/// actual-vs-asserted comparison: a `balance` a plugin renamed is judged
/// under its new name (#2648), and one a plugin inserted (`check_drained`)
/// gets the currency check a written one gets (#2651).
pub fn validate_balance_account(
    state: &LedgerState,
    bal: &Balance,
    errors: &mut Vec<ValidationError>,
) {
    // Deliberately once, where beancount reports it twice: for a balance on
    // an account that was never opened, bean-check's balance pass
    // (`ops.balance`) reports its own "Invalid reference to unknown account"
    // beside the `Balance failed`, and its account check (`validation`)
    // reports the same reference again. This E1001 is the second one, listed
    // with the other unknown accounts (`order_findings_as_beancount` in
    // `rustledger-loader`'s `process`); the first would only repeat it.
    // docs/reference/compatibility.md, V-5.
    if !require_account_open(state, &bal.account, bal.date, "Account", errors) {
        return;
    }

    // Flag a balance asserted in a currency the account doesn't allow. Without
    // this, the only signal is a confusing "Balance failed ... got 0 EUR" (the
    // account simply holds no EUR); beancount emits a dedicated "invalid
    // currency for Balance" diagnostic. Only when the account constrains its
    // currencies (empty set = any currency allowed), matching the transaction
    // currency check — #1668.
    if let Some(account_state) = state.accounts.get(&bal.account)
        && !account_state.currencies.is_empty()
        && !account_state.currencies.contains(&bal.amount.currency)
    {
        let mut allowed: Vec<String> = account_state
            .currencies
            .iter()
            .map(std::string::ToString::to_string)
            .collect();
        allowed.sort();
        errors.push(ValidationError::new(
            ErrorCode::CurrencyNotAllowed,
            format!(
                "Invalid currency {} for Balance directive on {} (account holds {})",
                bal.amount.currency,
                bal.account,
                allowed.join(", ")
            ),
            bal.date,
        ));
    }
}

/// Duplicate balance assertions (E2006): a `balance` on the same account,
/// currency and date as an earlier one, asserting a different number.
///
/// Matches beancount's `validate_duplicate_balances`: the amounts are
/// compared, not the tolerances, and numerically (`0.0` equals `0.00`, as
/// Python's `Decimal` compares), so an identical repeat — common when an
/// importer re-emits an assertion — stays allowed. Each later assertion is
/// compared with the FIRST on its key, which beancount keeps; the walk is in
/// booking order, beancount's entry order. The assertion itself is still
/// checked by [`validate_balance_late`], as beancount checks both.
pub fn validate_balance_duplicate(
    state: &mut LedgerState,
    bal: &Balance,
    errors: &mut Vec<ValidationError>,
) {
    let key = (bal.account.clone(), bal.amount.currency.clone(), bal.date);
    match state.balance_assertions.entry(key) {
        std::collections::hash_map::Entry::Occupied(first) => {
            if *first.get() != bal.amount.number {
                errors.push(ValidationError::new(
                    ErrorCode::DuplicateBalanceAssertion,
                    "Duplicate balance assertion with different amounts",
                    bal.date,
                ));
            }
        }
        std::collections::hash_map::Entry::Vacant(slot) => {
            slot.insert(bal.amount.number);
        }
    }
}

/// Late-phase balance validation — runs after booking + plugins: what
/// beancount's `pad` and `balance` plugins report at a `balance`, as many
/// times as each runs (`ValidationOptions::builtin_plugins`, #3239).
///
/// Compares the asserted balance against the accumulated inventory state,
/// which already holds any padding (applied at its `pad`, see
/// [`validate_pad`]). A `balance` run before the first `pad` run compares
/// without it, as beancount's does.
pub fn validate_balance_late(
    state: &mut LedgerState,
    bal: &Balance,
    index: usize,
    source: Option<(rustledger_core::Span, u16)>,
    errors: &mut Vec<ValidationError>,
) {
    let runs = state.options.builtin_plugins;
    // `validate_balance_account`, called just before this, already reported
    // an account that is not open. The balance is still compared whatever
    // the account's state, as beancount compares it (it reports both the
    // account and a `Balance failed`): an unopened account's postings are in
    // its inventory (`crate::account_inventory`).
    if runs.pads() {
        // Padding a currency held at cost is reported first, whatever the
        // balance comes to: one pad group can pad it while another fails,
        // and `process_pads` reports it either way. It is the `pad`
        // plugin's, so it is reported once, however many times that runs:
        // a later run has nothing left to pad.
        check_padding_at_cost(state, bal, index, errors);

        // A pad amount for this balance that could not be computed or
        // applied is reported, not clamped, and nothing was padded;
        // comparing would only add a balance failure for the same cause
        // (#1863).
        if let Some(failure) = state.pads.failure_of(index) {
            errors.push(
                ValidationError::new(
                    ErrorCode::ArithmeticOverflow,
                    failure.message.clone(),
                    bal.date,
                )
                .with_context(format!("account: {}", bal.account)),
            );
            return;
        }
    }
    // The comparison is beancount's `balance` plugin, which raw mode does
    // not run unless the file declares it.
    if !runs.checks_balances() {
        return;
    }

    // Get inventory and check balance (no padding case).
    // In beancount, balance assertions include sub-accounts
    // e.g., balance Assets:Checking includes Assets:Checking:Sub1, etc.
    let padded = crate::sum_account_subtree(
        &state.inventories,
        &state.inventory_accounts,
        &bal.account,
        &bal.amount.currency,
    );
    // What a run before the first `pad` run sees: the padding taken back
    // out (`PadState::applied`, kept only when such a run exists).
    // Saturating: a sum past the decimal range is no reason to panic, and
    // a figure that large fails the comparison either way.
    let unpadded = padded.saturating_sub(
        state
            .pads
            .applied
            .iter()
            .filter(|((account, currency), _)| {
                *currency == bal.amount.currency
                    && rustledger_core::is_subaccount_or_equal(account, &bal.account)
            })
            .fold(rust_decimal::Decimal::ZERO, |sum, (_, number)| {
                sum.saturating_add(*number)
            }),
    );

    // Always check balance assertions, even for accounts with no transactions.
    // This matches Python beancount behavior where `balance Account 1 USD` fails
    // if the account has 0 USD (no transactions).
    let expected = bal.amount.number;

    // Determine tolerance via the shared helper so out-of-pipeline
    // consumers (LSP code lens) and the validator stay in lockstep.
    let is_explicit = bal.tolerance().is_some();
    let tolerance = balance_tolerance(
        expected,
        bal.tolerance(),
        state.options.tolerance_multiplier,
    );

    // Record the computed result so consumers can render per-assertion pass/fail
    // without re-deriving the balance (#1663). `diff` is signed (`computed −
    // asserted`); this is the validator's own `actual`, so the load/validate
    // surfaces can't diverge from the check. Once, from the last run: the
    // padded comparison when one runs.
    //
    // Recorded AFTER the tolerance is resolved so `exceeds_tolerance` comes
    // from the same comparison that raises the error below. A consumer that
    // re-derived "did this fail" from `diff` alone would be a second
    // implementation of the tolerance rule, and would disagree the moment
    // either changed (#2180).
    let recorded = if runs.padded_balance_runs > 0 {
        padded
    } else {
        unpadded
    };
    state.balance_actuals.push(crate::BalanceActual {
        source: source.map(|(span, file_id)| (file_id, span)),
        date: bal.date,
        account: bal.account.clone(),
        currency: bal.amount.currency.clone(),
        asserted: expected,
        diff: recorded - expected,
        exceeds_tolerance: (recorded - expected).abs() > tolerance,
    });

    for (actual, times) in [
        (unpadded, runs.unpadded_balance_runs),
        (padded, runs.padded_balance_runs),
    ] {
        let difference = (actual - expected).abs();
        if times == 0 || difference <= tolerance {
            continue;
        }
        // Use E2002 for explicit tolerance, E2001 for inferred
        let error_code = if is_explicit {
            ErrorCode::BalanceToleranceExceeded
        } else {
            ErrorCode::BalanceAssertionFailed
        };

        let off_by = how_far_off(actual, expected, &bal.amount.currency);
        let message = if is_explicit {
            format!(
                "Balance exceeds explicit tolerance for {}: expected {} {} ~ {}, got {} {} ({off_by})",
                bal.account, expected, bal.amount.currency, tolerance, actual, bal.amount.currency,
            )
        } else {
            format!(
                "Balance failed for {}: expected {} {}, got {} {} ({off_by})",
                bal.account, expected, bal.amount.currency, actual, bal.amount.currency
            )
        };

        let error = ValidationError::new(error_code, message, bal.date)
            .with_context(format!("difference: {difference}, tolerance: {tolerance}"));
        for _ in 1..times {
            errors.push(error.clone());
        }
        errors.push(error);
    }
}

/// How far a failed balance assertion is off, as beancount's
/// `beancount.ops.balance` words it (#3497): the absolute difference between
/// what the account holds and what was asserted, then `too much` when it
/// holds more and `too little` when it holds less.
///
/// The number is the plain difference, at the larger scale of the two (as
/// Python's `Decimal` subtraction gives it: `150000.00` against `145000` is
/// `5000.00`), rendered like the expected and actual numbers of the same
/// message. Unlike beancount, the currency follows the number, as it follows
/// every other number in rledger's message.
fn how_far_off(
    actual: rust_decimal::Decimal,
    expected: rust_decimal::Decimal,
    currency: &str,
) -> String {
    let diff = actual - expected;
    let direction = if diff > rust_decimal::Decimal::ZERO {
        "too much"
    } else {
        "too little"
    };
    format!("{} {currency} {direction}", diff.abs())
}

/// Beancount's "Attempt to pad an entry with cost" (`beancount/ops/pad.py`),
/// reported at the `balance` at `index`, once per lot, as beancount reports
/// it. The padding still applies (it was added at the pad), as beancount
/// still inserts it.
///
/// The plan derives it (`rustledger_booking::PaddedAtCost`) from each pad
/// group's own running inventory, beancount's `pad_balance`, so this only
/// reports it: the one rule lives in the plan, which `process_pads` reports
/// from too.
fn check_padding_at_cost(
    state: &LedgerState,
    bal: &Balance,
    index: usize,
    errors: &mut Vec<ValidationError>,
) {
    for (target, at_cost) in state.pads.at_cost_of(index) {
        let message = at_cost.message();
        for _ in 0..at_cost.lots {
            errors.push(
                ValidationError::new(ErrorCode::PadWithCost, message.clone(), bal.date)
                    .with_context(format!("account: {target}")),
            );
        }
    }
}
