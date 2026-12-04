//! `apply` must report a failed reduction, not assert in one build profile and
//! ignore it in the other (#1987).

use rustledger_booking::BookingEngine;
use rustledger_core::{Amount, BookingMethod, CostNumber, CostSpec, Decimal, Posting, Transaction};

/// A resolved per-unit cost spec, as booking would leave it.
fn spec(number: &str, cur: &str, day: u32) -> CostSpec {
    CostSpec {
        number: Some(CostNumber::PerUnit {
            value: number.parse::<Decimal>().unwrap(),
        }),
        currency: Some(cur.into()),
        date: Some(date(day)),
        label: None,
        merge: false,
    }
}

fn date(d: u32) -> rustledger_core::NaiveDate {
    rustledger_core::naive_date(2024, 1, d).unwrap()
}

fn amount(n: &str, cur: &str) -> Amount {
    Amount::new(n.parse::<Decimal>().unwrap(), cur)
}

/// An EMPTY cost spec is what an unbooked reduction looks like.
///
/// `{}` is resolved by the booking phase; a transaction that reaches `apply`
/// still carrying one is by definition unbooked. Under STRICT with two lots
/// standing, it is ambiguous — the #1987 shape.
const fn empty_spec() -> CostSpec {
    CostSpec {
        number: None,
        currency: None,
        date: None,
        label: None,
        merge: false,
    }
}

/// Seed two lots at different costs, applied normally.
fn engine_with_two_lots() -> BookingEngine {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);
    // The cash leg is derived from the lot rather than hard-coded: Copilot
    // caught both buys paying -1500.00 while the second is 10 @ 200.00. `apply`
    // does not check balance today, so nothing failed — which is exactly why an
    // internally inconsistent fixture is worth fixing before it becomes load-
    // bearing for a test that does.
    for (day, units, cost) in [(5u32, "10", "150.00"), (6, "10", "200.00")] {
        let mut buy = Posting::new("Assets:Broker", amount(units, "AAPL"));
        buy.cost = Some(Box::new(spec(cost, "USD", day)));
        let paid = -(units.parse::<Decimal>().unwrap() * cost.parse::<Decimal>().unwrap());
        let txn = Transaction::new(date(day), "buy")
            .with_synthesized_posting(buy)
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(paid, "USD")));
        engine.apply(&txn).expect("an augmentation applies");
    }
    engine
}

/// An ambiguous reduction is REPORTED, not asserted-then-ignored.
///
/// This used to be `debug_assert!` followed by `let _ = reduced`, so the two
/// build profiles disagreed about a user's ledger: debug PANICKED, release
/// dropped the reduction and over-stated the holding. This test runs in both
/// and expects the same answer from each.
#[test]
fn an_ambiguous_reduction_is_reported() {
    let mut engine = engine_with_two_lots();

    let mut sell = Posting::new("Assets:Broker", amount("-5", "AAPL"));
    sell.cost = Some(Box::new(empty_spec()));
    let txn = Transaction::new(date(10), "sell 5")
        .with_synthesized_posting(sell)
        .with_synthesized_posting(Posting::new("Assets:Cash", amount("900.00", "USD")));

    let err = engine
        .apply(&txn)
        .expect_err("an ambiguous reduction must be reported, not ignored");
    assert!(
        format!("{err}").contains("Ambiguous lot match"),
        "unexpected error: {err}"
    );
}

/// Total USD units the cash account holds, via the public iterator.
fn cash_units(engine: &BookingEngine) -> Decimal {
    engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Cash")
        .flat_map(|(_, inv)| inv.positions())
        .filter(|p| p.units.currency.as_str() == "USD")
        .map(|p| p.units.number)
        .sum()
}

/// A failing transaction leaves NO posting applied.
///
/// The cash leg comes FIRST, so it is already applied when the reduction
/// fails. Without the rollback the engine keeps half of a transaction it just
/// rejected — the non-atomic-mutation shape from #1976, reachable here only
/// because reduction failures became fatal.
#[test]
fn a_failing_transaction_is_rolled_back_whole() {
    let mut engine = engine_with_two_lots();
    let cash_before = cash_units(&engine);

    let mut sell = Posting::new("Assets:Broker", amount("-5", "AAPL"));
    sell.cost = Some(Box::new(empty_spec()));
    let txn = Transaction::new(date(10), "sell 5")
        .with_synthesized_posting(Posting::new("Assets:Cash", amount("900.00", "USD")))
        .with_synthesized_posting(sell);

    engine.apply(&txn).expect_err("must fail");

    let cash_after = cash_units(&engine);
    assert_eq!(
        cash_before, cash_after,
        "the cash leg of a rejected transaction stayed applied"
    );
}

/// A well-formed reduction still applies, and still nets against its lot.
///
/// The other half: making failures fatal must not make successes fail.
/// Without this, deleting the reduction path entirely would pass both tests
/// above.
#[test]
fn a_matching_reduction_still_applies() {
    let mut engine = engine_with_two_lots();

    let mut sell = Posting::new("Assets:Broker", amount("-4", "AAPL"));
    sell.cost = Some(Box::new(spec("150.00", "USD", 5)));
    let txn = Transaction::new(date(10), "sell")
        .with_synthesized_posting(sell)
        .with_synthesized_posting(Posting::new("Assets:Cash", amount("600.00", "USD")));
    engine
        .apply(&txn)
        .expect("an unambiguous reduction applies");

    let inventories = engine.into_inventories();
    let broker = inventories
        .get(&rustledger_core::Account::from("Assets:Broker"))
        .expect("broker holds something");
    let total: Decimal = broker
        .positions()
        .filter(|p| p.units.currency.as_str() == "AAPL")
        .map(|p| p.units.number)
        .sum();
    assert_eq!(total, "16".parse::<Decimal>().unwrap(), "20 bought, 4 sold");
}

/// A failing transaction restores the reducing account's LOTS exactly, not
/// merely its totals.
///
/// `a_failing_transaction_is_rolled_back_whole` checks the cash leg, which a
/// rollback that restored totals but scrambled lots would still pass. That was
/// adequate while `apply` snapshotted each touched account with
/// `Inventory::clone` — restoring a whole copy cannot get the lots wrong.
/// `apply` now records an undo log of only the slots it touched, so lot-level
/// restoration is a real obligation rather than a free consequence, and it is
/// asserted here.
///
/// The transaction reduces the SAME account twice: the first leg succeeds and
/// mutates a lot, the second fails. That is the case where the log has to
/// unwind more than one change, and where restoring only the last one would
/// leave the account quietly short.
#[test]
fn a_failing_transaction_restores_every_lot_it_touched() {
    let mut engine = engine_with_two_lots();

    let lots_before: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Broker")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    assert_eq!(lots_before.len(), 2, "fixture holds two lots");

    // Leg 1 matches the 150.00 lot and succeeds. Leg 2 asks for more of the
    // 200.00 lot than it holds, so the transaction fails after leg 1 mutated.
    let mut ok_leg = Posting::new("Assets:Broker", amount("-4", "AAPL"));
    ok_leg.cost = Some(Box::new(spec("150.00", "USD", 5)));
    let mut bad_leg = Posting::new("Assets:Broker", amount("-99", "AAPL"));
    bad_leg.cost = Some(Box::new(spec("200.00", "USD", 6)));

    let txn = Transaction::new(date(10), "one good leg, one impossible")
        .with_synthesized_posting(ok_leg)
        .with_synthesized_posting(bad_leg);

    engine
        .apply(&txn)
        .expect_err("the second leg cannot be satisfied");

    let lots_after: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Broker")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();

    assert_eq!(
        lots_after, lots_before,
        "the rejected transaction left the account's lots altered: the first \
         leg's reduction was not undone",
    );
}

/// Rollback must also undo a lot that was fully DRAINED and one that was
/// ADDED before the failure.
///
/// The other rollback tests only mutate lots in place, so they exercise one of
/// the three ways `apply` changes an inventory. Removing the recording from
/// either of the other two — the removal of a drained lot, or the push of a
/// new one — leaves every other test passing while a rejected transaction
/// silently destroys a lot or leaves a phantom one behind.
#[test]
fn a_failing_transaction_undoes_drained_and_added_lots() {
    let mut engine = engine_with_two_lots();

    let lots_before: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Broker")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    assert_eq!(lots_before.len(), 2, "fixture holds two lots");

    // Leg 1 drains the 150.00 lot entirely -> the lot is REMOVED.
    let mut drain = Posting::new("Assets:Broker", amount("-10", "AAPL"));
    drain.cost = Some(Box::new(spec("150.00", "USD", 5)));
    // Leg 2 buys a new lot -> a slot is PUSHED.
    let mut buy = Posting::new("Assets:Broker", amount("7", "AAPL"));
    buy.cost = Some(Box::new(spec("300.00", "USD", 11)));
    // Leg 3 cannot be satisfied, so the whole transaction is rejected.
    let mut impossible = Posting::new("Assets:Broker", amount("-99", "AAPL"));
    impossible.cost = Some(Box::new(spec("200.00", "USD", 6)));

    let txn = Transaction::new(date(11), "drain, buy, then fail")
        .with_synthesized_posting(drain)
        .with_synthesized_posting(buy)
        .with_synthesized_posting(impossible);

    engine
        .apply(&txn)
        .expect_err("the third leg cannot be satisfied");

    let lots_after: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Broker")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();

    assert_eq!(
        lots_after, lots_before,
        "a rejected transaction destroyed the drained lot or kept the added \
         one: {lots_before:?} -> {lots_after:?}",
    );
}

/// A `{*}` merge leg that is later rejected must give its lots back.
///
/// The merge path is the one that removes lots WITHOUT writing them first:
/// `reduce_merge` drops every matched lot through `retain_slots`, where the
/// other reduction paths zero a lot in place and only then remove it. On those,
/// the in-place write is what captures the lot for the undo log, so dropping
/// the capture in the removal path changes nothing — this is the case that
/// tells the two apart, and without it a rejected `{*}` transaction silently
/// destroys every lot it merged.
#[test]
fn a_failing_transaction_undoes_a_wildcard_merge() {
    let mut engine = engine_with_two_lots();

    let lots_before: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Broker")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    assert_eq!(lots_before.len(), 2, "fixture holds two lots to merge");

    // Leg 1: `{*}` merges BOTH lots into one and reduces it — removing the
    // originals outright.
    let mut merge_leg = Posting::new("Assets:Broker", amount("-5", "AAPL"));
    merge_leg.cost = Some(Box::new(CostSpec {
        number: None,
        currency: None,
        date: None,
        label: None,
        merge: true,
    }));
    // Leg 2 cannot be satisfied, so the transaction is rejected.
    let mut impossible = Posting::new("Assets:Broker", amount("-99", "AAPL"));
    impossible.cost = Some(Box::new(spec("200.00", "USD", 6)));

    let txn = Transaction::new(date(12), "merge then fail")
        .with_synthesized_posting(merge_leg)
        .with_synthesized_posting(impossible);

    engine
        .apply(&txn)
        .expect_err("the second leg cannot be satisfied");

    let lots_after: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Broker")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();

    assert_eq!(
        lots_after, lots_before,
        "the rejected merge destroyed the lots it consumed: {lots_before:?} \
         -> {lots_after:?}",
    );
}

/// A transaction that creates a lot and then sells past it opens a short, as
/// booking and beancount read it, rather than failing (#2368).
///
/// ```text
///   Assets:Stock   10 X {100.00 USD}
///   Assets:Stock  -20 X {100.00 USD}
/// ```
///
/// Booking classifies each posting against the inventory before the
/// transaction, threaded with earlier reductions only, so against an empty
/// account both postings are augmentations and the account ends at -10.
/// `apply` used to add the buy first and then read the sale as a reduction
/// of 20 from 10. Before that it panicked here instead (the rollback guard
/// asked the same state-dependent question); see `has_reduction`.
#[test]
fn a_transaction_that_creates_and_then_oversells_a_lot_opens_a_short() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);

    let mut buy = Posting::new("Assets:Stock", amount("10", "X"));
    buy.cost = Some(Box::new(spec("100.00", "USD", 1)));
    let mut oversell = Posting::new("Assets:Stock", amount("-20", "X"));
    oversell.cost = Some(Box::new(spec("100.00", "USD", 1)));

    let txn = Transaction::new(date(1), "buy then oversell")
        .with_synthesized_posting(buy)
        .with_synthesized_posting(oversell);

    engine
        .apply(&txn)
        .expect("booking reads this as two augmentations, so apply must too");

    let held: Vec<Decimal> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Stock")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| p.units.number)
        .collect();
    assert_eq!(held, vec![Decimal::from(-10)]);
}

/// A reduction that fails after earlier postings changed state must report an
/// error and leave nothing of the transaction behind, not panic.
///
/// The first sale succeeds against the held lot, so the second one fails
/// against the 5 left. The buy of `Y` sits textually first but is an
/// augmentation, which `apply` defers until every reduction has run, so it
/// must not survive either.
#[test]
fn a_reduction_that_fails_after_earlier_postings_rolls_the_transaction_back() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);
    let mut seed = Posting::new("Assets:Stock", amount("10", "X"));
    seed.cost = Some(Box::new(spec("100.00", "USD", 1)));
    engine
        .apply(&Transaction::new(date(1), "seed").with_synthesized_posting(seed))
        .expect("seeding a lot must apply");

    let mut buy = Posting::new("Assets:Other", amount("1", "Y"));
    buy.cost = Some(Box::new(spec("5.00", "USD", 2)));
    let mut sell = Posting::new("Assets:Stock", amount("-5", "X"));
    sell.cost = Some(Box::new(spec("100.00", "USD", 1)));
    let mut oversell = Posting::new("Assets:Stock", amount("-20", "X"));
    oversell.cost = Some(Box::new(spec("100.00", "USD", 1)));

    let txn = Transaction::new(date(2), "buy, sell, oversell")
        .with_synthesized_posting(buy)
        .with_synthesized_posting(sell)
        .with_synthesized_posting(oversell);

    let err = engine
        .apply(&txn)
        .expect_err("selling 20 of the 5 left must be an error");
    assert!(
        format!("{err:?}").contains("Insufficient"),
        "expected an insufficient-units error, got {err:?}",
    );

    let held: Vec<(String, Decimal)> = engine
        .inventories()
        .flat_map(|(account, inv)| {
            inv.positions()
                .map(move |p| (account.to_string(), p.units.number))
        })
        .collect();
    assert_eq!(
        held,
        vec![("Assets:Stock".to_string(), Decimal::from(10))],
        "the rejected transaction left part of itself applied",
    );
}

/// A `{*}` merge books AND applies, leaving the merged pool (#2068).
///
/// `{*}` is the one cost spec that is an OPERATION rather than a filter: it
/// restructures the lots before selecting from them. Booking used to resolve it
/// into the per-unit cost of the pool it would create and clear the marker, so
/// application went looking for a lot that only exists once the merge has run
/// and reported `No matching lot` for a lot the account plainly held.
#[test]
fn a_wildcard_merge_books_and_applies_leaving_the_pool() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);
    for (day, cost) in [(1u32, "100.00"), (2, "120.00")] {
        let mut buy = Posting::new("Assets:Broker", amount("10", "AAPL"));
        buy.cost = Some(Box::new(spec(cost, "USD", day)));
        let paid = -(cost.parse::<Decimal>().unwrap() * Decimal::from(10));
        let txn = Transaction::new(date(day), "buy")
            .with_synthesized_posting(buy)
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(paid, "USD")));
        engine.apply(&txn).expect("buys apply");
    }

    let mut merge_sell = Posting::new("Assets:Broker", amount("-5", "AAPL"));
    merge_sell.cost = Some(Box::new(CostSpec {
        number: None,
        currency: None,
        date: None,
        label: None,
        merge: true,
    }));
    let txn = Transaction::new(date(10), "sell against the merged pool")
        .with_synthesized_posting(merge_sell)
        .with_synthesized_posting(Posting::new("Assets:Cash", amount("600.00", "USD")));

    let booked = engine.book(&txn).expect("the merge books");
    engine
        .apply(&booked.transaction)
        .expect("and applies — resolving the marker away is what broke this");

    // 10 @ 100 + 10 @ 120 merges to 20 @ 110; selling 5 leaves 15 @ 110.
    let lots: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Broker")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    assert_eq!(
        lots,
        vec![(
            "15".parse::<Decimal>().unwrap(),
            Some("110".parse().unwrap())
        )],
        "the account must hold one merged pool at the weighted average",
    );
}

/// The pool cost booking recorded is CHECKED when the merge is re-executed.
///
/// Carrying an operation instead of a filter has one cost: the booked posting
/// re-runs the merge at apply time, so it is only meaningful against the
/// inventory it was booked against. Applied to different state it would
/// silently produce a different pool — the outcome this codebase treats as
/// worse than any error. Booking records the pool cost it computed, so the
/// mismatch is reported.
#[test]
fn a_merge_applied_against_different_inventory_is_reported() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);
    for (day, cost) in [(1u32, "100.00"), (2, "120.00")] {
        let mut buy = Posting::new("Assets:Broker", amount("10", "AAPL"));
        buy.cost = Some(Box::new(spec(cost, "USD", day)));
        engine
            .apply(&Transaction::new(date(day), "buy").with_synthesized_posting(buy))
            .expect("buys apply");
    }

    let mut merge_sell = Posting::new("Assets:Broker", amount("-5", "AAPL"));
    merge_sell.cost = Some(Box::new(CostSpec {
        number: None,
        currency: None,
        date: None,
        label: None,
        merge: true,
    }));
    let booked = engine
        .book(&Transaction::new(date(10), "merge sell").with_synthesized_posting(merge_sell))
        .expect("books against 100/120, recording a pool at 110");

    // Move the inventory on before applying: a third lot changes the pool.
    let mut extra = Posting::new("Assets:Broker", amount("10", "AAPL"));
    extra.cost = Some(Box::new(spec("200.00", "USD", 3)));
    engine
        .apply(&Transaction::new(date(3), "another buy").with_synthesized_posting(extra))
        .expect("buy applies");

    let err = engine
        .apply(&booked.transaction)
        .expect_err("the recorded pool cost no longer matches what the merge produces");
    let rendered = format!("{err}");
    assert!(
        rendered.contains("110") && rendered.contains("merge"),
        "the error must name the recorded and actual pool costs, got: {rendered}",
    );

    // The check is a PRECONDITION: it runs before the merge mutates anything,
    // so a rejected merge cannot leave a half-merged inventory behind. That is
    // what makes it safe for `replay_posting` — which the query executor calls
    // directly, without an undo log — to stay free of it.
    let mut lots: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Broker")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    lots.sort_by_key(|(_, cost)| *cost);
    assert_eq!(
        lots,
        vec![
            (
                "10".parse::<Decimal>().unwrap(),
                Some("100".parse().unwrap())
            ),
            (
                "10".parse::<Decimal>().unwrap(),
                Some("120".parse().unwrap())
            ),
            (
                "10".parse::<Decimal>().unwrap(),
                Some("200".parse().unwrap())
            ),
        ],
        "the failed merge must leave all three lots unmerged and undrained",
    );
}

/// A `{*}` posting that AUGMENTS is not checked against a pool it never builds.
///
/// The merge precondition (#2068) compares the pool booking recorded against
/// the pool this inventory would produce — but only a reduction ever runs the
/// merge. A positive-units posting carrying an explicit `{110.00 USD, *}` is
/// ADDED, and an account holding short lots at a different cost would make the
/// comparison disagree about a merge that is not going to happen.
///
/// Worse than a spurious error: `rollback_needed` counts cost-bearing NEGATIVE
/// postings, so no undo log is open for an augmentation, and failing here trips
/// `apply`'s soundness assert rather than returning. The check is gated on the
/// same `is_booking_reduction` that decides whether a replayed posting reduces at
/// all, so the two cannot disagree.
#[test]
fn a_wildcard_augmentation_is_added_not_checked() {
    let mut engine = BookingEngine::with_method(BookingMethod::None);

    let mut short = Posting::new("Assets:Short", amount("-10", "X"));
    short.cost = Some(Box::new(spec("100.00", "USD", 1)));
    engine
        .apply(&Transaction::new(date(1), "open a short lot").with_synthesized_posting(short))
        .expect("the short lot applies");

    // Positive units, explicit cost, merge marker: an augmentation whose stated
    // cost differs from the pool the short lot would merge into.
    let mut augment = Posting::new("Assets:Short", amount("10", "X"));
    augment.cost = Some(Box::new(CostSpec {
        number: Some(rustledger_core::CostNumber::PerUnit {
            value: "110".parse().expect("literal parses"),
        }),
        currency: Some("USD".into()),
        date: None,
        label: None,
        merge: true,
    }));
    engine
        .apply(&Transaction::new(date(2), "augment").with_synthesized_posting(augment))
        .expect("an augmentation is added, not compared against a pool");

    let mut lots: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Short")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    lots.sort_by_key(|(units, _)| *units);
    assert_eq!(
        lots,
        vec![
            (
                "-10".parse::<Decimal>().unwrap(),
                Some("100".parse().unwrap())
            ),
            (
                "10".parse::<Decimal>().unwrap(),
                Some("110".parse().unwrap())
            ),
        ],
        "both lots stand: the augmentation was added at its own cost",
    );
}

/// Rejecting a `{*}` that CLOSES A SHORT errors rather than panicking.
///
/// A reduction is not the same thing as a negative posting: closing a short
/// reduces cost-bearing lots with POSITIVE units. `rollback_needed` counts
/// postings by sign (deliberately — reading current state to answer it caused
/// the #2067 panic), so a positive-units `{*}` that the merge precondition
/// rejects would reach `apply`'s "the guard is unsound" assert with no undo
/// log open, turning a reportable error into a panic out of the engine.
///
/// `has_reduction` therefore counts `{*}` postings in BOTH directions.
#[test]
fn a_rejected_merge_closing_a_short_errors_rather_than_panicking() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);

    let mut short = Posting::new("Assets:Short", amount("-10", "X"));
    short.cost = Some(Box::new(spec("100.00", "USD", 1)));
    engine
        .apply(&Transaction::new(date(1), "open a short").with_synthesized_posting(short))
        .expect("the short lot applies");

    // Positive units REDUCING the short, carrying a pool cost that no longer
    // matches — the shape that used to panic.
    let mut close = Posting::new("Assets:Short", amount("10", "X"));
    close.cost = Some(Box::new(CostSpec {
        number: Some(rustledger_core::CostNumber::PerUnit {
            value: "110".parse().expect("literal parses"),
        }),
        currency: Some("USD".into()),
        date: None,
        label: None,
        merge: true,
    }));
    let err = engine
        .apply(&Transaction::new(date(2), "close the short").with_synthesized_posting(close))
        .expect_err("the recorded pool cost does not match this inventory");
    assert!(
        format!("{err}").contains("merge"),
        "must report the mismatch, not panic: {err}",
    );

    // And the short is intact: the precondition rejected it before mutating.
    let lots: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Short")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    assert_eq!(
        lots,
        vec![(
            "-10".parse::<Decimal>().unwrap(),
            Some("100".parse().unwrap())
        )],
        "the rejected merge must leave the short untouched",
    );
}

/// A buy and a `{*}` sale in ONE transaction is not a mismatch.
///
/// Booking books every posting against the inventory as it stood BEFORE the
/// transaction, while `apply` mutates sequentially. So the buy earlier in this
/// same transaction legitimately moves the pool the `{*}` sale meets, and the
/// cost booking recorded is not comparable against it — the check must only
/// compare against the state booking actually saw.
///
/// (The two views of this transaction do disagree about the reduction's cost,
/// which is the separate book-vs-apply ordering question; this test pins only
/// that the precondition does not blame the ledger for it.)
#[test]
fn a_buy_and_a_merge_sale_in_one_transaction_is_not_a_mismatch() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);

    let mut first = Posting::new("Assets:Stock", amount("10", "X"));
    first.cost = Some(Box::new(spec("100.00", "USD", 1)));
    engine
        .apply(&Transaction::new(date(1), "buy lot 1").with_synthesized_posting(first))
        .expect("the first buy applies");

    let mut buy = Posting::new("Assets:Stock", amount("10", "X"));
    buy.cost = Some(Box::new(spec("120.00", "USD", 2)));
    let mut sell = Posting::new("Assets:Stock", amount("-5", "X"));
    sell.cost = Some(Box::new(CostSpec {
        number: None,
        currency: None,
        date: None,
        label: None,
        merge: true,
    }));
    let txn = Transaction::new(date(2), "buy and merge-sell together")
        .with_synthesized_posting(buy)
        .with_synthesized_posting(sell);

    let booked = engine.book(&txn).expect("the transaction books");
    engine
        .apply(&booked.transaction)
        .expect("the buy moved the pool; that is the engine's own ordering, not a bad ledger");
}

/// A buy earlier in the transaction does not move the pool a later reduction
/// draws from (#2070).
///
/// `book` decides against the inventory as it stood before the transaction
/// (threaded with earlier reductions only), so it books this sale at the
/// pre-transaction average of 100. `apply` used to have the buy in the account
/// already, so `{*}` re-derived a pool of 110 and drained 5 at that — leaving
/// the engine holding 1650 of basis where the journal recorded 1700.
///
/// The property test `book_apply_agreement` generalizes this; this pins the
/// arithmetic in a form that names the numbers.
#[test]
fn a_buy_earlier_in_the_transaction_does_not_move_the_pool() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);

    let mut seed = Posting::new("Assets:Stock", amount("10", "X"));
    seed.cost = Some(Box::new(spec("100.00", "USD", 1)));
    engine
        .apply(&Transaction::new(date(1), "buy lot 1").with_synthesized_posting(seed))
        .expect("the seed buy applies");

    let mut buy = Posting::new("Assets:Stock", amount("10", "X"));
    buy.cost = Some(Box::new(spec("120.00", "USD", 2)));
    let mut sell = Posting::new("Assets:Stock", amount("-5", "X"));
    sell.cost = Some(Box::new(CostSpec {
        number: None,
        currency: None,
        date: None,
        label: None,
        merge: true,
    }));
    let txn = Transaction::new(date(2), "buy and merge-sell together")
        .with_synthesized_posting(buy)
        .with_synthesized_posting(sell);

    let booked = engine.book(&txn).expect("the transaction books");
    let booked_reduction = booked
        .transaction
        .postings
        .iter()
        .find(|p| p.amount().is_some_and(|u| u.number.is_sign_negative()))
        .and_then(|p| p.cost.as_deref())
        .and_then(|c| c.number)
        .and_then(|n| n.per_unit())
        .expect("the reduction carries a booked cost");
    assert_eq!(
        booked_reduction,
        "100".parse::<Decimal>().expect("literal parses"),
        "booking draws from the pre-transaction pool, as beancount does",
    );

    engine.apply(&booked.transaction).expect("applies");

    let basis: Decimal = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Stock")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| p.units.number * p.cost.as_ref().map_or(Decimal::ZERO, |c| c.number))
        .sum();
    assert_eq!(
        basis,
        "1700".parse::<Decimal>().expect("literal parses"),
        "the engine must hold what the booked postings add up to \
         (1000 + 1200 - 500), not the 1650 a re-derived pool produces",
    );
}

/// Realizing and replaying are different questions, and only one of them
/// refuses a `{*}` whose pool has moved.
///
/// `apply` realizes the booked ledger: booking's decision is authoritative, so
/// a `{*}` meeting a pool other than the one booking recorded is a defect and
/// is refused (#2068, #2070).
///
/// `replay_posting` answers the query executor's question instead — what the
/// inventory would be for a FILTERED subset of transactions. There a different
/// pool is the correct answer for the stream it was given, not corruption
/// (#1985), so the same posting must go through.
///
/// The two shared one public entry point until this was split, distinguished
/// only by which level a caller happened to reach for. This test is what stops
/// them merging back: the same posting against the same state, one refused and
/// one accepted. It fails if `replay_posting` starts enforcing the
/// precondition, and it fails if `apply` stops.
#[test]
fn realizing_refuses_a_moved_pool_and_replaying_does_not() {
    /// A booked `{*}` sale: the marker is carried, and the pool booking
    /// computed (110, from the two fixture lots) is recorded alongside it.
    /// Both parts are needed — the precondition compares the recorded pool
    /// against the one the inventory would build now.
    fn booked_wildcard_sale() -> Posting {
        let mut leg = Posting::new("Assets:Broker", amount("-5", "AAPL"));
        leg.cost = Some(Box::new(CostSpec {
            number: Some(CostNumber::PerUnit {
                value: "110".parse().unwrap(),
            }),
            currency: Some("USD".into()),
            date: None,
            label: None,
            merge: true,
        }));
        leg
    }

    /// The fixture's two lots plus a third, so the pool a `{*}` builds now is
    /// no longer the 110 that was recorded.
    fn engine_with_a_moved_pool() -> BookingEngine {
        let mut engine = engine_with_two_lots();
        let mut extra = Posting::new("Assets:Broker", amount("10", "AAPL"));
        extra.cost = Some(Box::new(spec("200.00", "USD", 6)));
        engine
            .apply(&Transaction::new(date(11), "third lot").with_synthesized_posting(extra))
            .expect("adding a lot is fine");
        engine
    }

    // Realize: refused, because booking's decision is authoritative here.
    let mut realize_engine = engine_with_a_moved_pool();
    let err = realize_engine
        .apply(
            &Transaction::new(date(12), "sell from the pool")
                .with_synthesized_posting(booked_wildcard_sale()),
        )
        .expect_err("a pool that has moved is a defect when realizing the booked ledger");
    let rendered = format!("{err}");
    assert!(
        rendered.contains("110"),
        "the refusal must name the recorded pool, got: {rendered}"
    );

    // Replay: accepted, because a filtered stream legitimately meets a
    // different pool. Same posting, same state, opposite verdict.
    let mut replay_engine = engine_with_a_moved_pool();
    replay_engine
        .replay_posting(&booked_wildcard_sale(), date(12))
        .expect("a filtered replay must accept the pool it actually meets");

    // And it really merged, so the acceptance is not a no-op.
    let lots: Vec<Decimal> = replay_engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Broker")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| p.units.number)
        .collect();
    assert_eq!(
        lots.len(),
        1,
        "the `{{*}}` merged the pool rather than being skipped, got {lots:?}"
    );
}

/// An unbooked posting is refused rather than silently skipped.
///
/// `apply` and `replay_posting` both document "the posting must already be
/// booked". That was a claim with nothing behind it: a posting whose units are
/// still elided returned `Ok(())`, so replaying a ledger that never went
/// through booking produced empty balances and no complaint — a wrong figure
/// delivered quietly, which is the worse of the two failures.
///
/// Booking fills the units in, so this is unreachable for a booked ledger:
/// nothing in the workspace suite and none of the 735 corpus files reach it.
/// It exists for the caller who skipped a step.
#[test]
fn a_posting_that_was_never_booked_is_refused() {
    let mut engine = engine_with_two_lots();

    // Units still elided — what a posting looks like before booking runs.
    let mut unbooked = Posting::new("Assets:Broker", amount("-5", "AAPL"));
    unbooked.units = None;

    let err = engine
        .replay_posting(&unbooked, date(12))
        .expect_err("an unbooked posting must be refused, not skipped");
    let rendered = format!("{err}");
    assert!(
        rendered.contains("not booked") && rendered.contains("Assets:Broker"),
        "the refusal must name the posting's account and say why, got: {rendered}"
    );

    // Realizing refuses it too — same precondition, same answer.
    let err = engine
        .apply(&Transaction::new(date(12), "unbooked").with_synthesized_posting(unbooked))
        .expect_err("realizing an unbooked posting must be refused as well");
    assert!(format!("{err}").contains("not booked"));
}

/// A `{*}` cover of a short books as a REDUCTION whatever its sign, and
/// applies on that word (#2390).
///
/// Covering a short has positive units, so the sign test calls it an
/// augmentation. The recorded decision is what says reduction, and the pool
/// booking computed from the short's lot is recorded on the cover beside the
/// marker.
#[test]
fn a_booked_wildcard_cover_of_a_short_records_a_reduction_and_applies() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);
    let mut short = Posting::new("Assets:Short", amount("-10", "X"));
    short.cost = Some(Box::new(spec("100.00", "USD", 1)));
    engine
        .apply(&Transaction::new(date(1), "open a short").with_synthesized_posting(short))
        .expect("the short lot applies");

    let mut close = Posting::new("Assets:Short", amount("5", "X"));
    close.cost = Some(Box::new(CostSpec {
        number: None,
        currency: None,
        date: None,
        label: None,
        merge: true,
    }));
    let txn = Transaction::new(date(2), "cover 5 of the short").with_synthesized_posting(close);
    let booked = engine.book(&txn).expect("the cover books");

    let cover = &booked.transaction.postings[0];
    assert_eq!(
        cover.booking,
        rustledger_core::BookingDecision::Reduce,
        "covering a short is a reduction whatever its sign"
    );
    let cost = cover
        .cost
        .as_deref()
        .expect("the booked cover carries its pool");
    assert!(cost.merge, "the merge marker is carried to application");
    assert_eq!(
        cost.number.and_then(|n| n.per_unit()),
        Some("100".parse::<Decimal>().unwrap()),
        "the pool the short's lot makes is recorded on the cover"
    );

    engine
        .apply(&booked.transaction)
        .expect("the booked cover applies");
    let lots: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Short")
        .flat_map(|(_, inv)| inv.positions())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    assert_eq!(
        lots,
        vec![(
            "-5".parse::<Decimal>().unwrap(),
            Some("100".parse().unwrap())
        )],
        "the cover must leave -5 of the short at the same cost"
    );
}

/// A booked `{*}` cover whose pool has moved is reported and rolled back,
/// with the recorded `Reduce` on it (#2390).
///
/// The sale before the refused cover must not stay applied: the rollback
/// guard is what the record's reduction-or-augmentation word opens, and this
/// is the `{*}`-cover shape the guard's `spec.merge` clause was widened for.
#[test]
fn a_rejected_booked_cover_of_a_short_rolls_back_whole() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);
    let mut long = Posting::new("Assets:Stock", amount("10", "X"));
    long.cost = Some(Box::new(spec("100.00", "USD", 1)));
    let mut short = Posting::new("Assets:Short", amount("-10", "X"));
    short.cost = Some(Box::new(spec("100.00", "USD", 1)));
    engine
        .apply(
            &Transaction::new(date(1), "seed")
                .with_synthesized_posting(long)
                .with_synthesized_posting(short),
        )
        .expect("the seed applies");

    // Booked: a sale of 5 beside a `{*}` cover of 5 of the short, in ONE
    // transaction -- so the sale is applied first and must roll back with
    // the refused cover.
    let mut sell = Posting::new("Assets:Stock", amount("-5", "X"));
    sell.cost = Some(Box::new(spec("100.00", "USD", 1)));
    let mut close = Posting::new("Assets:Short", amount("5", "X"));
    close.cost = Some(Box::new(CostSpec {
        number: None,
        currency: None,
        date: None,
        label: None,
        merge: true,
    }));
    let txn = Transaction::new(date(2), "sell and cover together")
        .with_synthesized_posting(sell)
        .with_synthesized_posting(close);
    let booked = engine.book(&txn).expect("the transaction books");
    assert_eq!(
        booked.transaction.postings[1].booking,
        rustledger_core::BookingDecision::Reduce,
        "the cover is booked as a reduction whatever its sign"
    );

    // Move the pool the cover booked against: a second short at 300.
    let mut extra = Posting::new("Assets:Short", amount("-10", "X"));
    extra.cost = Some(Box::new(spec("300.00", "USD", 3)));
    engine
        .apply(&Transaction::new(date(3), "second short").with_synthesized_posting(extra))
        .expect("the second short applies");

    let err = engine
        .apply(&booked.transaction)
        .expect_err("a pool that has moved is refused when realizing the booked ledger");
    assert!(
        format!("{err}").contains("100"),
        "the refusal must name the recorded pool, got: {err}"
    );

    // The sale before the refusal is rolled back whole.
    let mut longs: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Stock")
        .flat_map(|(_, inv)| inv.positions())
        .filter(|p| !p.is_empty())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    longs.sort_by_key(|x| x.0);
    assert_eq!(
        longs,
        vec![(
            "10".parse::<Decimal>().unwrap(),
            Some("100".parse().unwrap())
        )],
        "the sale must not stay applied"
    );
    let mut shorts: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:Short")
        .flat_map(|(_, inv)| inv.positions())
        .filter(|p| !p.is_empty())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    shorts.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
    assert_eq!(
        shorts,
        vec![
            (
                "-10".parse::<Decimal>().unwrap(),
                Some("100".parse().unwrap())
            ),
            (
                "-10".parse::<Decimal>().unwrap(),
                Some("300".parse().unwrap())
            ),
        ],
        "both shorts must be untouched"
    );
}

/// A positive-units cover booked as `Reduce` whose lot is gone fails and
/// rolls back the cover before it, on the record alone (#2390).
///
/// No merge marker and no negative units in the transaction: the undo log is
/// open only because booking recorded a reduction on a cover whose sign says
/// augmentation. Drop `booking == BookingDecision::Reduce` from
/// `has_reduction` and this reaches the "guard is unsound" assertion instead
/// of reporting.
#[test]
fn a_failing_booked_cover_rolls_back_on_the_record_alone() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);
    for account in ["Assets:ShortA", "Assets:ShortB"] {
        let mut short = Posting::new(account, amount("-10", "X"));
        short.cost = Some(Box::new(spec("100.00", "USD", 1)));
        engine
            .apply(&Transaction::new(date(1), "open a short").with_synthesized_posting(short))
            .expect("the short applies");
    }

    // Booked covers of both shorts: positive units, plain cost specs, both
    // recorded as reductions.
    let mut cover_a = Posting::new("Assets:ShortA", amount("5", "X"));
    cover_a.cost = Some(Box::new(spec("100.00", "USD", 1)));
    let mut cover_b = Posting::new("Assets:ShortB", amount("5", "X"));
    cover_b.cost = Some(Box::new(spec("100.00", "USD", 1)));
    let txn = Transaction::new(date(2), "cover 5 of each short")
        .with_synthesized_posting(cover_a)
        .with_synthesized_posting(cover_b);
    let booked = engine.book(&txn).expect("the covers book");
    assert!(
        booked
            .transaction
            .postings
            .iter()
            .all(|p| p.booking == rustledger_core::BookingDecision::Reduce),
        "both covers record Reduce whatever their sign"
    );

    // Cover short B whole, outside the booked transaction: the booked cover
    // of B will find no lot.
    let mut close_b = Posting::new("Assets:ShortB", amount("10", "X"));
    close_b.cost = Some(Box::new(spec("100.00", "USD", 1)));
    engine
        .apply(&Transaction::new(date(3), "close B").with_synthesized_posting(close_b))
        .expect("closing B applies");

    let err = engine
        .apply(&booked.transaction)
        .expect_err("a reduction that finds no lot is an error, not a silent skip");
    let rendered = format!("{err}");
    assert!(
        rendered.contains("Assets:ShortB") || rendered.contains("lot"),
        "the error must name the account or the missing lot, got: {rendered}"
    );

    // The cover of A -- the earlier posting of the failing transaction --
    // rolled back whole.
    let lots: Vec<(Decimal, Option<Decimal>)> = engine
        .inventories()
        .filter(|(account, _)| account.as_str() == "Assets:ShortA")
        .flat_map(|(_, inv)| inv.positions())
        .filter(|p| !p.is_empty())
        .map(|p| (p.units.number, p.cost.as_ref().map(|c| c.number)))
        .collect();
    assert_eq!(
        lots,
        vec![(
            "-10".parse::<Decimal>().unwrap(),
            Some("100".parse().unwrap())
        )],
        "the cover of A must not stay applied"
    );
}

/// A positive-units posting with NO recorded decision that covers a short
/// by more than it holds fails and rolls back the cover before it (#3260).
///
/// The decision is missing wherever a posting did not come straight from
/// booking (a plugin's round trip resets it), and `apply` then asks live
/// state, where a buy into a short reads as a cover. `has_reduction` counted
/// a positive posting as able to fail only when booking had RECORDED it as a
/// reduction, so no undo log was open and the failure reached the "guard is
/// unsound" `assert!`: `rledger report balances --from` panicked on a
/// `check_closing` ledger whose window booked a day's sale ahead of its buy.
#[test]
fn a_failing_undecided_cover_rolls_back() {
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);
    for account in ["Assets:ShortA", "Assets:ShortB"] {
        let mut short = Posting::new(account, amount("-10", "X"));
        short.cost = Some(Box::new(spec("100.00", "USD", 1)));
        engine
            .apply(&Transaction::new(date(1), "open a short").with_synthesized_posting(short))
            .expect("the short applies");
    }

    // Undecided covers: the first fits its short, the second exceeds its.
    let mut cover_a = Posting::new("Assets:ShortA", amount("5", "X"));
    cover_a.cost = Some(Box::new(spec("100.00", "USD", 1)));
    let mut cover_b = Posting::new("Assets:ShortB", amount("15", "X"));
    cover_b.cost = Some(Box::new(spec("100.00", "USD", 1)));
    assert_eq!(cover_a.booking, rustledger_core::BookingDecision::Undecided);
    let txn = Transaction::new(date(2), "cover both shorts")
        .with_synthesized_posting(cover_a)
        .with_synthesized_posting(cover_b);

    let err = engine
        .apply(&txn)
        .expect_err("covering more than the short holds is an error, not a panic");
    assert!(
        matches!(err, rustledger_booking::BookingError::Inventory(_)),
        "rolled back, so the posting's own error, got: {err:?}"
    );

    let units = |account: &str| -> Vec<Decimal> {
        engine
            .inventories()
            .filter(|(a, _)| a.as_str() == account)
            .flat_map(|(_, inv)| inv.positions())
            .filter(|p| !p.is_empty())
            .map(|p| p.units.number)
            .collect()
    };
    let ten: Decimal = "-10".parse().unwrap();
    assert_eq!(
        units("Assets:ShortA"),
        [ten],
        "the cover of A must not stay applied"
    );
    assert_eq!(units("Assets:ShortB"), [ten], "B is untouched");
}
