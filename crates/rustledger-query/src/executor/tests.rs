//! Unit tests for the executor — moved out of the 4458-line god-module.
//! `super` is the `executor` module (mod.rs), so the original `use super::*`
//! and private-item access resolve exactly as before.

use super::types::{hash_row, hash_single_value};
use super::*;
use crate::parse;
use rust_decimal_macros::dec;
use rustledger_core::Metadata;
use rustledger_core::Posting;

fn date(year: i32, month: u32, day: u32) -> NaiveDate {
    rustledger_core::naive_date(year, month, day).unwrap()
}

fn sample_directives() -> Vec<Directive> {
    vec![
        Directive::Transaction(
            Transaction::new(date(2024, 1, 15), "Coffee")
                .with_flag('*')
                .with_payee("Coffee Shop")
                .with_synthesized_posting(Posting::new(
                    "Expenses:Food:Coffee",
                    Amount::new(dec!(5.00), "USD"),
                ))
                .with_synthesized_posting(Posting::new(
                    "Assets:Bank:Checking",
                    Amount::new(dec!(-5.00), "USD"),
                )),
        ),
        Directive::Transaction(
            Transaction::new(date(2024, 1, 16), "Groceries")
                .with_flag('*')
                .with_payee("Supermarket")
                .with_synthesized_posting(Posting::new(
                    "Expenses:Food:Groceries",
                    Amount::new(dec!(50.00), "USD"),
                ))
                .with_synthesized_posting(Posting::new(
                    "Assets:Bank:Checking",
                    Amount::new(dec!(-50.00), "USD"),
                )),
        ),
    ]
}

#[test]
fn test_simple_select() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    let query = parse("SELECT date, account").unwrap();
    let result = executor.execute(&query).unwrap();

    assert_eq!(result.columns, vec!["date", "account"]);
    assert_eq!(result.len(), 4); // 2 transactions × 2 postings
}

#[test]
fn test_where_clause() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    let query = parse("SELECT account WHERE account ~ \"Expenses:\"").unwrap();
    let result = executor.execute(&query).unwrap();

    assert_eq!(result.len(), 2); // Only expense postings
}

#[test]
fn test_balances() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    let query = parse("BALANCES").unwrap();
    let result = executor.execute(&query).unwrap();

    assert_eq!(result.columns, vec!["account", "balance"]);
    assert!(result.len() >= 3); // At least 3 accounts
}

#[test]
fn test_discrepancy_lookup_matches_source_start_when_span_lengths_differ() {
    use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};

    let mut vfs = VirtualFileSystem::new();
    vfs.add_file(
        "main.beancount",
        "2024-01-01 open Assets:Cash\n2024-01-01 open Equity:Opening\n2024-01-02 *\n  Assets:Cash 10 USD\n  Equity:Opening\n\n2024-01-03 balance Assets:Cash 999 USD\n",
    );
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(std::path::Path::new("main.beancount"))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    let source = ledger
        .directives
        .iter()
        .find(|spanned| matches!(spanned.value, Directive::Balance(_)))
        .map(|spanned| {
            (
                spanned.file_id,
                rustledger_core::Span::new(spanned.span.start(), spanned.span.start()),
            )
        })
        .expect("balance source");
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    executor.set_balance_discrepancies([rustledger_loader::BalanceDiscrepancy {
        source: Some(source),
        date: date(2024, 1, 3),
        account: "Assets:Cash".into(),
        amount: Amount::new(dec!(-10), "USD"),
        asserted: dec!(999),
    }]);

    let result = executor
        .execute(&parse("SELECT discrepancy FROM #balances").unwrap())
        .unwrap();
    assert_eq!(
        result.rows,
        vec![vec![Value::Amount(Amount::new(dec!(-10), "USD"))]]
    );
}

#[test]
fn test_discrepancy_lookup_uses_value_key_fallback_when_unspanned() {
    let date = date(2024, 1, 2);
    let directives = vec![Directive::Balance(rustledger_core::Balance::new(
        date,
        "Assets:Cash",
        Amount::new(dec!(1), "USD"),
    ))];
    let mut executor = Executor::new(&directives);
    executor.set_balance_discrepancies([rustledger_loader::BalanceDiscrepancy {
        source: None,
        date,
        account: "Assets:Cash".into(),
        amount: Amount::new(dec!(-1), "USD"),
        asserted: dec!(1),
    }]);

    let result = executor
        .execute(&parse("SELECT amount, discrepancy FROM #balances").unwrap())
        .unwrap();
    assert_eq!(
        result.rows,
        vec![vec![
            Value::Amount(Amount::new(dec!(1), "USD")),
            Value::Amount(Amount::new(dec!(-1), "USD")),
        ]]
    );
}

/// `SELECT *` expands to the `WILDCARD_COLUMNS` name list (mod.rs) and a
/// parallel hand-written value-push (evaluation.rs), coupled only by a
/// comment. This guards the two against drift: adding a name without a value
/// (or vice versa) would make every `SELECT *` row a different width than its
/// header, which this catches.
#[test]
fn test_wildcard_columns_align_with_value_push() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);
    let result = executor.execute(&parse("SELECT *").unwrap()).unwrap();

    let expected: Vec<String> = WILDCARD_COLUMNS.iter().map(|s| (*s).to_string()).collect();
    assert_eq!(
        result.columns, expected,
        "SELECT * header != WILDCARD_COLUMNS"
    );
    assert!(
        !result.rows.is_empty(),
        "SELECT * over the sample produced no rows"
    );
    for row in &result.rows {
        assert_eq!(
            row.len(),
            WILDCARD_COLUMNS.len(),
            "wildcard row width {} != WILDCARD_COLUMNS len {} — the value-push drifted from the name list",
            row.len(),
            WILDCARD_COLUMNS.len()
        );
    }
}

#[test]
fn test_account_functions() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test LEAF function
    let query = parse("SELECT DISTINCT LEAF(account) WHERE account ~ \"Expenses:\"").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 2); // Coffee, Groceries

    // Test ROOT function
    let query = parse("SELECT DISTINCT ROOT(account)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 2); // Expenses, Assets

    // Test PARENT function
    let query = parse("SELECT DISTINCT PARENT(account) WHERE account ~ \"Expenses:\"").unwrap();
    let result = executor.execute(&query).unwrap();
    assert!(!result.is_empty()); // At least "Expenses:Food"
}

#[test]
fn test_min_max_aggregate() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test MIN(date)
    let query = parse("SELECT MIN(date)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 1);
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 15)));

    // Test MAX(date)
    let query = parse("SELECT MAX(date)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 1);
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 16)));
}

#[test]
fn test_order_by() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    let query = parse("SELECT date, account ORDER BY date DESC").unwrap();
    let result = executor.execute(&query).unwrap();

    // Should have all postings, ordered by date descending
    assert_eq!(result.len(), 4);
    // First row should be from 2024-01-16 (later date)
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 16)));
}

#[test]
fn order_by_raw_column_when_aliased_in_select() {
    // #1627: ORDER BY a raw column that is aliased in SELECT must not fail with
    // "column not found". The alias renames the output column, but the raw name
    // is still a valid sort reference — a hidden sort column is appended and
    // stripped after sorting.
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Aggregate: alias the grouped column, then ORDER BY the raw column.
    let aliased = executor
        .execute(&parse("SELECT date AS d GROUP BY date ORDER BY date").unwrap())
        .expect("ORDER BY raw column should resolve even when aliased (#1627)");
    // The hidden `date` sort column is stripped; only the aliased column shows.
    assert_eq!(aliased.columns, vec!["d"]);

    // Same result as ORDER BY <alias> (the documented workaround) and as the
    // un-aliased form.
    let by_alias = executor
        .execute(&parse("SELECT date AS d GROUP BY date ORDER BY d").unwrap())
        .unwrap();
    assert_eq!(aliased.rows, by_alias.rows);

    let unaliased = executor
        .execute(&parse("SELECT date GROUP BY date ORDER BY date").unwrap())
        .unwrap();
    assert_eq!(aliased.rows, unaliased.rows);

    // DESC and the non-aggregate form must resolve too.
    executor
        .execute(&parse("SELECT date AS d GROUP BY date ORDER BY date DESC").unwrap())
        .expect("aliased ORDER BY ... DESC should resolve (#1627)");
    executor
        .execute(&parse("SELECT date AS d ORDER BY date").unwrap())
        .expect("non-aggregate aliased ORDER BY should resolve (#1627)");
}

#[test]
fn test_hash_value_all_variants() {
    use rustledger_core::{Cost, Inventory, Position};

    // Test that all Value variants can be hashed without panic
    let values = vec![
        Value::String("test".to_string()),
        Value::Number(dec!(123.45)),
        Value::Integer(42),
        Value::Date(date(2024, 1, 15)),
        Value::Boolean(true),
        Value::Boolean(false),
        Value::Amount(Amount::new(dec!(100), "USD")),
        Value::Position(Box::new(Position::simple(Amount::new(dec!(10), "AAPL")))),
        Value::Position(Box::new(Position::with_cost(
            Amount::new(dec!(10), "AAPL"),
            Cost::new(dec!(150), "USD"),
        ))),
        Value::Inventory(std::sync::Arc::new(Inventory::new())),
        Value::StringSet(vec!["tag1".to_string(), "tag2".to_string()]),
        Value::Null,
    ];

    // Hash each value and verify no panic
    for value in &values {
        let hash = hash_single_value(value);
        assert!(hash != 0 || matches!(value, Value::Null));
    }

    // Test that different values produce different hashes (usually)
    let hash1 = hash_single_value(&Value::String("a".to_string()));
    let hash2 = hash_single_value(&Value::String("b".to_string()));
    assert_ne!(hash1, hash2);

    // Test that same values produce same hashes
    let hash3 = hash_single_value(&Value::Integer(42));
    let hash4 = hash_single_value(&Value::Integer(42));
    assert_eq!(hash3, hash4);
}

#[test]
fn test_hash_row_distinct() {
    // Test hash_row for DISTINCT deduplication
    let row1 = vec![Value::String("a".to_string()), Value::Integer(1)];
    let row2 = vec![Value::String("a".to_string()), Value::Integer(1)];
    let row3 = vec![Value::String("b".to_string()), Value::Integer(1)];

    assert_eq!(hash_row(&row1), hash_row(&row2));
    assert_ne!(hash_row(&row1), hash_row(&row3));
}

#[test]
fn test_string_set_hash_order_independent() {
    // StringSet hash should be order-independent
    let set1 = Value::StringSet(vec!["a".to_string(), "b".to_string(), "c".to_string()]);
    let set2 = Value::StringSet(vec!["c".to_string(), "a".to_string(), "b".to_string()]);
    let set3 = Value::StringSet(vec!["b".to_string(), "c".to_string(), "a".to_string()]);

    let hash1 = hash_single_value(&set1);
    let hash2 = hash_single_value(&set2);
    let hash3 = hash_single_value(&set3);

    assert_eq!(hash1, hash2);
    assert_eq!(hash2, hash3);
}

#[test]
fn test_inventory_hash_includes_cost() {
    use rustledger_core::{Cost, Inventory, Position};

    // Two inventories with same units but different costs should hash differently
    let mut inv1 = Inventory::new();
    inv1.add(Position::with_cost(
        Amount::new(dec!(10), "AAPL"),
        Cost::new(dec!(100), "USD"),
    ))
    .expect("fixture fits in Decimal");

    let mut inv2 = Inventory::new();
    inv2.add(Position::with_cost(
        Amount::new(dec!(10), "AAPL"),
        Cost::new(dec!(200), "USD"),
    ))
    .expect("fixture fits in Decimal");

    let hash1 = hash_single_value(&Value::Inventory(std::sync::Arc::new(inv1)));
    let hash2 = hash_single_value(&Value::Inventory(std::sync::Arc::new(inv2)));

    assert_ne!(hash1, hash2);
}

#[test]
fn test_distinct_deduplication() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Without DISTINCT - should have duplicates (same flag '*' for all)
    let query = parse("SELECT flag").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 4); // One per posting, all have flag '*'

    // With DISTINCT - should deduplicate
    let query = parse("SELECT DISTINCT flag").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 1); // Deduplicated to 1 (all '*')
}

#[test]
fn test_limit_clause() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test LIMIT restricts result count
    let query = parse("SELECT date, account LIMIT 2").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 2);

    // Test LIMIT 0 returns empty
    let query = parse("SELECT date LIMIT 0").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 0);

    // Test LIMIT larger than result set returns all
    let query = parse("SELECT date LIMIT 100").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 4);
}

#[test]
fn test_group_by_with_count() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Group by account root and count postings
    let query = parse("SELECT ROOT(account), COUNT(account) GROUP BY ROOT(account)").unwrap();
    let result = executor.execute(&query).unwrap();

    assert_eq!(result.columns.len(), 2);
    // Should have 2 groups: Assets and Expenses
    assert_eq!(result.len(), 2);
}

#[test]
fn test_count_aggregate() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Count all postings
    let query = parse("SELECT COUNT(account)").unwrap();
    let result = executor.execute(&query).unwrap();

    assert_eq!(result.len(), 1);
    assert_eq!(result.rows[0][0], Value::Integer(4));

    // Count with GROUP BY
    let query = parse("SELECT ROOT(account), COUNT(account) GROUP BY ROOT(account)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 2); // Assets, Expenses
}

#[test]
fn test_count_wildcard_direct() {
    // count(*) in the direct postings path (no FROM tablename)
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Pure count(*) with no GROUP BY
    let query = parse("SELECT count(*)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 1);
    assert_eq!(result.rows[0][0], Value::Integer(4)); // 4 postings total

    // count(*) with GROUP BY in direct mode
    // Sample: Expenses:Food:Coffee (1), Assets:Bank:Checking (2), Expenses:Food:Groceries (1)
    let query = parse("SELECT account, count(*) GROUP BY account").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 3); // 3 distinct accounts
}

#[test]
fn test_count_wildcard_from_postings_table() {
    // count(*) against the named postings table: FROM postings
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // GROUP BY with count(*)
    let query = parse("SELECT account, count(*) FROM postings GROUP BY account").unwrap();
    let result = executor.execute(&query).unwrap();
    // 3 distinct accounts: Expenses:Food:Coffee, Assets:Bank:Checking, Expenses:Food:Groceries
    assert_eq!(result.len(), 3);
}

#[test]
fn test_count_wildcard_from_entries_table() {
    // count(*) against the named entries table: FROM entries
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    let query = parse("SELECT type, count(*) FROM entries GROUP BY type").unwrap();
    let result = executor.execute(&query).unwrap();
    // Only transactions in the sample data
    assert_eq!(result.len(), 1);
    assert_eq!(result.rows[0][0], Value::String("transaction".to_string()));
    assert_eq!(result.rows[0][1], Value::Integer(2));
}

#[test]
fn test_count_wildcard_having() {
    // count(*) in HAVING clause on postings table
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Accounts with more than 0 postings (all 3 distinct accounts)
    let query =
        parse("SELECT account, count(*) AS cnt FROM postings GROUP BY account HAVING count(*) > 0")
            .unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 3);

    // Accounts with more than 1 posting (only Assets:Bank:Checking has 2)
    let query =
        parse("SELECT account, count(*) AS cnt FROM postings GROUP BY account HAVING count(*) > 1")
            .unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 1);
    assert_eq!(
        result.rows[0][0],
        Value::String("Assets:Bank:Checking".to_string())
    );
    assert_eq!(result.rows[0][1], Value::Integer(2));
}

#[test]
fn test_journal_query() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // JOURNAL for Expenses account
    let query = parse("JOURNAL \"Expenses\"").unwrap();
    let result = executor.execute(&query).unwrap();

    // Should have columns for journal output
    assert!(result.columns.contains(&"account".to_string()));
    // Should only show expense account entries
    assert_eq!(result.len(), 2);
}

#[test]
fn test_print_query() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // PRINT outputs formatted directives
    let query = parse("PRINT").unwrap();
    let result = executor.execute(&query).unwrap();

    // PRINT returns single column "directive" with formatted output
    assert_eq!(result.columns.len(), 1);
    assert_eq!(result.columns[0], "directive");
    // Should have one row per directive (2 transactions)
    assert_eq!(result.len(), 2);
}

#[test]
fn test_empty_directives() {
    let directives: Vec<Directive> = vec![];
    let mut executor = Executor::new(&directives);

    // SELECT on empty directives
    let query = parse("SELECT date, account").unwrap();
    let result = executor.execute(&query).unwrap();
    assert!(result.is_empty());

    // BALANCES on empty directives
    let query = parse("BALANCES").unwrap();
    let result = executor.execute(&query).unwrap();
    assert!(result.is_empty());
}

#[test]
fn test_comparison_operators() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Less than comparison on dates
    let query = parse("SELECT date WHERE date < 2024-01-16").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 2); // First transaction postings

    // Greater than comparison on year
    let query = parse("SELECT date WHERE year > 2023").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 4); // All 2024 postings

    // Equality comparison on day
    let query = parse("SELECT account WHERE day = 15").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 2); // First transaction postings (Jan 15)
}

#[test]
fn test_logical_operators() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // AND operator
    let query = parse("SELECT account WHERE account ~ \"Expenses\" AND day > 14").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 2); // Expense postings on Jan 15 and 16

    // OR operator
    let query = parse("SELECT account WHERE day = 15 OR day = 16").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 4); // All postings (both days)
}

#[test]
fn test_arithmetic_expressions() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Negation on integer
    let query = parse("SELECT -day WHERE day = 15").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 2);
    // Day 15 negated should be -15
    for row in &result.rows {
        if let Value::Integer(n) = &row[0] {
            assert_eq!(*n, -15);
        }
    }
}

#[test]
fn test_arithmetic_overflow_yields_null_not_panic() {
    // Regression (found by the `fuzz_query_execute` fuzzer): BQL `+`/`-`/`*` on
    // values exceeding rust_decimal's 96-bit range used to panic
    // ("Multiplication overflowed") instead of yielding NULL like div-by-zero.
    // `arithmetic_op` now uses the checked operators, so overflow → NULL.
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);
    // A single overflowing operation yields NULL (like div-by-zero).
    for q in [
        "SELECT 59999999999000999999990009 * 9999999",
        "SELECT 79228162514264337593543950335 + 79228162514264337593543950335",
        "SELECT 0 - 79228162514264337593543950335 - 79228162514264337593543950335",
    ] {
        let result = executor.execute(&parse(q).unwrap()).unwrap();
        assert!(
            result.rows.iter().all(|r| r[0] == Value::Null),
            "overflow should yield NULL, not panic, for: {q}"
        );
    }
    // The exact crash input the fuzzer minimized. Here the overflowing `*`
    // yields NULL which then propagates into further arithmetic, producing a
    // graceful Type error rather than NULL — the point of this regression is
    // only that execution must not PANIC (a `rust_decimal` overflow panic would
    // abort this test). Ok or Err are both acceptable.
    let _ = executor.execute(
        &parse("SELECT -899990000999900000+59999999999000999999990009*9999999/99").unwrap(),
    );
}

#[test]
fn test_first_last_aggregates() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // FIRST aggregate
    let query = parse("SELECT FIRST(date)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 1);
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 15)));

    // LAST aggregate
    let query = parse("SELECT LAST(date)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.len(), 1);
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 16)));
}

#[test]
fn test_wildcard_select() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // SELECT * returns all postings with expanded column names
    let query = parse("SELECT *").unwrap();
    let result = executor.execute(&query).unwrap();

    // Wildcard expands to default column names (fixes issue #577), bean-query's
    // postings wildcard (#2829)
    assert_eq!(
        result.columns,
        vec!["date", "flag", "payee", "narration", "position"]
    );
    // Each row has expanded values matching the column names
    assert_eq!(result.len(), 4);
    assert_eq!(result.rows[0].len(), 5);
}

#[test]
fn test_wildcard_alias_rejected() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // SELECT * AS alias should fail - wildcard expands to multiple columns
    let query = parse("SELECT * AS data").unwrap();
    let result = executor.execute(&query);

    assert!(result.is_err());
    let err = result.unwrap_err();
    assert!(
        err.to_string().contains("Cannot alias wildcard"),
        "Expected wildcard alias error, got: {err}"
    );
}

#[test]
fn test_query_result_methods() {
    let mut result = QueryResult::new(vec!["col1".to_string(), "col2".to_string()]);

    // Initially empty
    assert!(result.is_empty());
    assert_eq!(result.len(), 0);

    // Add rows
    result.add_row(vec![Value::Integer(1), Value::String("a".to_string())]);
    assert!(!result.is_empty());
    assert_eq!(result.len(), 1);

    result.add_row(vec![Value::Integer(2), Value::String("b".to_string())]);
    assert_eq!(result.len(), 2);
}

#[test]
fn test_type_cast_functions() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test INT function
    let query = parse("SELECT int(5.7)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Integer(5));

    // Test DECIMAL function
    let query = parse("SELECT decimal(42)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Number(dec!(42)));

    // Test STR function
    let query = parse("SELECT str(123)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("123".to_string()));

    // Test BOOL function
    let query = parse("SELECT bool(1)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Boolean(true));

    let query = parse("SELECT bool(0)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Boolean(false));
}

/// Test that type casting functions work in aggregate context (issue #630).
#[test]
fn test_type_casting_in_aggregate_context() {
    let txn1 = Transaction::new(date(2024, 1, 15), "Item 1")
        .with_flag('*')
        .with_synthesized_posting(Posting::new("Expenses:Food", Amount::new(dec!(10), "USD")))
        .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-10), "USD")));

    let txn2 = Transaction::new(date(2024, 1, 16), "Item 2")
        .with_flag('*')
        .with_synthesized_posting(Posting::new("Expenses:Food", Amount::new(dec!(20), "USD")))
        .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-20), "USD")));

    let directives = vec![Directive::Transaction(txn1), Directive::Transaction(txn2)];
    let mut executor = Executor::new(&directives);

    // Test STR wrapping an aggregate - this was the issue in #630
    // Each account has 2 postings summed: Expenses:Food = 30, Assets:Cash = -30
    let query =
        parse("SELECT account, str(sum(number(units))) GROUP BY account ORDER BY account").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows.len(), 2);
    // Verify actual string values
    assert_eq!(result.rows[0][0], Value::String("Assets:Cash".to_string()));
    assert_eq!(result.rows[0][1], Value::String("-30".to_string()));
    assert_eq!(
        result.rows[1][0],
        Value::String("Expenses:Food".to_string())
    );
    assert_eq!(result.rows[1][1], Value::String("30".to_string()));

    // Test INT in aggregate context - verify truncation works
    let query =
        parse("SELECT account, int(sum(number(units))) GROUP BY account ORDER BY account").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][1], Value::Integer(-30));
    assert_eq!(result.rows[1][1], Value::Integer(30));

    // Test DECIMAL in aggregate context - verify count conversion
    let query =
        parse("SELECT account, decimal(count(*)) GROUP BY account ORDER BY account").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][1], Value::Number(dec!(2))); // 2 postings per account
    assert_eq!(result.rows[1][1], Value::Number(dec!(2)));

    // Test BOOL in aggregate context - count > 0 should be true
    let query = parse("SELECT account, bool(count(*)) GROUP BY account ORDER BY account").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][1], Value::Boolean(true));
    assert_eq!(result.rows[1][1], Value::Boolean(true));
}

/// Test INT truncation behavior with decimals.
#[test]
fn test_int_truncation() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test INT truncates toward zero (not floor/ceil)
    let query = parse("SELECT int(5.7)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Integer(5));

    let query = parse("SELECT int(-5.7)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Integer(-5));

    let query = parse("SELECT int(0.999)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Integer(0));
}

/// Test type casting error cases.
#[test]
fn test_type_casting_errors() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // INT with non-numeric string should error
    let query = parse("SELECT int('not-a-number')").unwrap();
    let result = executor.execute(&query);
    assert!(result.is_err());
    assert!(
        result
            .unwrap_err()
            .to_string()
            .contains("cannot parse 'not-a-number'")
    );

    // DECIMAL with invalid string should error
    let query = parse("SELECT decimal('invalid')").unwrap();
    let result = executor.execute(&query);
    assert!(result.is_err());
    assert!(result.unwrap_err().to_string().contains("cannot parse"));

    // BOOL with unrecognized string should error
    let query = parse("SELECT bool('maybe')").unwrap();
    let result = executor.execute(&query);
    assert!(result.is_err());
    assert!(result.unwrap_err().to_string().contains("cannot parse"));
}

#[test]
fn test_meta_functions() {
    // Create directives with metadata
    let mut txn_meta: Metadata = Metadata::default();
    txn_meta.insert(
        "source".to_string(),
        MetaValue::String("bank_import".to_string()),
    );

    let mut posting_meta: Metadata = Metadata::default();
    posting_meta.insert(
        "category".to_string(),
        MetaValue::String("food".to_string()),
    );

    let txn = Transaction {
        date: date(2024, 1, 15),
        flag: '*',
        payee: Some("Coffee Shop".into()),
        narration: "Coffee".into(),
        extras: rustledger_core::TransactionExtras::new(),
        meta: txn_meta.into(),
        postings: vec![
            rustledger_core::Spanned::synthesized(Posting {
                account: "Expenses:Food".into(),
                units: Some(rustledger_core::IncompleteAmount::Complete(Amount::new(
                    dec!(5),
                    "USD",
                ))),
                cost: None,
                price: None,
                flag: None,
                meta: posting_meta.into(),
                comments: rustledger_core::PostingComments::new(),
                booking: Default::default(),
                solved: rustledger_core::SolvedNumbers::NONE,
            }),
            rustledger_core::Spanned::synthesized(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-5), "USD"),
            )),
        ],
    };

    let directives = vec![Directive::Transaction(txn)];
    let mut executor = Executor::new(&directives);

    // Test META (posting metadata)
    let query = parse("SELECT meta('category') WHERE account ~ 'Expenses'").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("food".to_string()));

    // Test ENTRY_META (transaction metadata)
    let query = parse("SELECT entry_meta('source') WHERE account ~ 'Expenses'").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("bank_import".to_string()));

    // Test ANY_META (falls back to txn meta when posting meta missing)
    let query = parse("SELECT any_meta('source') WHERE account ~ 'Expenses'").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("bank_import".to_string()));

    // Test ANY_META (uses posting meta when available)
    let query = parse("SELECT any_meta('category') WHERE account ~ 'Expenses'").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("food".to_string()));

    // Test missing meta returns NULL
    let query = parse("SELECT meta('nonexistent') WHERE account ~ 'Expenses'").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Null);
}

#[test]
fn test_getitem_meta_eager_path_postings() {
    // Regression: getitem(meta, key) errored in the eager / `#postings`
    // path (only the per-row/lazy path handled metadata). `FROM #postings`
    // routes the function through `evaluate_function_on_values`.
    let mut posting_meta: Metadata = Metadata::default();
    posting_meta.insert(
        "category".to_string(),
        MetaValue::String("food".to_string()),
    );
    let txn = Transaction {
        date: date(2024, 1, 15),
        flag: '*',
        payee: None,
        narration: "Coffee".into(),
        extras: rustledger_core::TransactionExtras::new(),
        meta: Default::default(),
        postings: vec![
            rustledger_core::Spanned::synthesized(Posting {
                account: "Expenses:Food".into(),
                units: Some(rustledger_core::IncompleteAmount::Complete(Amount::new(
                    dec!(5),
                    "USD",
                ))),
                cost: None,
                price: None,
                flag: None,
                meta: posting_meta.into(),
                comments: rustledger_core::PostingComments::new(),
                booking: Default::default(),
                solved: rustledger_core::SolvedNumbers::NONE,
            }),
            rustledger_core::Spanned::synthesized(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-5), "USD"),
            )),
        ],
    };
    let directives = vec![Directive::Transaction(txn)];
    let mut executor = Executor::new(&directives);
    let query = parse("SELECT getitem(meta, 'category') FROM #postings WHERE account ~ 'Expenses'")
        .unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("food".to_string()));
}

/// After the dual-eval-path collapse, the `#postings` / subquery front-end
/// (`evaluate_subquery_expr`) routes function calls through the same registry
/// as top-level queries, so it inherits the extended-date functions (previously
/// `UnknownFunction` there) and the reconciled function bodies. The META
/// interception must still run first (covered by the getitem-meta test above).
#[test]
fn test_unified_registry_reaches_postings_subquery_path() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Extended-date function (DATE + DATE_ADD) in the #postings path — errored
    // `UnknownFunction` here before the registry was unified.
    let result = executor
        .execute(&parse("SELECT date_add(DATE('2024-01-15'), 1) FROM #postings").unwrap())
        .unwrap();
    assert!(!result.rows.is_empty(), "#postings produced no rows");
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 16)));

    // Reconciled MAXWIDTH (Python textwrap.shorten) in the #postings path —
    // the eager registry previously did naive truncation here.
    let result = executor
        .execute(&parse("SELECT maxwidth('hello world', 8) FROM #postings").unwrap())
        .unwrap();
    assert!(!result.rows.is_empty(), "#postings produced no rows");
    assert_eq!(result.rows[0][0], Value::String("[...]".to_string()));
}

#[test]
fn test_integer_modulo_floored_sign() {
    // Integer `%` uses Python floored modulo (sign follows the divisor);
    // decimal `%` stays truncated (matching Python `Decimal`).
    let directives = vec![Directive::Transaction(
        Transaction::new(date(2024, 1, 1), "x")
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(1), "USD"))),
    )];
    let mut executor = Executor::new(&directives);
    for (q, expected) in [
        ("-5 % 3", 1i64),
        ("5 % -3", -1),
        ("-7 % 4", 1),
        ("7 % -4", -1),
    ] {
        let r = executor
            .execute(&parse(&format!("SELECT {q}")).unwrap())
            .unwrap();
        assert_eq!(r.rows[0][0], Value::Integer(expected), "for {q}");
    }
    // Decimal modulo is unchanged (truncated).
    let r = executor
        .execute(&parse("SELECT -5.0 % 3").unwrap())
        .unwrap();
    assert_eq!(r.rows[0][0], Value::Number(dec!(-2)));
}

#[test]
fn test_convert_function() {
    // Create directives with price information
    let price = rustledger_core::Price {
        date: date(2024, 1, 1),
        currency: "EUR".into(),
        amount: Amount::new(dec!(1.10), "USD"),
        meta: Default::default(),
    };

    let txn = Transaction::new(date(2024, 1, 15), "Test")
        .with_flag('*')
        .with_synthesized_posting(Posting::new("Assets:Euro", Amount::new(dec!(100), "EUR")))
        .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-110), "USD")));

    let directives = vec![Directive::Price(price), Directive::Transaction(txn)];
    let mut executor = Executor::new(&directives);

    // Test CONVERT with amount
    let query = parse("SELECT convert(position, 'USD') WHERE account ~ 'Euro'").unwrap();
    let result = executor.execute(&query).unwrap();
    // 100 EUR × 1.10 = 110 USD
    match &result.rows[0][0] {
        Value::Amount(a) => {
            assert_eq!(a.number, dec!(110));
            assert_eq!(a.currency.as_ref(), "USD");
        }
        _ => panic!("Expected Amount, got {:?}", result.rows[0][0]),
    }
}

/// `date ± n` takes a whole number of days on either side of `+`, and
/// `date - date` counts the days between them (#2324). bean-query answers all
/// of these; rledger used to refuse them and offer `date_add` / `interval`
/// instead.
#[test]
fn test_date_day_arithmetic_operators() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    for (q, expected) in [
        (
            "SELECT date('2026-07-01') + 365",
            Value::Date(date(2027, 7, 1)),
        ),
        (
            "SELECT 365 + date('2026-07-01')",
            Value::Date(date(2027, 7, 1)),
        ),
        (
            "SELECT date('2026-07-01') - 365",
            Value::Date(date(2025, 7, 1)),
        ),
        // A whole-valued decimal names a whole number of days. bean-query
        // refuses this one (`add(date, decimal)`); answering it loses nothing.
        (
            "SELECT date('2026-07-01') + 30.0",
            Value::Date(date(2026, 7, 31)),
        ),
        // The same answer `date_diff` gives, by construction.
        (
            "SELECT date('2026-07-01') - date('2026-06-01')",
            Value::Integer(30),
        ),
    ] {
        let query = parse(q).unwrap();
        let result = executor.execute(&query).unwrap();
        assert_eq!(result.rows[0][0], expected, "{q}");
    }
}

/// The shapes that stay errors: a date has day resolution, so a fraction has
/// no answer to give, and `n - date` is not a date (#2324).
#[test]
fn test_date_day_arithmetic_refuses_what_it_should() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    for q in [
        "SELECT date('2026-07-01') + 0.5",
        "SELECT date('2026-07-01') - 0.5",
        "SELECT 365 - date('2026-07-01')",
        "SELECT date('2026-07-01') + date('2026-06-01')",
    ] {
        let query = parse(q).unwrap();
        assert!(
            executor.execute(&query).is_err(),
            "{q} must be refused, not guessed at"
        );
    }
}

/// `DATE_ADD` truncated a fractional day count: `0.5` added no days at all and
/// `1.9` added one, silently. It now refuses, by the same rule the operator
/// uses, and still takes a whole-valued decimal (#2324).
#[test]
fn test_date_add_refuses_a_fractional_day_count() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    for q in [
        "SELECT date_add(date('2026-07-01'), 0.5)",
        "SELECT date_add(date('2026-07-01'), 1.9)",
    ] {
        let query = parse(q).unwrap();
        assert!(executor.execute(&query).is_err(), "{q} must be refused");
    }

    let query = parse("SELECT date_add(date('2026-07-01'), 30.0)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2026, 7, 31)));
}

#[test]
fn test_date_functions() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test DATE construction from string
    let query = parse("SELECT date('2024-06-15')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 6, 15)));

    // Test DATE construction from components
    let query = parse("SELECT date(2024, 6, 15)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 6, 15)));

    // Test DATE_DIFF
    let query = parse("SELECT date_diff(date('2024-01-20'), date('2024-01-15'))").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Integer(5));

    // Test DATE_ADD
    let query = parse("SELECT date_add(date('2024-01-15'), 10)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 25)));

    // Test DATE_TRUNC year
    let query = parse("SELECT date_trunc('year', date('2024-06-15'))").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 1)));

    // Test DATE_TRUNC month
    let query = parse("SELECT date_trunc('month', date('2024-06-15'))").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 6, 1)));

    // Test DATE_PART
    let query = parse("SELECT date_part('month', date('2024-06-15'))").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Integer(6));

    // Test PARSE_DATE with custom format
    let query = parse("SELECT parse_date('15/06/2024', '%d/%m/%Y')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 6, 15)));

    // Test DATE_BIN with day stride
    let query = parse("SELECT date_bin('7 days', date('2024-01-15'), date('2024-01-01'))").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 15))); // 15 is 14 days from 1, so bucket starts at 15

    // Test DATE_BIN with week stride
    let query = parse("SELECT date_bin('1 week', date('2024-01-20'), date('2024-01-01'))").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 15))); // Week 3 starts at day 15

    // Test DATE_BIN with month stride
    let query =
        parse("SELECT date_bin('1 month', date('2024-06-15'), date('2024-01-01'))").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 6, 1))); // June bucket

    // Test DATE_BIN with year stride
    let query = parse("SELECT date_bin('1 year', date('2024-06-15'), date('2020-01-01'))").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 1, 1))); // 2024 bucket
}

#[test]
fn test_string_functions_extended() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test GREP - returns matched portion
    let query = parse("SELECT grep('Ex[a-z]+', 'Hello Expenses World')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("Expenses".to_string()));

    // Test GREP - no match returns NULL
    let query = parse("SELECT grep('xyz', 'Hello World')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Null);

    // Test GREPN - capture group (using [0-9] since \d is not escaped in BQL strings)
    let query = parse("SELECT grepn('([0-9]+)-([0-9]+)', '2024-01', 1)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("2024".to_string()));

    // Test SUBST - substitution
    let query = parse("SELECT subst('-', '/', '2024-01-15')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("2024/01/15".to_string()));

    // Test SPLITCOMP
    let query = parse("SELECT splitcomp('a:b:c', ':', 1)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("b".to_string()));

    // Test JOINSTR
    let query = parse("SELECT joinstr('hello', 'world')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("hello,world".to_string()));

    // Test MAXWIDTH - no truncation needed
    let query = parse("SELECT maxwidth('hello', 10)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("hello".to_string()));

    // Test MAXWIDTH - textwrap.shorten: neither word fits with the " [...]"
    // placeholder in width 8, so it collapses to the placeholder alone.
    let query = parse("SELECT maxwidth('hello world', 8)").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("[...]".to_string()));

    // JOINSTR skips NULL args (does not stringify them as "NULL") — a path that
    // the dual-eval collapse must preserve from the former lazy `eval_joinstr`.
    let query = parse("SELECT joinstr('a', NULL, 'b')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("a,b".to_string()));
}

#[test]
fn test_inventory_functions() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test EMPTY on sum of position (sum across all postings may cancel out)
    // Use a filter to get non-canceling positions
    let query = parse("SELECT empty(sum(position)) WHERE account ~ 'Assets'").unwrap();
    let result = executor.execute(&query).unwrap();
    // Should be a boolean (the actual value depends on sample data)
    assert!(matches!(result.rows[0][0], Value::Boolean(_)));

    // Test EMPTY with null returns true
    // (null handling is already tested in the function)

    // Test POSSIGN with debit account (Assets) - no sign change
    let query = parse("SELECT possign(100, 'Assets:Bank')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Number(rust_decimal::Decimal::from(100))
    );

    // Test POSSIGN with credit account (Income) - sign is negated
    let query = parse("SELECT possign(100, 'Income:Salary')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Number(rust_decimal::Decimal::from(-100))
    );

    // Test POSSIGN with Expenses (debit normal) - no sign change
    let query = parse("SELECT possign(50, 'Expenses:Food')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Number(rust_decimal::Decimal::from(50))
    );

    // Test POSSIGN with Liabilities (credit normal) - sign is negated
    let query = parse("SELECT possign(200, 'Liabilities:CreditCard')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Number(rust_decimal::Decimal::from(-200))
    );

    // Test POSSIGN with Equity (credit normal) - sign is negated
    let query = parse("SELECT possign(300, 'Equity:OpeningBalances')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Number(rust_decimal::Decimal::from(-300))
    );
}

#[test]
fn test_account_meta_functions() {
    use rustledger_core::{Close, Metadata, Open};

    // Create directives with Open/Close
    let mut open_meta = Metadata::default();
    open_meta.insert(
        "category".to_string(),
        MetaValue::String("checking".to_string()),
    );

    let directives = vec![
        Directive::Open(Open {
            date: date(2020, 1, 1),
            account: "Assets:Bank:Checking".into(),
            currencies: vec![],
            booking: None,
            meta: open_meta.into(),
        }),
        Directive::Open(Open::new(date(2020, 2, 15), "Expenses:Food")),
        Directive::Close(Close::new(date(2024, 12, 31), "Assets:Bank:Checking")),
        // A transaction to have postings for the query context
        Directive::Transaction(
            Transaction::new(date(2024, 1, 15), "Coffee")
                .with_synthesized_posting(Posting::new(
                    "Expenses:Food",
                    Amount::new(dec!(5.00), "USD"),
                ))
                .with_synthesized_posting(Posting::new(
                    "Assets:Bank:Checking",
                    Amount::new(dec!(-5.00), "USD"),
                )),
        ),
    ];

    let mut executor = Executor::new(&directives);

    // Test OPEN_DATE - account with open directive
    let query = parse("SELECT open_date('Assets:Bank:Checking')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2020, 1, 1)));

    // Test CLOSE_DATE - account with close directive
    let query = parse("SELECT close_date('Assets:Bank:Checking')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Date(date(2024, 12, 31)));

    // Test OPEN_DATE - account without close directive
    let query = parse("SELECT close_date('Expenses:Food')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Null);

    // Test OPEN_META - get metadata from open directive
    let query = parse("SELECT open_meta('Assets:Bank:Checking', 'category')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::String("checking".to_string()));

    // Test OPEN_META - non-existent key
    let query = parse("SELECT open_meta('Assets:Bank:Checking', 'nonexistent')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Null);

    // Test with non-existent account
    let query = parse("SELECT open_date('NonExistent:Account')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Null);
}

#[test]
fn test_source_location_columns_return_null_without_sources() {
    // When using the regular constructor (without source location support),
    // the filename, lineno, and location columns should return Null
    let directives = vec![Directive::Transaction(Transaction {
        date: rustledger_core::naive_date(2024, 1, 15).unwrap(),
        flag: '*',
        payee: Some("Test".into()),
        narration: "Test transaction".into(),
        extras: rustledger_core::TransactionExtras::new(),
        meta: Default::default(),
        postings: vec![
            rustledger_core::Spanned::synthesized(Posting::new(
                "Assets:Bank",
                Amount::new(dec!(100), "USD"),
            )),
            rustledger_core::Spanned::synthesized(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(-100), "USD"),
            )),
        ],
    })];

    let mut executor = Executor::new(&directives);

    // Test filename column returns Null
    let query = parse("SELECT filename").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Null);

    // Test lineno column returns Null
    let query = parse("SELECT lineno").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Null);

    // Test location column returns Null
    let query = parse("SELECT location").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Null);
}

#[test]
fn test_source_location_columns_with_sources() {
    use rustledger_loader::{SourceMap, SourceText};
    use rustledger_parser::Spanned;

    // Create a source map with a test file
    let mut source_map = SourceMap::new();
    let source: SourceText =
        "2024-01-15 * \"Test\"\n  Assets:Bank  100 USD\n  Expenses:Food".into();
    let file_id = source_map.add_file("test.beancount".into(), source);

    // Create a spanned directive
    let txn = Transaction {
        date: rustledger_core::naive_date(2024, 1, 15).unwrap(),
        flag: '*',
        payee: Some("Test".into()),
        narration: "Test transaction".into(),
        extras: rustledger_core::TransactionExtras::new(),
        meta: Default::default(),
        postings: vec![
            rustledger_core::Spanned::synthesized(Posting::new(
                "Assets:Bank",
                Amount::new(dec!(100), "USD"),
            )),
            rustledger_core::Spanned::synthesized(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(-100), "USD"),
            )),
        ],
    };

    let spanned_directives = vec![Spanned {
        value: Directive::Transaction(txn),
        span: rustledger_parser::Span::new(0, 50),
        file_id: file_id as u16,
    }];

    let mut executor = Executor::new_with_sources(&spanned_directives, &source_map);

    // Test filename column returns the file path
    let query = parse("SELECT filename").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::String("test.beancount".to_string())
    );

    // Test lineno column returns line number
    let query = parse("SELECT lineno").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(result.rows[0][0], Value::Integer(1));

    // `location` is `filename:lineno:`, with the trailing colon bean-query
    // prints (#2825).
    let query = parse("SELECT location").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::String("test.beancount:1:".to_string())
    );
}

/// Regression: `JOURNAL` must iterate the directive source that is actually
/// populated. Under `new_with_sources` (the CLI / LSP path) `self.directives`
/// is empty and the data lives in `spanned_directives`; `execute_journal`
/// read the empty `self.directives` directly and returned **zero rows**,
/// regressing BQL `JOURNAL` compatibility 93%→77%. Now routed through
/// `resolved_directives()` (like `SELECT`/`PRINT`/`BALANCES`).
#[test]
fn test_journal_via_source_mapped_executor_returns_rows() {
    use rustledger_loader::{SourceMap, SourceText};
    use rustledger_parser::{Span, Spanned};

    let mut source_map = SourceMap::new();
    let source: SourceText =
        "2024-01-15 * \"Lunch\"\n  Assets:Cash  -12.00 USD\n  Expenses:Food  12.00 USD".into();
    let file_id = source_map.add_file("test.beancount".into(), source);

    let txn = Transaction {
        date: rustledger_core::naive_date(2024, 1, 15).unwrap(),
        flag: '*',
        payee: None,
        narration: "Lunch".into(),
        extras: rustledger_core::TransactionExtras::new(),
        meta: Default::default(),
        postings: vec![
            rustledger_core::Spanned::synthesized(Posting::new(
                "Assets:Cash",
                Amount::new(dec!(-12.00), "USD"),
            )),
            rustledger_core::Spanned::synthesized(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(12.00), "USD"),
            )),
        ],
    };
    let spanned_directives = vec![Spanned {
        value: Directive::Transaction(txn),
        span: Span::new(0, 60),
        file_id: file_id as u16,
    }];

    let mut executor = Executor::new_with_sources(&spanned_directives, &source_map);
    let query = parse("JOURNAL 'Assets'").unwrap();
    let result = executor.execute(&query).unwrap();

    // Exactly the Assets:Cash posting — was 0 rows before the fix.
    assert_eq!(
        result.rows.len(),
        1,
        "JOURNAL over a source-mapped executor returned {} rows (expected 1)",
        result.rows.len()
    );
    let account_col = result
        .columns
        .iter()
        .position(|c| c == "account")
        .expect("account column");
    assert_eq!(
        result.rows[0][account_col],
        Value::String("Assets:Cash".to_string())
    );
}

/// The system-table builders (BALANCES / #commodities / #events / …) and the
/// directive walks all route through `resolved_directives`, so they must see
/// the directives under `new_with_sources` (where they live in
/// `spanned_directives`, not `directives`) — the JOURNAL bug class. Run
/// a refactored system table (`#entries` — one row per directive, built by
/// `build_entries_table`) over a source-mapped executor and confirm it sees
/// the directives.
#[test]
fn test_system_table_via_source_mapped_executor() {
    use rustledger_parser::{Span, Spanned};

    let directives = sample_directives();
    let spanned: Vec<Spanned<Directive>> = directives
        .iter()
        .map(|d| Spanned {
            value: d.clone(),
            span: Span::new(0, 1),
            file_id: 0,
        })
        .collect();
    let source_map = rustledger_loader::SourceMap::new();
    let mut executor = Executor::new_with_sources(&spanned, &source_map);

    // `#entries` lists every directive; one of the builders collapsed onto
    // `resolved_directives` in this PR. Under `new_with_sources` the
    // directives live in `spanned_directives`, so a builder that read
    // `self.directives` directly would return zero rows here.
    let result = executor
        .execute(&parse("SELECT type FROM #entries").unwrap())
        .expect("#entries query");
    assert_eq!(
        result.len(),
        directives.len(),
        "#entries via a source-mapped executor returned {} rows (expected {}, one per directive)",
        result.len(),
        directives.len()
    );
}

#[test]
fn test_per_posting_source_location() {
    use rustledger_loader::{SourceMap, SourceText};
    use rustledger_parser::{Span, Spanned};

    // Line 1: header, line 2: Assets:Bank, line 3: Expenses:Food.
    let source: SourceText =
        "2024-01-15 * \"Test\"\n  Assets:Bank  100 USD\n  Expenses:Food  -100 USD".into();
    let mut source_map = SourceMap::new();
    let file_id = source_map.add_file("test.beancount".into(), source) as u16;

    // Postings carry their OWN (non-synthesized) spans: offset 20 = line 2,
    // offset 43 = line 3.
    let txn = Transaction {
        date: rustledger_core::naive_date(2024, 1, 15).unwrap(),
        flag: '*',
        payee: Some("Test".into()),
        narration: "Test".into(),
        extras: rustledger_core::TransactionExtras::new(),
        meta: Default::default(),
        postings: vec![
            Spanned {
                value: Posting::new("Assets:Bank", Amount::new(dec!(100), "USD")),
                span: Span::new(20, 42),
                file_id,
            },
            Spanned {
                value: Posting::new("Expenses:Food", Amount::new(dec!(-100), "USD")),
                span: Span::new(43, 67),
                file_id,
            },
        ],
    };
    let spanned = vec![Spanned {
        value: Directive::Transaction(txn),
        span: Span::new(0, 67),
        file_id,
    }];
    let mut executor = Executor::new_with_sources(&spanned, &source_map);

    // Default path: each posting reports its OWN line (2, 3), not the
    // transaction's line (1).
    let result = executor
        .execute(&parse("SELECT lineno, account").unwrap())
        .unwrap();
    assert_eq!(result.rows[0][0], Value::Integer(2));
    assert_eq!(result.rows[1][0], Value::Integer(3));

    // `#postings` table path resolves per-posting too.
    let result = executor
        .execute(&parse("SELECT lineno FROM #postings").unwrap())
        .unwrap();
    assert_eq!(result.rows[0][0], Value::Integer(2));
    assert_eq!(result.rows[1][0], Value::Integer(3));
}

#[test]
fn test_meta_includes_source_location() {
    use rustledger_loader::{SourceMap, SourceText};
    use rustledger_parser::{Span, Spanned};

    let source: SourceText =
        "2024-01-15 * \"Test\"\n  Assets:Bank  100 USD\n  Expenses:Food  -100 USD".into();
    let mut source_map = SourceMap::new();
    let file_id = source_map.add_file("test.beancount".into(), source) as u16;

    // Posting 1 (line 2) carries a user `category` key; posting 2 (line 3)
    // has none.
    let mut p1_meta = Metadata::default();
    p1_meta.insert(
        "category".to_string(),
        MetaValue::String("food".to_string()),
    );
    let txn = Transaction {
        date: rustledger_core::naive_date(2024, 1, 15).unwrap(),
        flag: '*',
        payee: Some("Test".into()),
        narration: "Test".into(),
        extras: rustledger_core::TransactionExtras::new(),
        meta: Default::default(),
        postings: vec![
            Spanned {
                value: Posting {
                    account: "Assets:Bank".into(),
                    units: Some(rustledger_core::IncompleteAmount::Complete(Amount::new(
                        dec!(100),
                        "USD",
                    ))),
                    cost: None,
                    price: None,
                    flag: None,
                    meta: p1_meta.into(),
                    comments: rustledger_core::PostingComments::new(),
                    booking: Default::default(),
                    solved: rustledger_core::SolvedNumbers::NONE,
                },
                span: Span::new(20, 42),
                file_id,
            },
            Spanned {
                value: Posting::new("Expenses:Food", Amount::new(dec!(-100), "USD")),
                span: Span::new(43, 67),
                file_id,
            },
        ],
    };
    let spanned = vec![Spanned {
        value: Directive::Transaction(txn),
        span: Span::new(0, 67),
        file_id,
    }];
    let mut executor = Executor::new_with_sources(&spanned, &source_map);

    // meta() exposes synthetic filename/lineno per posting. (lineno is a
    // true Integer — matching the dedicated `lineno` column and beanquery's
    // integer lineno.)
    let r = executor
        .execute(&parse("SELECT meta('filename'), meta('lineno')").unwrap())
        .unwrap();
    assert_eq!(r.rows[0][0], Value::String("test.beancount".to_string()));
    assert_eq!(r.rows[0][1], Value::Integer(2));
    assert_eq!(r.rows[1][1], Value::Integer(3));

    // entry_meta uses the ENTRY (directive) line, not the posting's.
    let r = executor
        .execute(&parse("SELECT entry_meta('lineno')").unwrap())
        .unwrap();
    assert_eq!(r.rows[0][0], Value::Integer(1));

    // A user meta key still resolves and takes precedence.
    let r = executor
        .execute(&parse("SELECT meta('category') WHERE account ~ 'Bank'").unwrap())
        .unwrap();
    assert_eq!(r.rows[0][0], Value::String("food".to_string()));

    // The full meta column is augmented; getitem over it (and via #postings)
    // sees the synthetic keys as integers.
    let r = executor
        .execute(&parse("SELECT getitem(meta, 'lineno') FROM #postings").unwrap())
        .unwrap();
    assert_eq!(r.rows[0][0], Value::Integer(2));
    assert_eq!(r.rows[1][0], Value::Integer(3));
}

#[test]
fn test_postings_balance_excludes_filtered_commodities() {
    // Regression: `balance` in the #postings path accumulated over ALL
    // postings (pre-WHERE), so a stock leg leaked into a cash-account
    // balance. It must be a running total over WHERE-surviving rows only,
    // in entry order.
    let p = |account: &str, n, currency: &str| {
        rustledger_core::Spanned::synthesized(Posting::new(account, Amount::new(n, currency)))
    };
    let txn = |d, postings| {
        Directive::Transaction(Transaction {
            date: d,
            flag: '*',
            payee: None,
            narration: "t".into(),
            extras: rustledger_core::TransactionExtras::new(),
            meta: Default::default(),
            postings,
        })
    };
    let directives = vec![
        txn(
            date(2020, 1, 2),
            vec![
                p("Assets:Bank", dec!(5000), "USD"),
                p("Income:Salary", dec!(-5000), "USD"),
            ],
        ),
        txn(
            date(2020, 1, 3),
            vec![
                p("Assets:Stock", dec!(10), "AAPL"),
                p("Assets:Bank", dec!(-1000), "USD"),
            ],
        ),
        txn(
            date(2020, 1, 4),
            vec![
                p("Assets:Bank", dec!(2000), "USD"),
                p("Income:Salary", dec!(-2000), "USD"),
            ],
        ),
    ];
    let mut executor = Executor::new(&directives);
    let result = executor
        .execute(
            &parse(
                "SELECT getitem(balance, 'USD'), getitem(balance, 'AAPL') \
                     FROM #postings WHERE account = 'Assets:Bank' ORDER BY date",
            )
            .unwrap(),
        )
        .unwrap();
    assert_eq!(result.rows.len(), 3);
    let usd = |n| Value::Amount(Amount::new(n, "USD"));
    assert_eq!(result.rows[0][0], usd(dec!(5000)));
    assert_eq!(result.rows[1][0], usd(dec!(4000)));
    assert_eq!(result.rows[2][0], usd(dec!(6000)));
    // The AAPL leg (Assets:Stock, filtered out by WHERE) must NOT leak into
    // the cash balance — getitem returns NULL for a zero/absent commodity.
    assert_eq!(result.rows[0][1], Value::Null);
    assert_eq!(result.rows[1][1], Value::Null);
    assert_eq!(result.rows[2][1], Value::Null);

    // The bare `balance` column must be recomputed the same way.
    let result = executor
        .execute(
            &parse(
                "SELECT date, balance FROM #postings WHERE account = 'Assets:Bank' ORDER BY date",
            )
            .unwrap(),
        )
        .unwrap();
    let bal_col = result
        .columns
        .iter()
        .position(|c| c == "balance")
        .expect("balance column present");
    for row in &result.rows {
        if let Value::Inventory(inv) = &row[bal_col] {
            assert!(
                inv.units("AAPL").is_zero(),
                "the balance column must not leak the filtered AAPL leg"
            );
        } else {
            panic!("expected an Inventory in the balance column");
        }
    }
}

#[test]
fn test_interval_function() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test interval with single argument (unit only, count=1)
    let query = parse("SELECT interval('month')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Interval(Interval::of(1, IntervalUnit::Month).unwrap())
    );

    // Test interval with two arguments (count, unit)
    let query = parse("SELECT interval(3, 'day')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Interval(Interval::of(3, IntervalUnit::Day).unwrap())
    );

    // Test interval with negative count
    let query = parse("SELECT interval(-2, 'week')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Interval(Interval::of(-2, IntervalUnit::Week).unwrap())
    );
}

/// The sort order (`ORDER BY`, and the ties `RANK` and window peers take
/// from it) ties two intervals only where they are the same value (#3602).
/// By length alone, a month as 30 days, `1 month` tied `30 days`, and
/// `1 year -1 month` tied `11 months` (bean-query cannot sort intervals at
/// all, and its `relativedelta.__eq__` keeps both pairs apart).
#[test]
fn test_compare_values_for_sort_ties_only_the_same_interval() {
    use std::cmp::Ordering;
    let directives = sample_directives();
    let executor = Executor::new(&directives);
    let iv = |years, months, days| Value::Interval(Interval::new(years, months, days).unwrap());
    let cmp = |a: &Value, b: &Value| executor.compare_values_for_sort(a, b);

    assert_ne!(cmp(&iv(0, 1, 0), &iv(0, 0, 30)), Ordering::Equal);
    assert_ne!(cmp(&iv(1, -1, 0), &iv(0, 11, 0)), Ordering::Equal);
    assert_eq!(cmp(&iv(0, 12, 0), &iv(1, 0, 0)), Ordering::Equal);
    // Roughly by length first.
    assert_eq!(cmp(&iv(0, 0, 29), &iv(0, 1, 0)), Ordering::Less);
    assert_eq!(cmp(&iv(0, 1, 1), &iv(0, 1, 0)), Ordering::Greater);
    assert_eq!(cmp(&iv(1, 0, 0), &iv(0, 11, 30)), Ordering::Greater);
}

#[test]
fn test_date_add_with_interval() {
    let directives = sample_directives();
    let mut executor = Executor::new(&directives);

    // Test date_add with interval
    let query = parse("SELECT date_add(date(2024, 1, 15), interval(1, 'month'))").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Date(rustledger_core::naive_date(2024, 2, 15).unwrap())
    );

    // Test date + interval using binary operator
    let query = parse("SELECT date(2024, 1, 15) + interval(1, 'year')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Date(rustledger_core::naive_date(2025, 1, 15).unwrap())
    );

    // Test date - interval
    let query = parse("SELECT date(2024, 3, 15) - interval(2, 'month')").unwrap();
    let result = executor.execute(&query).unwrap();
    assert_eq!(
        result.rows[0][0],
        Value::Date(rustledger_core::naive_date(2024, 1, 15).unwrap())
    );
}

/// Verify `ast::header_name` renders the way bean-query heads a column.
///
/// Every expectation was read off bean-query 3.x, not derived from a
/// precedence table. That matters: bean-query renders the parse tree
/// FAITHFULLY -- it keeps parentheses the query wrote even where precedence
/// does not need them, and adds none of its own -- so a minimal-parenthesizing
/// printer disagrees with it on `(number > 0) AND (number < 5)`, which was the
/// first thing I tried (#2171).
#[test]
fn test_header_name_matches_bean_query_rendering() {
    fn assert_header(sql: &str, expected: &str) {
        let q = match parse(sql).unwrap() {
            Query::Select(s) => s,
            _ => panic!("expected Select for {sql:?}"),
        };
        assert_eq!(
            crate::ast::header_name(&q.targets[0].expr),
            expected,
            "header_name wrong for {sql:?}"
        );
    }

    // Literals: single-quoted strings, as bean-query writes them.
    assert_header("SELECT 1 FROM #postings", "1");
    assert_header("SELECT 'lit' FROM #postings", "'lit'");
    // ...but double-quoted when the value contains a single quote, so the
    // header stays a well-formed literal rather than the ambiguous
    // `'o'clock'`. Flagged by Copilot review on #2175.
    assert_header("SELECT \"o'clock\" FROM #postings", "\"o'clock\"");

    // No parentheses invented.
    assert_header("SELECT number + 1 FROM #postings", "number + 1");
    assert_header("SELECT number + 1 * 2 FROM #postings", "number + 1 * 2");
    assert_header("SELECT number - 1 - 2 FROM #postings", "number - 1 - 2");

    // Parentheses the query wrote are kept, including unnecessary ones.
    assert_header("SELECT (number + 1) * 2 FROM #postings", "(number + 1) * 2");
    assert_header("SELECT number - (1 - 2) FROM #postings", "number - (1 - 2)");
    assert_header(
        "SELECT (number > 0) AND (number < 5) FROM #postings",
        "(number > 0) AND (number < 5)",
    );
    assert_header("SELECT NOT (number > 0) FROM #postings", "NOT (number > 0)");
    assert_header("SELECT NOT number > 0 FROM #postings", "NOT number > 0");

    // ...except around the whole target, which bean-query drops.
    assert_header("SELECT (number) FROM #postings", "number");
    assert_header("SELECT ((number)) FROM #postings", "number");
    assert_header("SELECT ((number + 1)) FROM #postings", "number + 1");

    // Unary spacing and position: `NOT ` and `-` are prefix, `IS NULL` is
    // postfix. Formatting them uniformly produced `NOT  x` and `IS NULL x`.
    assert_header("SELECT -number FROM #postings", "-number");
    assert_header("SELECT number IS NULL FROM #postings", "number IS NULL");
    assert_header(
        "SELECT number IS NOT NULL FROM #postings",
        "number IS NOT NULL",
    );

    // Function arguments render the same way -- `Display` parenthesized them,
    // so `sum(number + 1)` headed `sum((number + 1))` after #2164.
    assert_header("SELECT sum(number + 1) FROM #postings", "sum(number + 1)");
    assert_header("SELECT length(payee) FROM #postings", "length(payee)");
    assert_header("SELECT count(date) FROM #postings", "count(date)");
    // Nesting in both directions, and the wildcard argument.
    assert_header("SELECT sum(neg(number)) FROM #postings", "sum(neg(number))");
    assert_header(
        "SELECT length(payee) + 1 FROM #postings",
        "length(payee) + 1",
    );
    assert_header("SELECT count(*) FROM #postings", "count(*)");

    // Postfix targets. `expr_to_name` routes these through `Display` rather
    // than here, for the reason in #1800 -- the ORDER BY lookup spells them
    // the `Display` way. The two renderings agree on these shapes, checked
    // against bean-query, so the split is not observable; pinned so it stays
    // that way.
    assert_header("SELECT entry.narration FROM #postings", "entry.narration");
    assert_header("SELECT meta['k'] FROM #postings", "meta['k']");
    assert_header("SELECT entry.meta['k'] FROM #postings", "entry.meta['k']");
}

/// Verify `query_calls_any_function` walks every query part and every
/// expression shape.
///
/// The `#postings` column projection in #2169 hinges on this: the metadata
/// functions read hidden columns the query never names, so a false negative
/// here materializes nothing and `meta('k')` silently returns Null.
///
/// Several shapes below cannot be reached end-to-end through `#postings` --
/// `meta('k') BETWEEN ...` type-errors before it matters, and window
/// functions are rejected with an explicit `FROM #postings` -- so a direct
/// test is the only way to cover those arms.
#[test]
fn test_query_calls_any_function_covers_all_shapes() {
    const METAS: &[&str] = &["META", "ENTRY_META", "ANY_META", "POSTING_META"];

    fn assert_calls(sql: &str, expected: bool) {
        let q = match parse(sql).unwrap() {
            Query::Select(s) => s,
            _ => panic!("expected Select for {sql:?}"),
        };
        assert_eq!(
            query_calls_any_function(&q, METAS),
            expected,
            "query_calls_any_function wrong for {sql:?}"
        );
    }

    // Negative: no metadata call anywhere.
    assert_calls("SELECT account FROM #postings", false);
    assert_calls("SELECT count(account) FROM #postings", false);
    assert_calls("SELECT meta FROM #postings", false);

    // All four dispatched names.
    for f in ["meta", "entry_meta", "any_meta", "posting_meta"] {
        assert_calls(&format!("SELECT {f}('k') FROM #postings"), true);
    }
    // Case-insensitive, like the dispatch itself.
    assert_calls("SELECT META('k') FROM #postings", true);

    // Every clause.
    assert_calls(
        "SELECT account FROM #postings WHERE meta('k') IS NULL",
        true,
    );
    assert_calls("SELECT account FROM #postings GROUP BY meta('k')", true);
    assert_calls("SELECT account FROM #postings ORDER BY meta('k')", true);
    assert_calls(
        "SELECT account, count(account) FROM #postings GROUP BY account HAVING meta('k') IS NULL",
        true,
    );

    // Nested expression shapes, including the ones unreachable end-to-end.
    assert_calls("SELECT length(meta('k')) FROM #postings", true);
    assert_calls(
        "SELECT account FROM #postings WHERE (meta('k')) IS NULL",
        true,
    );
    assert_calls(
        "SELECT account FROM #postings WHERE NOT (meta('k') IS NULL)",
        true,
    );
    assert_calls(
        "SELECT account FROM #postings WHERE meta('k') IN ('a', 'b')",
        true,
    );
    assert_calls(
        "SELECT account FROM #postings WHERE meta('k') BETWEEN 'a' AND 'z'",
        true,
    );
    assert_calls(
        "SELECT account FROM #postings WHERE account = 'x' OR meta('k') IS NULL",
        true,
    );
}

/// `query_may_read_location_meta` decides whether `#postings` adds the
/// synthetic `filename` / `lineno` keys to its hidden metadata columns
/// (#3488). A false negative makes `entry_meta('lineno')` NULL again, so every
/// way to ask for a location key must say yes; only a literal key that is
/// neither may say no.
#[test]
fn test_query_may_read_location_meta_by_key() {
    fn assert_reads(sql: &str, expected: bool) {
        let q = match parse(sql).unwrap() {
            Query::Select(s) => s,
            _ => panic!("expected Select for {sql:?}"),
        };
        assert_eq!(
            query_may_read_location_meta(&q),
            expected,
            "query_may_read_location_meta wrong for {sql:?}"
        );
    }

    for f in [
        "meta",
        "entry_meta",
        "any_meta",
        "posting_meta",
        "ENTRY_META",
    ] {
        assert_reads(&format!("SELECT {f}('lineno') FROM #postings"), true);
        assert_reads(&format!("SELECT {f}('filename') FROM #postings"), true);
        assert_reads(&format!("SELECT {f}('kind') FROM #postings"), false);
    }
    // A key the scan cannot know in advance.
    assert_reads("SELECT meta(lower('LINENO')) FROM #postings", true);
    assert_reads("SELECT entry_meta(account) FROM #postings", true);
    // In any clause, nested in any expression.
    assert_reads(
        "SELECT account FROM #postings WHERE entry_meta('filename') ~ 'x'",
        true,
    );
    assert_reads(
        "SELECT count(*) FROM #postings GROUP BY entry_meta('filename')",
        true,
    );
    assert_reads(
        "SELECT meta('k') FROM #postings ORDER BY str(any_meta('lineno'))",
        true,
    );
    // No metadata call, or one only for written keys.
    assert_reads("SELECT lineno, filename FROM #postings", false);
    assert_reads(
        "SELECT meta('k'), entry_meta('kind') FROM #postings WHERE any_meta('x') IS NULL",
        false,
    );
}

/// Verify `query_references_column` walks every relevant query
/// part. The `collect_postings` optimization in #1080 hinges on
/// this — a false negative here would skip the cumulative-balance
/// clone for a query that depends on it.
#[test]
fn test_query_references_column_covers_all_query_parts() {
    // Helper: parse a SELECT and assert `balance` references in it.
    fn assert_refs(sql: &str, expected: bool) {
        let q = match parse(sql).unwrap() {
            Query::Select(s) => s,
            _ => panic!("expected Select for {sql:?}"),
        };
        assert_eq!(
            query_references_column(&q, "balance"),
            expected,
            "query_references_column(balance) wrong for {sql:?}"
        );
    }

    // Negative cases — no reference, should skip the clone.
    assert_refs("SELECT account FROM #postings", false);
    assert_refs("SELECT account WHERE account ~ '^Assets' LIMIT 10", false);

    // Positive cases — balance referenced in different positions.
    assert_refs("SELECT balance FROM #postings", true);
    assert_refs("SELECT account WHERE balance > 0", true);
    assert_refs("SELECT account ORDER BY balance", true);
    assert_refs("SELECT account GROUP BY balance", true);
    assert_refs(
        "SELECT account, sum(balance) FROM #postings GROUP BY account",
        true,
    );
    // Case-insensitive
    assert_refs("SELECT BALANCE FROM #postings", true);
    // Nested in function arg
    assert_refs("SELECT account WHERE units(balance) IS NOT NULL", true);
    // Nested in BETWEEN
    assert_refs("SELECT account WHERE balance BETWEEN 0 AND 100", true);
}

/// `expr_references_column` must traverse the OVER clause of a
/// window function, not just its args. A reference to `balance`
/// inside `PARTITION BY` / `ORDER BY` of an `OVER` clause must
/// trigger the snapshot path. Caught by Copilot review on PR
/// #1085 — pre-fix this returned a false negative and the resulting
/// query would have read a `None` `ctx.balance`.
#[test]
fn test_expr_references_column_walks_window_over_clause() {
    use crate::ast::{
        BinaryOp, BinaryOperator, OrderSpec, SortDirection, WindowFunction, WindowSpec,
    };

    let col_balance = Expr::Column("balance".to_string());
    let col_unrelated = Expr::Column("amount".to_string());

    // PARTITION BY references balance.
    let win_partition = Expr::Window(WindowFunction {
        name: "row_number".to_string(),
        args: vec![],
        over: WindowSpec {
            partition_by: Some(vec![col_balance.clone()]),
            order_by: None,
        },
    });
    assert!(
        expr_references_column(&win_partition, "balance"),
        "OVER (PARTITION BY balance) must be detected"
    );
    assert!(
        !expr_references_column(&win_partition, "account"),
        "should not match unrelated column"
    );

    // ORDER BY inside OVER references balance (nested in BinaryOp).
    let win_order = Expr::Window(WindowFunction {
        name: "row_number".to_string(),
        args: vec![],
        over: WindowSpec {
            partition_by: None,
            order_by: Some(vec![OrderSpec {
                expr: Expr::BinaryOp(Box::new(BinaryOp {
                    left: col_balance,
                    op: BinaryOperator::Add,
                    right: col_unrelated,
                })),
                direction: SortDirection::Asc,
            }]),
        },
    });
    assert!(
        expr_references_column(&win_order, "balance"),
        "OVER (ORDER BY balance + amount) must be detected"
    );
}

/// `SUM` must carry Python `decimal`'s scale, including across a running
/// total that passes through zero.
///
/// The postings below sum to exactly zero, and one pair is scale-2 while the
/// rest are scale-0. Python renders `0.00`; pre-fix rledger rendered `0`,
/// because `rust_decimal`'s addition returns the other operand unchanged when
/// one side is zero and so discarded the accumulated scale as soon as the
/// scale-0 terms that FOLLOW the fractional pair were added.
///
/// Order is the whole point — the scale-0 pair must come last. With the
/// fractional pair last the naive accumulation happens to end at scale 2 and
/// the test passes against the bug. Verified by reordering: move the `-2/2`
/// pair before the `111.11` pair and this test no longer distinguishes the
/// fix from `+=`.
#[test]
fn sum_keeps_python_scale_when_the_running_total_passes_through_zero() {
    let directives = vec![Directive::Transaction(
        Transaction::new(date(2024, 1, 1), "mixed scales")
            .with_flag('*')
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(-111.11), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(111.11), "USD")))
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(-2), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(2), "USD"))),
    )];

    let mut executor = Executor::new(&directives);
    let query = parse("SELECT currency, SUM(number) GROUP BY currency").unwrap();
    let result = executor.execute(&query).unwrap();

    assert_eq!(result.len(), 1);
    let Value::Number(sum) = &result.rows[0][1] else {
        panic!("expected a Number, got {:?}", result.rows[0][1]);
    };

    // Assert the RENDERING: `Decimal`'s `==` ignores scale, so comparing
    // against `dec!(0.00)` would pass against the bug it is pinning.
    assert_eq!(
        sum.to_string(),
        "0.00",
        "SUM must keep the widest addend's scale (bean-query renders 0.00)",
    );
}

/// `AVG` follows Python `decimal` in both directions.
///
/// #2046 fixed AVG's accumulator, found it changed nothing observable
/// because the division re-normalized the result, and reverted rather than
/// ship a half-fix. The two halves land together here.
///
/// `rust_decimal` is wrong on each side of the ideal-exponent rule, so the
/// fixture exercises both from one ledger:
///
/// * **Under** — the ungrouped average is `0.00 / 4`, which `rust_decimal`
///   renders `0` (a zero dividend loses its scale).
/// * **Over** — the per-account average is `-113.11 / 2`, which
///   `rust_decimal` renders `-56.5550`, one trailing zero past what the
///   ideal exponent allows.
///
/// Python gives `0.00` and `-56.555`; both were confirmed by running the
/// arithmetic through `CPython`'s `decimal` rather than reasoned out.
///
/// Note this is NOT a compat pin: bean-query has no `avg(decimal)` at all
/// (`no function matches "avg(decimal)"`), so nothing downstream forces the
/// choice. It is here so AVG agrees with SUM and with `+` about the same
/// arithmetic, and so the answer stops depending on addend order.
#[test]
fn avg_follows_python_decimal_scale_in_both_directions() {
    let directives = vec![Directive::Transaction(
        Transaction::new(date(2024, 1, 2), "one txn, four postings")
            .with_flag('*')
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(-111.11), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(111.11), "USD")))
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(-2), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(2), "USD"))),
    )];

    let render = |sql: &str, row: usize, col: usize| {
        let mut executor = Executor::new(&directives);
        let query = parse(sql).unwrap();
        let result = executor.execute(&query).unwrap();
        let Value::Number(n) = &result.rows[row][col] else {
            panic!("expected a Number, got {:?}", result.rows[row][col]);
        };
        n.to_string()
    };

    // Under-padding: the running total passes through `0.00`, so a plain
    // `+=` would leave `0` here and the division would keep it.
    assert_eq!(render("SELECT AVG(number)", 0, 0), "0.00");

    // Over-padding: `-113.11 / 2` is exactly `-56.555`. `rust_decimal`'s
    // division alone yields `-56.5550`.
    assert_eq!(
        render("SELECT account, AVG(number) GROUP BY account", 0, 1),
        "-56.555",
    );
}

/// BQL's `/` operator follows the same rule as AVG.
///
/// Unlike `avg(decimal)`, division DOES exist in bean-query, so this one is a
/// compat surface and the divergence was user-visible in both directions:
/// `0.00 / 4` rendered `0` against bean-query's `0.00`, and `7 / 2` rendered
/// `3.50` against its `3.5`. Verified against bean-query 3.2.3 on each case
/// below.
///
/// Leaving the operator on raw `checked_div` while AVG used the rule would
/// have put two different answers for the same arithmetic in one engine.
#[test]
fn the_division_operator_matches_bean_query_scale() {
    let directives = vec![Directive::Transaction(
        Transaction::new(date(2024, 1, 2), "t")
            .with_flag('*')
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(-1), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(1), "USD"))),
    )];

    for (expr, want) in [
        ("0.00 / 4", "0.00"),
        ("0.000 / 3", "0.000"),
        ("7 / 2", "3.5"),
        ("1.00 / 2", "0.50"),
        ("1 / 3", "0.3333333333333333333333333333"),
    ] {
        let mut executor = Executor::new(&directives);
        let query = parse(&format!("SELECT {expr}")).unwrap();
        let result = executor.execute(&query).unwrap();
        let Value::Number(n) = &result.rows[0][0] else {
            panic!("expected a Number for {expr}, got {:?}", result.rows[0][0]);
        };
        assert_eq!(n.to_string(), want, "{expr}");
    }
}

/// BQL's `*` keeps a zero product's summed scale, as Python does:
/// bean-query 0.2.0 renders `SELECT 0.00 * 2, 2 * 0.000, 1.10 * 0.000` as
/// `0.00`, `0.000`, `0.00000`, where `checked_mul` gave a bare `0`.
#[test]
fn the_multiplication_operator_matches_bean_query_scale() {
    let directives = vec![Directive::Transaction(
        Transaction::new(date(2024, 1, 2), "t")
            .with_flag('*')
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(-1), "USD")))
            .with_synthesized_posting(Posting::new("Assets:B", Amount::new(dec!(1), "USD"))),
    )];

    for (expr, want) in [
        ("0.00 * 2", "0.00"),
        ("2 * 0.000", "0.000"),
        ("1.10 * 0.000", "0.00000"),
        ("1.10 * 1.10", "1.2100"),
    ] {
        let mut executor = Executor::new(&directives);
        let query = parse(&format!("SELECT {expr}")).unwrap();
        let result = executor.execute(&query).unwrap();
        let Value::Number(n) = &result.rows[0][0] else {
            panic!("expected a Number for {expr}, got {:?}", result.rows[0][0]);
        };
        assert_eq!(n.to_string(), want, "{expr}");
    }
}

/// The six beanquery functions added in #2153, each pinned against the answer
/// `bean-query` gives for the same ledger.
///
/// They were absent for different reasons and the tests are written to keep
/// those reasons visible. `HAS_ACCOUNT` existed the whole time as a FROM-clause
/// predicate and simply was not reachable from a projection, so the interesting
/// assertion is that both spellings now agree. The other five had no
/// implementation at all.
///
/// `REPR` is deliberately NOT here: beanquery's `repr` returns Python's own
/// object syntax (`Decimal('10.00')`, `datetime.date(2024, 2, 1)`,
/// `frozenset({'t1'})`), which describes the `CPython` runtime rather
/// than the ledger. See the PR for why matching it was rejected.
#[test]
fn beanquery_functions_from_issue_2153_match_bean_query() {
    let mut usd_meta: Metadata = Metadata::default();
    usd_meta.insert(
        "name".to_string(),
        MetaValue::String("US Dollar".to_string()),
    );

    let directives = vec![
        Directive::Commodity(rustledger_core::Commodity {
            date: date(2024, 1, 1),
            currency: "USD".into(),
            meta: usd_meta.into(),
        }),
        Directive::Transaction(
            Transaction::new(date(2024, 2, 15), "t")
                .with_flag('*')
                .with_tag("t1")
                .with_tag("zz")
                .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(10.00), "USD")))
                .with_synthesized_posting(Posting::new(
                    "Equity:O",
                    Amount::new(dec!(-10.00), "USD"),
                )),
        ),
    ];

    // Asserts the value is the same on EVERY row, not just the first. These
    // functions are evaluated per posting, and the fixture has two, so
    // checking `rows[0][0]` alone would pass even if the second row
    // disagreed.
    let one = |sql: &str| -> Value {
        let mut executor = Executor::new(&directives);
        let query = parse(sql).unwrap();
        let rows = executor.execute(&query).unwrap().rows;
        assert!(!rows.is_empty(), "query returned no rows: {sql}");
        let first = rows[0][0].clone();
        for (index, row) in rows.iter().enumerate() {
            assert_eq!(
                row[0], first,
                "row {index} disagrees with row 0 for `{sql}`; a per-row \
                 function must answer identically for every posting here",
            );
        }
        first
    };

    // COMMODITY(amount) -> currency. bean-query: 'USD'
    assert_eq!(
        one("SELECT COMMODITY(units(position))"),
        Value::String("USD".to_string()),
    );

    // COMMODITY_META / CURRENCY_META read the `commodity` directive, not the
    // posting. bean-query: 'US Dollar' for both spellings.
    assert_eq!(
        one("SELECT COMMODITY_META(\"USD\", \"name\")"),
        Value::String("US Dollar".to_string()),
    );
    assert_eq!(
        one("SELECT CURRENCY_META(\"USD\", \"name\")"),
        Value::String("US Dollar".to_string()),
    );
    // A currency with no `commodity` directive is Null, not an error.
    assert_eq!(
        one("SELECT COMMODITY_META(\"NOPE\", \"name\")"),
        Value::Null
    );

    // FINDFIRST(regex, set) -> first match, or Null. bean-query: 'zz' / None.
    assert_eq!(
        one("SELECT FINDFIRST(\"z\", tags)"),
        Value::String("zz".to_string()),
    );
    assert_eq!(one("SELECT FINDFIRST(\"nomatch\", tags)"), Value::Null);

    // YEARMONTH truncates to the first of the month and stays a DATE, so it
    // remains comparable and orderable. bean-query: datetime.date(2024, 2, 1).
    assert_eq!(one("SELECT YEARMONTH(date)"), Value::Date(date(2024, 2, 1)),);

    // HAS_ACCOUNT asks about the entry, so it must answer identically whether
    // it is used as a projection or as the FROM predicate it always supported.
    assert_eq!(one("SELECT HAS_ACCOUNT(\"Assets\")"), Value::Boolean(true));
    assert_eq!(one("SELECT HAS_ACCOUNT(\"Nope\")"), Value::Boolean(false));

    let from_rows = {
        let mut executor = Executor::new(&directives);
        let query = parse("SELECT account FROM has_account(\"Assets\")").unwrap();
        executor.execute(&query).unwrap().rows.len()
    };
    assert_eq!(
        from_rows, 2,
        "the FROM predicate must still select the entry the projection reports true for",
    );

    // `commodity` is typed `commodity(Amount)`. bean-query rejects a position
    // outright, so accepting one here would be a silent extension -- and the
    // idiomatic calls both already yield an Amount.
    let mut executor = Executor::new(&directives);
    let query = parse("SELECT COMMODITY(position)").unwrap();
    assert!(
        executor.execute(&query).is_err(),
        "COMMODITY(position) must be rejected, as bean-query rejects it",
    );
}

/// A currency declared twice resolves to the LAST `commodity` directive.
///
/// bean-query answers `'Second'` for the ledger below. Collecting these with
/// `or_insert_with` keeps the first instead, which is the shape this pins:
/// the two directives differ only in metadata, so nothing else in the query
/// output would reveal which one was used.
#[test]
fn commodity_meta_takes_the_last_declaration() {
    let meta_named = |name: &str| {
        let mut m: Metadata = Metadata::default();
        m.insert("name".to_string(), MetaValue::String(name.to_string()));
        m
    };

    let directives = vec![
        Directive::Commodity(rustledger_core::Commodity {
            date: date(2024, 1, 1),
            currency: "USD".into(),
            meta: meta_named("First").into(),
        }),
        Directive::Commodity(rustledger_core::Commodity {
            date: date(2024, 6, 1),
            currency: "USD".into(),
            meta: meta_named("Second").into(),
        }),
        Directive::Transaction(
            Transaction::new(date(2024, 2, 15), "t")
                .with_flag('*')
                .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(1.00), "USD")))
                .with_synthesized_posting(Posting::new(
                    "Equity:O",
                    Amount::new(dec!(-1.00), "USD"),
                )),
        ),
    ];

    let mut executor = Executor::new(&directives);
    let query = parse("SELECT COMMODITY_META(\"USD\", \"name\")").unwrap();
    assert_eq!(
        executor.execute(&query).unwrap().rows[0][0],
        Value::String("Second".to_string()),
    );
}

/// Argument guards for the functions added in #2153.
///
/// These branches were verified by hand against bean-query while writing the
/// feature, which is worth exactly nothing once someone refactors the match.
/// Codecov flagged 36 uncovered lines in `evaluate_function_on_values`, and
/// almost all of them were these arms.
///
/// The Null rows matter as much as the error rows: bean-query answers Null
/// rather than raising for a Null input, so an arm that errored instead would
/// turn a query over a ledger with one missing payee into a hard failure.
#[test]
fn issue_2153_functions_guard_their_arguments() {
    let directives = vec![Directive::Transaction(
        Transaction::new(date(2024, 2, 15), "t")
            .with_flag('*')
            .with_tag("t1")
            .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(1.00), "USD")))
            .with_synthesized_posting(Posting::new("Equity:O", Amount::new(dec!(-1.00), "USD"))),
    )];

    let run = |sql: &str| {
        let mut executor = Executor::new(&directives);
        let query = parse(sql).unwrap();
        executor.execute(&query).map(|r| r.rows[0][0].clone())
    };

    // Wrong arity is an error, not a silent Null.
    for sql in [
        "SELECT COMMODITY_META()",
        "SELECT COMMODITY_META(\"USD\", \"a\", \"b\")",
        "SELECT FINDFIRST(\"x\")",
        "SELECT YEARMONTH(date, date)",
        "SELECT COMMODITY(units(position), units(position))",
    ] {
        assert!(run(sql).is_err(), "expected an arity error from `{sql}`");
    }

    // Wrong types are errors too, and each names the function so the message
    // is actionable rather than a bare "type error".
    for sql in [
        "SELECT COMMODITY(1)",
        "SELECT COMMODITY_META(1, 2)",
        "SELECT FINDFIRST(1, tags)",
        "SELECT YEARMONTH(\"notadate\")",
    ] {
        assert!(run(sql).is_err(), "expected a type error from `{sql}`");
    }

    // An invalid regex is reported rather than treated as "matches nothing",
    // which would silently answer false/Null for a typo'd pattern.
    assert!(run("SELECT FINDFIRST(\"[\", tags)").is_err());
    assert!(run("SELECT HAS_ACCOUNT(\"[\")").is_err());

    // Null in, Null out, matching bean-query. `payee` is Null on this
    // transaction, so these are the real shapes a ledger produces.
    for sql in [
        "SELECT COMMODITY_META(payee, \"name\")",
        "SELECT COMMODITY_META(\"USD\", payee)",
        "SELECT FINDFIRST(payee, tags)",
        "SELECT HAS_ACCOUNT(payee)",
    ] {
        assert_eq!(run(sql).unwrap(), Value::Null, "expected Null from `{sql}`");
    }

    // A currency with no `commodity` directive is Null in both the
    // one-argument and two-argument forms.
    assert_eq!(run("SELECT COMMODITY_META(\"USD\")").unwrap(), Value::Null);
    assert_eq!(
        run("SELECT COMMODITY_META(\"USD\", \"name\")").unwrap(),
        Value::Null,
    );
}

/// `COMMODITY_META` must work under `new_with_sources`, not just `new`.
///
/// The two constructors each build their own directive caches, so a lookup
/// added to one and not the other fails only on the path that constructor
/// serves. `new_with_sources` is the CLI and LSP path, which is where a user
/// would actually hit this, and it is invisible to a test that only ever
/// calls `Executor::new`.
///
/// Coverage said so plainly: the `Directive::Commodity` arm in this
/// constructor was the one block of #2153's change with no test reaching it,
/// even though the commit that added it claimed updating both constructors
/// mattered.
///
/// This also covers the one-argument form returning a real metadata map
/// rather than Null, which the other tests only exercise on the missing-
/// currency path.
#[test]
fn commodity_meta_resolves_under_the_sourced_constructor() {
    use rustledger_loader::{SourceMap, SourceText};

    let mut source_map = SourceMap::new();
    let source: SourceText = "2024-01-01 commodity USD\n  name: \"US Dollar\"\n".into();
    let file_id = source_map.add_file("test.beancount".into(), source);

    let mut usd_meta: Metadata = Metadata::default();
    usd_meta.insert(
        "name".to_string(),
        MetaValue::String("US Dollar".to_string()),
    );

    let spanned_directives = vec![
        Spanned {
            value: Directive::Commodity(rustledger_core::Commodity {
                date: date(2024, 1, 1),
                currency: "USD".into(),
                meta: usd_meta.into(),
            }),
            span: rustledger_parser::Span::new(0, 40),
            file_id: file_id as u16,
        },
        Spanned {
            value: Directive::Transaction(
                Transaction::new(date(2024, 2, 15), "t")
                    .with_flag('*')
                    .with_synthesized_posting(Posting::new(
                        "Assets:A",
                        Amount::new(dec!(1.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Equity:O",
                        Amount::new(dec!(-1.00), "USD"),
                    )),
            ),
            span: rustledger_parser::Span::new(40, 90),
            file_id: file_id as u16,
        },
    ];

    let run = |sql: &str| {
        let mut executor = Executor::new_with_sources(&spanned_directives, &source_map);
        let query = parse(sql).unwrap();
        executor.execute(&query).unwrap().rows[0][0].clone()
    };

    assert_eq!(
        run("SELECT COMMODITY_META(\"USD\", \"name\")"),
        Value::String("US Dollar".to_string()),
        "the sourced constructor must resolve commodity metadata too",
    );

    // One-argument form: the whole map, not Null, and carrying the key.
    let Value::Metadata(meta) = run("SELECT COMMODITY_META(\"USD\")") else {
        panic!("expected a metadata map from the one-argument form");
    };
    assert_eq!(
        meta.get("name"),
        Some(&MetaValue::String("US Dollar".to_string())),
    );
}

/// `SELECT * FROM #entries` must expand to bean-query's 16 columns, in order.
///
/// It returned 11 before #2154: `year`, `month`, `day`, `description` and
/// `meta` were absent, though every one of those names already resolved
/// against `#postings`. The gap was schema registration, not missing data.
///
/// Order is asserted, not just membership, because `SELECT *` is positional
/// for anyone consuming rows as tuples.
///
/// `meta` and `_entry_meta` deliberately carry the same value. The underscore
/// copy cannot be renamed away: `ENTRY_META` resolves through it, and the
/// wildcard uses the underscore prefix to hide helper columns. So the pair
/// has to coexist, and the test pins both halves of that -- the visible one
/// present in `*`, the hidden one absent from it but still addressable.
#[test]
fn entries_table_matches_bean_query_columns() {
    let directives = vec![
        Directive::Open(rustledger_core::Open {
            date: date(2024, 1, 1),
            account: "Assets:A".into(),
            currencies: vec![],
            booking: None,
            meta: Default::default(),
        }),
        Directive::Transaction(
            Transaction::new(date(2024, 2, 15), "monthly invoice")
                .with_flag('*')
                .with_payee("Acme Corp")
                .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(1.00), "USD")))
                .with_synthesized_posting(Posting::new(
                    "Equity:O",
                    Amount::new(dec!(-1.00), "USD"),
                )),
        ),
    ];

    let run = |sql: &str| {
        let mut executor = Executor::new(&directives);
        let query = parse(sql).unwrap();
        executor.execute(&query).unwrap()
    };

    let starred = run("SELECT * FROM #entries");
    assert_eq!(
        starred.columns,
        vec![
            "id",
            "type",
            "filename",
            "lineno",
            "date",
            "year",
            "month",
            "day",
            "flag",
            "payee",
            "narration",
            "description",
            "tags",
            "links",
            "meta",
            "accounts",
        ],
        "wildcard must match bean-query's #entries columns and their order",
    );
    assert!(
        !starred.columns.iter().any(|c| c == "_entry_meta"),
        "the helper column must stay out of SELECT * even now that `meta` is visible",
    );

    // Date parts are populated for EVERY directive, not just transactions:
    // bean-query reports `year` on an `open` too.
    let parts = run("SELECT type, year, month, day FROM #entries");
    assert_eq!(
        parts.rows[0],
        vec![
            Value::String("open".to_string()),
            Value::Integer(2024),
            Value::Integer(1),
            Value::Integer(1),
        ],
    );

    // `description` is "payee | narration", and Null where there is no
    // transaction to describe.
    let desc = run("SELECT description FROM #entries");
    assert_eq!(desc.rows[0][0], Value::Null, "an open has no description");
    assert_eq!(
        desc.rows[1][0],
        Value::String("Acme Corp | monthly invoice".to_string()),
    );

    // `#entries` carries metadata ONCE, under the visible `meta`. It used to
    // also carry a `_entry_meta` copy; storing the same map twice per row cost
    // a deep clone on every entry, so `ENTRY_META` now falls back to `meta`
    // when the helper column is absent. `#postings` is unaffected: it carries
    // `meta`, `_entry_meta` and `_posting_meta` as three DISTINCT values, so
    // the fallback is unreachable there.
    let mut executor = Executor::new(&directives);
    let query = parse("SELECT _entry_meta FROM #entries").unwrap();
    assert!(
        executor.execute(&query).is_err(),
        "the duplicate helper column should be gone from #entries",
    );

    // ...and the function that used to read it still resolves, which is the
    // half that actually matters to a user.
    assert_eq!(run("SELECT ENTRY_META(\"k\") FROM #entries").rows.len(), 2);
    assert_eq!(run("SELECT ANY_META(\"k\") FROM #entries").rows.len(), 2);
}

/// The `#entries` metadata fallback must not disturb `#postings`.
///
/// `#entries` carries its metadata once, under the visible `meta`, so
/// `ENTRY_META` falls back to that column when `_entry_meta` is absent.
/// `#postings` is the case where that fallback would be actively wrong: there
/// `meta` is the POSTING's metadata and `_entry_meta` is the TRANSACTION's,
/// two different maps on the same row. Resolving `ENTRY_META` through `meta`
/// on that table would silently answer with posting metadata.
///
/// Coverage is what prompted this: the branch that takes the helper column
/// when it IS present was the untested half, which is precisely the half the
/// safety argument rests on.
#[test]
fn entry_meta_fallback_does_not_disturb_postings() {
    let mut entry_meta: Metadata = Metadata::default();
    entry_meta.insert(
        "shared".to_string(),
        MetaValue::String("from-entry".to_string()),
    );
    let mut posting_meta: Metadata = Metadata::default();
    posting_meta.insert(
        "shared".to_string(),
        MetaValue::String("from-posting".to_string()),
    );

    let mut txn = Transaction::new(date(2024, 2, 15), "t");
    txn.flag = '*';
    txn.meta = entry_meta.into();
    let mut posting = Posting::new("Assets:A", Amount::new(dec!(1.00), "USD"));
    posting.meta = posting_meta.into();
    let directives = vec![Directive::Transaction(
        txn.with_synthesized_posting(posting)
            .with_synthesized_posting(Posting::new("Equity:O", Amount::new(dec!(-1.00), "USD"))),
    )];

    let run = |sql: &str| {
        let mut executor = Executor::new(&directives);
        let query = parse(sql).unwrap();
        executor.execute(&query).unwrap().rows[0][0].clone()
    };

    // The key exists at BOTH levels with different values, so an accessor that
    // reads the wrong column returns the wrong string rather than Null.
    assert_eq!(
        run("SELECT ENTRY_META(\"shared\") FROM #postings"),
        Value::String("from-entry".to_string()),
        "ENTRY_META on #postings must read the transaction's metadata, not the posting's",
    );
    assert_eq!(
        run("SELECT META(\"shared\") FROM #postings"),
        Value::String("from-posting".to_string()),
    );
    assert_eq!(
        run("SELECT ANY_META(\"shared\") FROM #postings"),
        Value::String("from-posting".to_string()),
        "ANY_META prefers posting metadata when the key is set at both levels",
    );

    // And on #entries, where only the visible column exists, the fallback is
    // what makes this resolve at all.
    assert_eq!(
        run("SELECT ENTRY_META(\"shared\") FROM #entries"),
        Value::String("from-entry".to_string()),
    );
}

/// A buy of `5 X {100 USD}` and a sale of `-2 X {90 USD}`: a NONE-booked
/// ledger, where the sale is its own lot. Replayed under STRICT, the sale is a
/// reduction that names no lot and the replay refuses it.
fn none_booked_sale_at_a_new_cost() -> Vec<Directive> {
    let cost = |n: rust_decimal::Decimal| {
        rustledger_core::CostSpec::empty()
            .with_number(rustledger_core::CostNumber::PerUnit { value: n })
            .with_currency("USD")
            .with_date(date(2020, 1, 2))
    };
    vec![
        Directive::Transaction(
            Transaction::new(date(2020, 1, 2), "buy")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(dec!(5), "X"))
                        .with_cost(cost(dec!(100))),
                )
                .with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(dec!(-500), "USD"),
                )),
        ),
        Directive::Transaction(
            Transaction::new(date(2020, 1, 3), "sell at a cost no lot has")
                .with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(dec!(-2), "X"))
                        .with_cost(cost(dec!(90))),
                )
                .with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(dec!(180), "USD"),
                )),
        ),
    ]
}

/// #2386: `account_balance` replays with the method set by
/// `set_booking_method`, on the default source and on `#postings`.
#[test]
fn account_balance_replays_with_the_ledgers_booking_method() {
    let directives = none_booked_sale_at_a_new_cost();
    for sql in [
        "SELECT account, account_balance WHERE account = 'Assets:Stock'",
        "SELECT account, account_balance FROM #postings WHERE account = 'Assets:Stock'",
    ] {
        let mut executor = Executor::new(&directives);
        executor.set_booking_method(rustledger_core::BookingMethod::None);
        let result = executor
            .execute(&parse(sql).unwrap())
            .unwrap_or_else(|e| panic!("{sql}: must answer under NONE: {e}"));
        let last = format!("{:?}", result.rows.last().expect("a row per Stock posting"));
        assert!(
            last.contains("-2") && last.contains("100") && last.contains("90"),
            "{sql}: the sale is its own lot beside the buy: {last}"
        );
    }
}

/// The running balance replays the whole booked ledger as booking decided it
/// (#2390), and a filtered stream as its own ledger. The sale names a cost no
/// lot has; booked under NONE it is an augmentation, and its recorded
/// decision says so. Read as booked it is added even under the STRICT
/// default; replayed behind a `FROM` filter it is asked again, and STRICT
/// reads it as a reduction that finds no lot.
#[test]
fn account_balance_reads_the_recorded_decision_only_for_the_whole_ledger() {
    let mut directives = none_booked_sale_at_a_new_cost();
    for directive in &mut directives {
        if let Directive::Transaction(txn) = directive {
            for posting in &mut txn.postings {
                if posting.cost.is_some() {
                    posting.booking = rustledger_core::BookingDecision::Augment;
                }
            }
        }
    }
    let run = |sql: &str| Executor::new(&directives).execute(&parse(sql).unwrap());
    let whole = run("SELECT account, account_balance WHERE account = 'Assets:Stock'")
        .expect("the whole ledger replays as booked");
    let last = format!("{:?}", whole.rows.last().expect("a row per Stock posting"));
    assert!(
        last.contains("-2") && last.contains("90"),
        "the recorded augmentation is a lot of its own: {last}"
    );
    let filtered =
        run("SELECT account, account_balance FROM year = 2020 WHERE account = 'Assets:Stock'");
    assert!(
        matches!(&filtered, Err(QueryError::Evaluation(m)) if m.contains("No matching lot")),
        "a filtered replay asks again: {filtered:?}"
    );
}

/// The `#postings` table reports a replay the engine refuses as a query
/// error. It used to `expect` the scan could not fail, and a NONE-booked
/// ledger replayed under the wrong default crashed the process (#2386).
#[test]
fn postings_table_reports_a_refused_replay_as_an_error() {
    let directives = none_booked_sale_at_a_new_cost();
    // No `set_booking_method`: the STRICT default reads the sale as a
    // reduction that names no lot.
    let mut executor = Executor::new(&directives);
    let query = parse("SELECT account_balance FROM #postings").unwrap();
    let outcome =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| executor.execute(&query)))
            .unwrap_or_else(|_| {
                panic!("#postings panicked on a refused replay instead of returning an error")
            });
    match outcome {
        Err(QueryError::Evaluation(message)) => assert!(
            message.contains("No matching lot"),
            "the replay's own error must reach the caller: {message}"
        ),
        other => panic!("expected the refused replay as an error, got {other:?}"),
    }
}

/// ORDER BY and every other sort (PIVOT BY, window ORDER BY) order
/// inventories alike (#2445): `sort_results` prepares each row's sorted
/// positions once, `compare_values_for_sort` sorts them per comparison, and
/// the two must agree. Over NULL, an empty inventory, one whose only position
/// netted to zero, one that got USD before EUR, and two equal ones a second
/// key has to split.
#[test]
fn inventory_sort_paths_agree() {
    use crate::ast::{Expr, OrderSpec, SortDirection};
    use rustledger_core::{Inventory, Position};

    let inventory = |amounts: &[(i64, &str)]| {
        let mut inv = Inventory::new();
        for (n, c) in amounts {
            inv.add(Position::simple(Amount::new((*n).into(), *c)))
                .expect("fixture fits in Decimal");
        }
        Value::Inventory(std::sync::Arc::new(inv))
    };
    // (name, value), written in no useful order.
    let rows: Vec<(&str, Value)> = vec![
        ("usd-then-eur", inventory(&[(9, "USD"), (1, "EUR")])),
        ("eur-only", inventory(&[(3, "EUR")])),
        ("null", Value::Null),
        ("eur-then-usd-b", inventory(&[(1, "EUR"), (2, "USD")])),
        ("empty", inventory(&[])),
        // A cost-less position that nets to zero keeps its slot (#2378), and
        // holds nothing: it sorts as empty, split from "empty" by the name.
        ("empty-netted", inventory(&[(4, "XYZ"), (-4, "XYZ")])),
        ("eur-then-usd-a", inventory(&[(1, "EUR"), (2, "USD")])),
    ];
    let want = vec![
        "null",
        "empty",
        "empty-netted",
        "eur-then-usd-a",
        "eur-then-usd-b",
        "usd-then-eur",
        "eur-only",
    ];

    let executor = Executor::new(&[]);
    let mut result = QueryResult::new(vec!["s".to_string(), "name".to_string()]);
    for (name, value) in &rows {
        result.add_row(vec![value.clone(), Value::String((*name).to_string())]);
    }
    let order_by = [
        OrderSpec {
            expr: Expr::Column("s".to_string()),
            direction: SortDirection::Asc,
        },
        OrderSpec {
            expr: Expr::Column("name".to_string()),
            direction: SortDirection::Asc,
        },
    ];
    executor
        .sort_results(&mut result, &order_by, &[], 2)
        .expect("sorts");
    let prepared: Vec<String> = result
        .rows
        .iter()
        .map(|r| match &r[1] {
            Value::String(s) => s.clone(),
            other => panic!("unexpected {other:?}"),
        })
        .collect();
    assert_eq!(prepared, want, "sort_results");

    let mut direct = rows.clone();
    direct.sort_by(|a, b| {
        executor
            .compare_values_for_sort(&a.1, &b.1)
            .then_with(|| a.0.cmp(b.0))
    });
    let direct: Vec<&str> = direct.iter().map(|(name, _)| *name).collect();
    assert_eq!(direct, want, "compare_values_for_sort");
}

/// The default table's scan builds each transaction's account set ONCE and
/// shares it across that transaction's rows (#2504), whether the output or
/// only the WHERE reads `accounts`/`other_accounts`, and builds none for a
/// query that reads neither. Rebuilding it per row made one transaction of n
/// postings cost O(n^2).
#[test]
fn scan_shares_one_account_set_per_transaction() {
    let mut big = Transaction::new(rustledger_core::naive_date(2024, 1, 1).unwrap(), "big");
    for a in ["Expenses:A", "Expenses:B", "Expenses:A", "Assets:Bank"] {
        big = big.with_synthesized_posting(Posting::new(a, Amount::new(dec!(1), "USD")));
    }
    let mut small = Transaction::new(rustledger_core::naive_date(2024, 1, 2).unwrap(), "small");
    for a in ["Expenses:C", "Assets:Bank"] {
        small = small.with_synthesized_posting(Posting::new(a, Amount::new(dec!(1), "USD")));
    }
    let directives = vec![Directive::Transaction(big), Directive::Transaction(small)];
    let executor = Executor::new(&directives);
    let contexts = |sql: &str| {
        let Query::Select(query) = parse(sql).expect("parses") else {
            panic!("a SELECT");
        };
        executor.collect_postings(&query).expect("scans")
    };

    for sql in [
        "SELECT account, accounts",
        "SELECT other_accounts",
        "SELECT account WHERE 'Assets:Bank' IN accounts",
        "SELECT account ORDER BY accounts",
    ] {
        let rows = contexts(sql);
        assert_eq!(rows.len(), 6, "{sql}");
        let sets: Vec<_> = rows
            .iter()
            .map(|c| {
                c.txn_accounts
                    .clone()
                    .unwrap_or_else(|| panic!("{sql}: a row without its transaction's set"))
            })
            .collect();
        for i in 1..4 {
            assert!(std::sync::Arc::ptr_eq(&sets[0], &sets[i]), "{sql}: row {i}");
        }
        assert!(std::sync::Arc::ptr_eq(&sets[4], &sets[5]), "{sql}");
        assert!(!std::sync::Arc::ptr_eq(&sets[0], &sets[4]), "{sql}");
        assert_eq!(
            sets[0].accounts(),
            ["Assets:Bank", "Expenses:A", "Expenses:B"]
        );
        assert_eq!(sets[4].accounts(), ["Assets:Bank", "Expenses:C"]);
    }
    assert!(
        contexts("SELECT account, position")
            .iter()
            .all(|c| c.txn_accounts.is_none()),
        "a query reading neither column pays for no set",
    );

    // And the shared set answers what the per-row one did.
    let mut executor = Executor::new(&directives);
    let result = executor
        .execute(&parse("SELECT account, accounts, other_accounts").expect("parses"))
        .expect("runs");
    let set = |v: &[&str]| Value::StringSet(v.iter().map(ToString::to_string).collect());
    let list = |v: &[&str]| Value::StringList(v.iter().map(ToString::to_string).collect());
    assert_eq!(
        result.rows[0][2],
        list(&["Assets:Bank", "Expenses:A", "Expenses:B"])
    );
    assert_eq!(result.rows[1][2], list(&["Assets:Bank", "Expenses:A"]));
    assert_eq!(result.rows[3][2], list(&["Expenses:A", "Expenses:B"]));
    assert_eq!(result.rows[4][1], set(&["Assets:Bank", "Expenses:C"]));
    assert_eq!(result.rows[5][2], list(&["Expenses:C"]));
}

/// A posting-level FROM filter reading `accounts` / `other_accounts` shares
/// its transaction's set across the postings it reads, on every path that
/// evaluates one per posting: SELECT's scan, `BALANCES` and `JOURNAL`
/// (#2580). It built the set again for every posting, so one transaction of
/// n postings cost O(n^2) before a single row was kept.
#[test]
fn a_from_row_filter_shares_one_account_set_per_transaction() {
    use super::system_tables::TXN_ACCOUNTS_BUILT;
    let mut big = Transaction::new(rustledger_core::naive_date(2024, 1, 1).unwrap(), "big");
    for i in 0..40 {
        big = big.with_synthesized_posting(Posting::new(
            format!("Assets:A{i}"),
            Amount::new(dec!(1), "USD"),
        ));
    }
    big = big.with_synthesized_posting(Posting::new("Equity:Open", Amount::new(dec!(-40), "USD")));
    let mut small = Transaction::new(rustledger_core::naive_date(2024, 1, 2).unwrap(), "small");
    for a in ["Assets:A1", "Equity:Open"] {
        small = small.with_synthesized_posting(Posting::new(a, Amount::new(dec!(1), "USD")));
    }
    let directives = vec![Directive::Transaction(big), Directive::Transaction(small)];
    let built = |sql: &str| {
        let mut executor = Executor::new(&directives);
        TXN_ACCOUNTS_BUILT.with(|n| n.set(0));
        let result = executor
            .execute(&parse(sql).expect("parses"))
            .unwrap_or_else(|e| panic!("{sql}: {e}"));
        (TXN_ACCOUNTS_BUILT.with(std::cell::Cell::get), result)
    };

    // `other_accounts` is a posting column, so each filter below is a row
    // filter, evaluated per posting. Each path is checked before any is
    // asserted, so a regression names every path it reaches.
    let mut builds = Vec::new();
    for (sql, rows) in [
        // Every posting of `big` but A1's own, and `small`'s Equity posting.
        (
            "SELECT account FROM 'Assets:A1' IN other_accounts",
            Some(41),
        ),
        // The filter and the rows share one set.
        (
            "SELECT account, accounts FROM 'Assets:A1' IN other_accounts",
            Some(41),
        ),
        ("BALANCES FROM 'Assets:A1' IN other_accounts", None),
        // `big`'s Assets postings but A1's own.
        (
            "JOURNAL 'Assets' FROM 'Assets:A1' IN other_accounts",
            Some(39),
        ),
    ] {
        let (n, result) = built(sql);
        if let Some(rows) = rows {
            assert_eq!(result.rows.len(), rows, "{sql}");
        }
        builds.push((sql, n));
    }
    assert!(
        builds.iter().all(|&(_, n)| n == 2),
        "one set per transaction, not per posting: {builds:?}"
    );
}

/// `TxnAccounts::others` (built once per transaction) equals the definition
/// it stands in for: the sorted, deduped accounts of every posting except the
/// one at this index (#2483).
#[test]
fn txn_accounts_others_matches_excluding_by_index() {
    use super::system_tables::TxnAccounts;
    let shapes: [&[&str]; 4] = [
        &["Expenses:Food", "Expenses:Food", "Assets:Bank"],
        &["A", "B", "C"],
        &["A", "A", "A"],
        &["B", "A", "B", "C", "A"],
    ];
    for accounts in shapes {
        let mut txn = Transaction::new(rustledger_core::naive_date(2024, 1, 1).unwrap(), "t");
        for a in accounts {
            txn = txn.with_synthesized_posting(Posting::new(*a, Amount::new(dec!(1), "USD")));
        }
        let set = TxnAccounts::of(&txn);
        let owned = TxnAccounts::of(&txn).into_owned();
        let mut all: Vec<String> = accounts.iter().map(|a| (*a).to_string()).collect();
        all.sort();
        all.dedup();
        assert_eq!(set.accounts(), all, "{accounts:?}");
        assert_eq!(owned.accounts(), all, "{accounts:?}");
        for (i, a) in accounts.iter().enumerate() {
            let mut expected: Vec<String> = accounts
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, a)| (*a).to_string())
                .collect();
            expected.sort();
            expected.dedup();
            assert_eq!(set.others(a), expected, "{accounts:?} posting {i}");
            assert_eq!(owned.others(a), expected, "{accounts:?} posting {i}");
            // Membership answered without building the set (#2597) agrees
            // with searching the built one, for every name in the
            // transaction and one that is not.
            for name in accounts.iter().copied().chain(["Z", ""]) {
                let in_all = all.iter().any(|x| x == name);
                let in_others = expected.iter().any(|x| x == name);
                assert_eq!(set.contains(name), in_all, "{accounts:?} {name}");
                assert_eq!(owned.contains(name), in_all, "{accounts:?} {name}");
                assert_eq!(
                    set.others_contain(a, name),
                    in_others,
                    "{accounts:?} posting {i} {name}"
                );
                assert_eq!(
                    owned.others_contain(a, name),
                    in_others,
                    "{accounts:?} posting {i} {name}"
                );
            }
        }
    }
}

/// `x IN other_accounts` / `x IN accounts` read the transaction's account set
/// without materializing the row's (#2597). Building it made the test
/// quadratic in a transaction's postings when each has its own account: n
/// names per row, for n rows.
#[test]
fn account_set_membership_materializes_no_set() {
    use super::system_tables::TXN_ACCOUNT_SETS_MATERIALIZED;
    let mut big = Transaction::new(rustledger_core::naive_date(2024, 1, 1).unwrap(), "big");
    for i in 0..40 {
        big = big.with_synthesized_posting(Posting::new(
            format!("Assets:A{i}"),
            Amount::new(dec!(1), "USD"),
        ));
    }
    big = big.with_synthesized_posting(Posting::new("Equity:Open", Amount::new(dec!(-40), "USD")));
    let directives = vec![Directive::Transaction(big)];
    let run = |sql: &str| {
        let mut executor = Executor::new(&directives);
        TXN_ACCOUNT_SETS_MATERIALIZED.with(|n| n.set(0));
        let result = executor
            .execute(&parse(sql).expect("parses"))
            .unwrap_or_else(|e| panic!("{sql}: {e}"));
        (
            TXN_ACCOUNT_SETS_MATERIALIZED.with(std::cell::Cell::get),
            result,
        )
    };

    // Each path checked before any is asserted, so a regression names every
    // path it reaches.
    let mut built = Vec::new();
    for (sql, count) in [
        // WHERE, with the scan's shared set.
        ("SELECT count(*) WHERE 'Assets:A1' IN other_accounts", 40),
        ("SELECT count(*) WHERE 'Assets:A1' NOT IN other_accounts", 1),
        ("SELECT count(*) WHERE account IN other_accounts", 0),
        ("SELECT count(*) WHERE 'Assets:A1' IN accounts", 41),
        ("SELECT count(*) WHERE 'Nope' NOT IN accounts", 41),
        // A row-level FROM filter.
        ("SELECT count(*) FROM 'Assets:A1' IN other_accounts", 40),
        // Under parentheses and another operator.
        (
            "SELECT count(*) WHERE NOT ('Assets:A1' NOT IN other_accounts)",
            40,
        ),
        // A GROUP BY key, evaluated per posting.
        (
            "SELECT count(*) WHERE 'Assets:A1' NOT IN other_accounts \
             GROUP BY 'Equity:Open' IN other_accounts",
            1,
        ),
    ] {
        let (n, result) = run(sql);
        assert_eq!(result.rows, vec![vec![Value::Integer(count)]], "{sql}");
        built.push((sql, n));
    }
    assert!(
        built.iter().all(|&(_, n)| n == 0),
        "membership materialized the sets: {built:?}"
    );

    // A target, one row per posting.
    let (n, result) = run("SELECT 'Assets:A1' IN other_accounts");
    assert_eq!(result.rows.len(), 41);
    assert_eq!(n, 0, "a membership target materialized the sets");

    // Not vacuous: selecting the column still builds one set per row.
    let (n, result) = run("SELECT other_accounts");
    assert_eq!(result.rows.len(), 41);
    assert_eq!(n, 41);
}

/// The membership shortcut answers exactly what `IN` over the materialized
/// set answers (#2597): a posting's own account counts in `other_accounts`
/// only when another posting shares it, `accounts` always has it, and a NULL
/// left operand is still NULL.
#[test]
fn account_set_membership_matches_the_materialized_set() {
    let mut txn = Transaction::new(rustledger_core::naive_date(2024, 1, 1).unwrap(), "t");
    for a in ["B", "A", "B", "C"] {
        txn = txn.with_synthesized_posting(Posting::new(a, Amount::new(dec!(1), "USD")));
    }
    let directives = vec![Directive::Transaction(txn)];
    let mut executor = Executor::new(&directives);
    let result = executor
        .execute(
            &parse(
                "SELECT account IN other_accounts, account NOT IN other_accounts, \
                 'A' IN other_accounts, 'B' IN other_accounts, 'Z' IN other_accounts, \
                 account IN accounts, 'Z' NOT IN accounts, payee IN other_accounts",
            )
            .expect("parses"),
        )
        .expect("executes");
    let b = Value::Boolean;
    assert_eq!(
        result.rows,
        vec![
            // B: the other B posting keeps it.
            vec![
                b(true),
                b(false),
                b(true),
                b(true),
                b(false),
                b(true),
                b(true),
                Value::Null
            ],
            // A: its only posting.
            vec![
                b(false),
                b(true),
                b(false),
                b(true),
                b(false),
                b(true),
                b(true),
                Value::Null
            ],
            vec![
                b(true),
                b(false),
                b(true),
                b(true),
                b(false),
                b(true),
                b(true),
                Value::Null
            ],
            // C.
            vec![
                b(false),
                b(true),
                b(true),
                b(true),
                b(false),
                b(true),
                b(true),
                Value::Null
            ],
        ]
    );
}

/// The names `evaluate_column`'s `match` accepts, read from its source.
fn evaluator_column_arms() -> Vec<String> {
    let source = include_str!("evaluation.rs");
    let body = source
        .split_once("fn evaluate_column(")
        .and_then(|(_, rest)| rest.split_once("_ => Err(QueryError::UnknownColumn"))
        .expect("evaluate_column's match is where this test expects it")
        .0;
    let arm = regex::Regex::new(r#"(?m)^\s*"([a-z_]+)" =>"#).expect("regex");
    arm.captures_iter(body).map(|c| c[1].to_string()).collect()
}

/// `POSTING_COLUMNS`, which completion and `.describe` read, is exactly the
/// set of columns the default row evaluator accepts (#2505). Completion used
/// a hand-written list that had drifted: it lacked `accounts`,
/// `other_accounts`, `description`, `posting_flag`, `price`, `filename`,
/// `lineno`, `location`, `type` and `id`.
#[test]
fn posting_columns_match_the_evaluator() {
    let listed: Vec<&str> = POSTING_COLUMNS.iter().map(|c| c.name).collect();
    let unique: std::collections::BTreeSet<&str> = listed.iter().copied().collect();
    assert_eq!(
        unique.len(),
        listed.len(),
        "a name is listed twice: {listed:?}"
    );

    let arms = evaluator_column_arms();
    // Not vacuous if the `match` is reshaped: the pattern must still see a
    // column with a multi-line arm and one at the end.
    assert!(
        arms.len() > 30 && arms.iter().any(|c| c == "cost") && arms.iter().any(|c| c == "id"),
        "the arms came back: {arms:?}",
    );
    let arm_set: std::collections::BTreeSet<&str> = arms.iter().map(String::as_str).collect();
    let missing: Vec<&&str> = arm_set.difference(&unique).collect();
    let extra: Vec<&&str> = unique.difference(&arm_set).collect();
    assert!(
        missing.is_empty() && extra.is_empty(),
        "POSTING_COLUMNS drifted from evaluate_column: not listed {missing:?}, \
         listed but not evaluated {extra:?}",
    );

    // bean-query 0.2.0's `.describe postings`, verbatim and in its order:
    // every one of its columns is listed, with its type (except `id`, an
    // integer here and a hash string there), and in its order.
    let bean_query = [
        ("type", "str"),
        ("id", "int"),
        ("date", "date"),
        ("year", "int"),
        ("month", "int"),
        ("day", "int"),
        ("filename", "str"),
        ("lineno", "int"),
        ("location", "str"),
        ("flag", "str"),
        ("payee", "str"),
        ("narration", "str"),
        ("description", "str"),
        ("tags", "set"),
        ("links", "set"),
        ("posting_flag", "str"),
        ("account", "str"),
        ("other_accounts", "set"),
        ("number", "decimal"),
        ("currency", "str"),
        ("cost_number", "decimal"),
        ("cost_currency", "str"),
        ("cost_date", "date"),
        ("cost_label", "str"),
        ("position", "position"),
        ("price", "amount"),
        ("weight", "amount"),
        ("balance", "inventory"),
        ("meta", "dict"),
        ("entry", "transaction"),
        ("accounts", "set[str]"),
    ];
    let shared: Vec<(&str, &str)> = POSTING_COLUMNS
        .iter()
        .filter(|c| bean_query.iter().any(|(n, _)| *n == c.name))
        .map(|c| (c.name, c.type_name))
        .collect();
    assert_eq!(
        shared, bean_query,
        "`.describe postings` differs from bean-query's"
    );

    // Every listed column runs, and `#postings` has no visible column the
    // default table lacks (its hidden ones are `_`-prefixed).
    let directives = sample_directives();
    for name in &listed {
        let mut executor = Executor::new(&directives);
        let query = parse(&format!("SELECT {name}")).expect("parses");
        if let Err(e) = executor.execute(&query) {
            panic!("`{name}` is listed but `SELECT {name}` fails: {e}");
        }
    }
    let mut executor = Executor::new(&directives);
    let postings = executor
        .execute(&parse("SELECT * FROM #postings").expect("parses"))
        .expect("#postings");
    for column in &postings.columns {
        if column.starts_with('_') {
            continue;
        }
        assert!(
            unique.contains(column.as_str()),
            "`#postings` has `{column}` but POSTING_COLUMNS does not",
        );
    }
}

/// The two postings column lists describe two different shapes on purpose:
/// [`POSTING_COLUMNS`] is the default row source (a `SELECT` with no `FROM`)
/// and `POSTINGS_TABLE_COLUMNS` is the `FROM postings` table. This pins
/// their exact relationship — same names and types, exactly three
/// default-only columns, and one documented order difference — so an edit
/// to either list cannot silently drift from the other.
#[test]
fn postings_column_lists_agree() {
    let default_cols: Vec<(&str, &str)> = POSTING_COLUMNS
        .iter()
        .map(|c| (c.name, c.type_name))
        .collect();
    let from_cols: Vec<(&str, &str)> = system_table_columns("#postings")
        .expect("#postings described")
        .iter()
        .map(|c| (c.name, c.type_name))
        .collect();

    // Every `FROM postings` column is a default-table column of the same
    // type, and what the default table adds is exactly the three columns
    // only a `SELECT` with no `FROM` has.
    let extras: Vec<(&str, &str)> = default_cols
        .iter()
        .filter(|c| !from_cols.contains(c))
        .copied()
        .collect();
    assert_eq!(
        extras,
        [
            ("units", "amount"),
            ("cost", "amount"),
            ("has_cost", "bool")
        ],
        "the default-only columns changed; update this test and both docs"
    );
    let mut shared: Vec<(&str, &str)> = default_cols
        .iter()
        .filter(|c| from_cols.contains(c))
        .copied()
        .collect();

    // The shared columns are in the same order except the documented tail:
    // the default table ends `entry, accounts` (bean-query's `.describe
    // postings` order) and the `FROM` table ends `accounts, entry` (the
    // builder's order).
    assert_eq!(
        from_cols[from_cols.len() - 2..].to_vec(),
        vec![("accounts", "set[str]"), ("entry", "transaction")],
        "the `FROM` table's tail changed; update this test and both docs"
    );
    let n = shared.len();
    shared[n - 2..].reverse();
    assert_eq!(
        shared, from_cols,
        "the postings column lists drifted apart in name, type or order"
    );
}

/// Drift guard for the two hand-kept column lists that decide how a `FROM`
/// filter is evaluated (#2414): `FROM_ENTRY_COLUMNS` (read once per
/// transaction) and `POSTING_ONLY_COLUMNS` (rejected in `PRINT`).
///
/// Neither list can be computed from the row evaluator, which is one big
/// `match`, so this checks them against what the executor actually returns.
/// Every arm of that `match`, every column of the executor's own `#postings`
/// and `#entries` schemas, and every name on either list is evaluated on both postings of a transaction whose
/// postings differ in everything a posting can carry. Then:
///
/// - a column is on the entry list exactly when its two values are equal. A
///   posting column on the list is #2414 again (the first posting answers for
///   the rest), so this direction has no exceptions. The other direction has
///   one: `filename` is the posting's own, which always equals its
///   transaction's, and evaluating it per posting is only slower.
/// - a column is posting-only exactly when a posting row has it and the
///   `#entries` schema does not, which is how the list is defined.
#[test]
fn from_filter_column_lists_match_the_executor() {
    use super::evaluation::{FROM_ENTRY_COLUMNS, POSTING_ONLY_COLUMNS, from_filter_reads_postings};
    use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
    use std::collections::BTreeSet;

    const SRC: &str = r#"
2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-02 * "payee" "narration" #tag ^link
  em: 1
  Assets:A   2 X {10 USD, 2024-01-01, "lbl"} @ 11 USD
    pm: 1
  ! Assets:B  -20 USD
"#;
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", SRC);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(std::path::Path::new("main.beancount"))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let run = |sql: &str| {
        let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
        executor.execute(&parse(sql).expect("parses"))
    };

    let entries_schema: BTreeSet<String> = run("SELECT * FROM #entries")
        .expect("#entries")
        .columns
        .into_iter()
        .collect();
    // The table's whole schema: `SELECT *` gives only its five wildcard
    // columns (#2829).
    let postings_schema: Vec<String> = super::system_table_columns("#postings")
        .expect("#postings")
        .iter()
        .map(|c| c.name.to_string())
        .collect();
    assert!(
        postings_schema.len() > 20,
        "the schema came back: {postings_schema:?}"
    );

    // The row evaluator's own arms, read from its source: the one list that
    // has every posting-row column, including rledger's `units`, `cost` and
    // `has_cost`, which no schema lists. A new arm is checked the day it lands.
    let evaluator_columns = evaluator_column_arms();
    assert!(
        evaluator_columns.len() > 30 && evaluator_columns.iter().any(|c| c == "has_cost"),
        "the arms came back: {evaluator_columns:?}",
    );

    // Not vacuous if the `match` is reshaped (`"a" | "b" =>`, a helper, a
    // table): every schema column and every listed name must be among the
    // arms found, so an arm the pattern stops seeing fails here instead of
    // quietly leaving its column unchecked.
    for name in postings_schema
        .iter()
        .map(String::as_str)
        .chain(FROM_ENTRY_COLUMNS.iter().copied())
        .chain(POSTING_ONLY_COLUMNS.iter().copied())
    {
        assert!(
            evaluator_columns.iter().any(|c| c == name),
            "`{name}` was not found among evaluate_column's arms; update how this test reads them",
        );
    }

    let names: BTreeSet<String> = postings_schema
        .into_iter()
        .chain(evaluator_columns)
        .chain(entries_schema.iter().cloned())
        .chain(FROM_ENTRY_COLUMNS.iter().map(ToString::to_string))
        .chain(POSTING_ONLY_COLUMNS.iter().map(ToString::to_string))
        .collect();

    let mut checked = 0;
    for name in &names {
        let column = Expr::Column(name.clone());
        let Ok(result) = run(&format!("SELECT {name}")) else {
            // Not a posting-row column: an `#entries`-only name. It can be on
            // neither list.
            assert!(
                !FROM_ENTRY_COLUMNS.contains(&name.as_str())
                    && !POSTING_ONLY_COLUMNS.contains(&name.as_str()),
                "`{name}` is listed but a posting row does not have it",
            );
            continue;
        };
        assert_eq!(result.rows.len(), 2, "`{name}`: one row per posting");
        let differs = format!("{:?}", result.rows[0][0]) != format!("{:?}", result.rows[1][0]);
        let per_posting = from_filter_reads_postings(&column);
        if differs {
            assert!(
                per_posting,
                "`{name}` differs between the postings of one transaction, so a FROM \
                 filter on it must be evaluated per posting (#2414); take it off \
                 FROM_ENTRY_COLUMNS",
            );
        } else if name != "filename" {
            assert!(
                !per_posting,
                "`{name}` is the same on every posting of a transaction; add it to \
                 FROM_ENTRY_COLUMNS",
            );
        }
        assert_eq!(
            POSTING_ONLY_COLUMNS.contains(&name.as_str()),
            !entries_schema.contains(name),
            "`{name}`: POSTING_ONLY_COLUMNS holds exactly the posting-row columns \
             that #entries lacks",
        );
        checked += 1;
    }
    // Self-check: the fixture really does tell the two kinds apart.
    assert!(checked > 25, "only {checked} columns were evaluated");
    assert!(from_filter_reads_postings(&Expr::Column("account".into())));
    assert!(!from_filter_reads_postings(&Expr::Column(
        "narration".into()
    )));
}

/// Every system table's described columns ([`system_table_columns`], what the
/// REPL's `.describe` prints, #2634) are the columns its builder creates, in
/// order, and each column's type is the type of the values the builder puts
/// there. The builders create their tables from those same definitions, so
/// this guards the types and the name lookup; the hidden `_`- and NUL-named
/// columns `#postings` keeps for functions are the only extras allowed.
#[test]
fn system_tables_describe_their_real_columns() {
    use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};

    const LEDGER: &str = r#"option "operating_currency" "USD"
2024-01-01 commodity HOOL
  name: "Hooli"
2024-01-01 open Assets:Bank USD "STRICT"
2024-01-01 open Assets:Stock
2024-01-01 open Equity:Opening
2024-01-01 open Expenses:Food
2024-01-02 pad Assets:Bank Equity:Opening
2024-01-03 balance Assets:Bank 1000 USD
2024-01-04 * "Shop" "lunch" #food ^trip
  note: "x"
  ! Expenses:Food   10 USD
    flag: "y"
  Assets:Bank
2024-01-05 * "Broker" "buy"
  Assets:Stock    2 HOOL {100 USD, 2024-01-05, "lot"} @ 101 USD
  Assets:Bank  -200 USD
2024-01-06 price HOOL 110 USD
2024-01-07 event "location" "Paris"
  kk: "v"
2024-01-08 note Assets:Bank "called" #call ^ref
2024-01-09 document Assets:Bank "statement.pdf" #doc ^ref
2024-01-10 balance Assets:Bank 700 ~ 1 USD
2024-01-11 query "q" "SELECT 1"
2024-01-12 custom "budget" "x"
2024-12-31 close Expenses:Food
"#;

    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", LEDGER);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(std::path::Path::new("main.beancount"))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    let source = ledger
        .directives
        .iter()
        .find(|spanned| {
            matches!(
                &spanned.value,
                Directive::Balance(balance) if balance.date == date(2024, 1, 10)
            )
        })
        .map(|spanned| (spanned.file_id, spanned.span))
        .expect("balance source");
    executor.set_balance_discrepancies([rustledger_loader::BalanceDiscrepancy {
        source: Some(source),
        date: date(2024, 1, 10),
        account: "Assets:Bank".into(),
        amount: Amount::new(dec!(90), "USD"),
        asserted: dec!(700),
    }]);

    // A value of `value`'s kind can sit in a column `.describe` calls
    // `declared`. NULL fits anywhere; the structured and set kinds answer to
    // the several names bean-query uses for them.
    let fits = |declared: &str, value: &Value| match value {
        Value::Null => true,
        Value::Object(_) => {
            matches!(
                declared,
                "metadata" | "dict" | "transaction" | "open" | "close"
            )
        }
        Value::Metadata(_) | Value::TableMeta(_) => matches!(declared, "metadata" | "dict"),
        Value::StringSet(_) | Value::StringList(_) | Value::Set(_) => {
            matches!(declared, "set" | "frozenset" | "set[str]")
        }
        other => other.type_name() == declared,
    };

    let tables = [
        "#prices",
        "#balances",
        "#commodities",
        "#events",
        "#notes",
        "#documents",
        "#accounts",
        "#transactions",
        "#entries",
        "#postings",
    ];
    for name in tables {
        let described = system_table_columns(name).unwrap_or_else(|| panic!("{name} undescribed"));
        // A query naming every column, so `#postings` fills the ones it
        // builds only on demand (`balance`, `meta`, `entry`, ...).
        let all: Vec<&str> = described.iter().map(|c| c.name).collect();
        let sql = format!("SELECT {} FROM {name}", all.join(", "));
        let Query::Select(query) = parse(&sql).expect("parses") else {
            unreachable!()
        };
        let table = executor
            .get_builtin_table(name, &query)
            .expect("builds")
            .unwrap_or_else(|| panic!("{name} is not a table"));
        // Every spelling a query's `FROM` and `.describe` accept — bare or
        // `#`, any case — resolves to the same table (the parity
        // `system_table_columns` claims, spelled out).
        for spelling in [
            name.to_string(),
            name[1..].to_string(),
            name.to_uppercase(),
            name[1..].to_uppercase(),
        ] {
            assert_eq!(
                system_table_columns(&spelling),
                Some(described),
                "system_table_columns({spelling})"
            );
            let sql = format!("SELECT {} FROM {spelling}", all.join(", "));
            let Query::Select(q) = parse(&sql).expect("parses") else {
                unreachable!()
            };
            let t = executor
                .get_builtin_table(&spelling, &q)
                .expect("builds")
                .unwrap_or_else(|| panic!("{spelling} is not a table"));
            assert_eq!(
                &t.columns[..all.len().min(t.columns.len())],
                all.as_slice(),
                "get_builtin_table({spelling}) columns"
            );
        }

        let names: Vec<&str> = described.iter().map(|c| c.name).collect();
        let (real, internal) = table.columns.split_at(names.len().min(table.columns.len()));
        assert_eq!(real, names.as_slice(), "{name}: described columns differ");
        assert!(
            internal
                .iter()
                .all(|c| c.starts_with('_') || c.starts_with('\0')),
            "{name}: undescribed columns {internal:?}"
        );
        assert!(
            !table.rows.is_empty(),
            "{name}: the ledger gives it no rows"
        );
        // The builder's rows have one value per column, so a column dropped
        // from (or added to) the definition without its value is caught.
        assert!(
            table
                .rows
                .iter()
                .all(|row| row.len() == table.columns.len()),
            "{name}: rows and columns differ in width"
        );

        for (i, column) in described.iter().enumerate() {
            let values: Vec<&Value> = table.rows.iter().map(|row| &row[i]).collect();
            for value in &values {
                assert!(
                    fits(column.type_name, value),
                    "{name}.{}: described as {} but holds {value:?}",
                    column.name,
                    column.type_name,
                );
            }
            // Not vacuous: every column holds a real value somewhere.
            assert!(
                values.iter().any(|v| !matches!(v, Value::Null)),
                "{name}.{} is NULL on every row of the test ledger",
                column.name
            );
        }

        // Every described column is one a query can name.
        for column in described {
            let query = parse(&format!("SELECT {} FROM {name}", column.name)).expect("parses");
            if let Err(e) = executor.execute(&query) {
                panic!(
                    "{name}.{} is described but cannot be selected: {e}",
                    column.name
                );
            }
        }
    }
    assert_eq!(system_table_columns("#nope"), None);
    assert_eq!(system_table_columns("nope"), None);
    let Query::Select(query) = parse("SELECT * FROM #nope").expect("parses") else {
        unreachable!()
    };
    assert!(
        executor
            .get_builtin_table("#nope", &query)
            .expect("no error")
            .is_none()
    );
}

/// `UpperName` is `to_uppercase`, inline or not: an ASCII name of any case,
/// one at and past the inline length, and non-ASCII text (`ß` upper-cases
/// to two characters, which only `to_uppercase` knows).
#[test]
fn test_upper_name_matches_to_uppercase() {
    let long = "a".repeat(33);
    let exact = "b".repeat(32);
    for name in [
        "",
        "sum",
        "Sum",
        "SUM",
        "getitem",
        "commodity_meta",
        "x1_y2",
        &long,
        &exact,
        "straße",
        "ümlaut",
        "日本",
    ] {
        assert_eq!(UpperName::new(name).as_str(), name.to_uppercase(), "{name}");
    }
}

/// Q-6 drift guard: `STRUCTURED_TYPES`, the list `check_static_types` refuses
/// an attribute by, is exactly what each structured value answers. Every
/// object (transaction, `open`, `close`, cost) has exactly the listed keys,
/// so an attribute added to a builder but not to the list (refused though it
/// exists) or listed but not built (NULL in every row, the typo-hiding bug
/// this list exists to end) fails here; every listed attribute of an amount,
/// position and date reads without error, and an unlisted one is refused.
#[test]
fn test_structured_types_match_the_values() {
    use std::collections::BTreeSet;

    let listed = |type_name: &str| -> BTreeSet<&'static str> {
        super::evaluation::STRUCTURED_TYPES
            .iter()
            .find(|(name, _)| *name == type_name)
            .unwrap_or_else(|| panic!("{type_name} is not listed"))
            .1
            .iter()
            .map(|(attribute, _)| *attribute)
            .collect()
    };
    let keys = |value: &Value| -> BTreeSet<String> {
        match value {
            Value::Object(obj) => obj.keys().cloned().collect(),
            other => panic!("not an object: {other:?}"),
        }
    };
    let as_strings =
        |set: BTreeSet<&str>| -> BTreeSet<String> { set.into_iter().map(String::from).collect() };

    // A transaction with every field filled, so none is left out.
    let txn = Transaction::new(date(2024, 1, 15), "Coffee")
        .with_payee("Shop")
        .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(1), "USD")));
    assert_eq!(
        keys(&Executor::entry_object(&txn, None)),
        as_strings(listed("transaction"))
    );
    assert_eq!(
        keys(&Executor::cost_object(&rustledger_core::Cost::new(
            dec!(1),
            "USD"
        ))),
        as_strings(listed("cost"))
    );

    let directives = vec![
        Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Assets:A")),
        Directive::Close(rustledger_core::Close::new(date(2024, 2, 1), "Assets:A")),
    ];
    let mut executor = Executor::new(&directives);
    let rows = executor
        .execute(&parse("SELECT open, close FROM #accounts").unwrap())
        .unwrap()
        .rows;
    assert_eq!(keys(&rows[0][0]), as_strings(listed("open")));
    assert_eq!(keys(&rows[0][1]), as_strings(listed("close")));

    let typed = [
        ("amount", Value::Amount(Amount::new(dec!(1), "USD"))),
        (
            "position",
            Value::Position(Box::new(Position::with_cost(
                Amount::new(dec!(1), "HOOL"),
                rustledger_core::Cost::new(dec!(2), "USD"),
            ))),
        ),
        ("date", Value::Date(date(2024, 1, 15))),
    ];
    for (type_name, value) in typed {
        for attribute in listed(type_name) {
            assert!(
                Executor::eval_attribute(value.clone(), attribute).is_ok(),
                "{type_name}.{attribute}"
            );
        }
        assert!(
            Executor::eval_attribute(value, "nope").is_err(),
            "{type_name}.nope"
        );
    }
}

#[test]
fn test_select_distinct_ignores_hidden_order_by_and_unselected_group_by() {
    let tx = |d, narration, amt| {
        Directive::Transaction(
            Transaction::new(d, narration)
                .with_flag('*')
                .with_synthesized_posting(Posting::new("Expenses:Food", Amount::new(amt, "USD")))
                .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(-amt, "USD"))),
        )
    };
    let directives = vec![
        Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Assets:Cash")),
        Directive::Open(rustledger_core::Open::new(
            date(2024, 1, 1),
            "Expenses:Food",
        )),
        tx(date(2024, 1, 2), "Apples", dec!(10.00)),
        tx(date(2024, 1, 3), "Pears", dec!(20.00)),
    ];

    let mut executor = Executor::new(&directives);
    let ordered = executor
        .execute(&parse("SELECT DISTINCT account ORDER BY date").unwrap())
        .unwrap();
    assert_eq!(
        ordered.rows,
        vec![
            vec![Value::String("Expenses:Food".to_string())],
            vec![Value::String("Assets:Cash".to_string())],
        ]
    );

    let grouped = executor
        .execute(&parse("SELECT DISTINCT count(*) GROUP BY date").unwrap())
        .unwrap();
    assert_eq!(grouped.rows, vec![vec![Value::Integer(2)]]);

    let table_grouped = executor
        .execute(&parse("SELECT DISTINCT count(*) FROM #postings GROUP BY date").unwrap())
        .unwrap();
    assert_eq!(table_grouped.rows, vec![vec![Value::Integer(2)]]);

    // Also cover the parallel non-aggregate path (>= PARALLEL_THRESHOLD postings).
    let mut large = vec![
        Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Assets:Cash")),
        Directive::Open(rustledger_core::Open::new(
            date(2024, 1, 1),
            "Expenses:Food",
        )),
    ];
    for idx in 0..600u32 {
        let d = date(
            2024 + (idx / 336) as i32,
            ((idx / 28) % 12) + 1,
            (idx % 28) + 1,
        );
        large.push(tx(d, "Item", dec!(1.00)));
    }
    let mut large_exec = Executor::new(&large);
    let large_ordered = large_exec
        .execute(&parse("SELECT DISTINCT account ORDER BY date").unwrap())
        .unwrap();
    assert_eq!(
        large_ordered.rows,
        vec![
            vec![Value::String("Expenses:Food".to_string())],
            vec![Value::String("Assets:Cash".to_string())],
        ]
    );
}

/// The A/B/A ledger of #3475: `Expenses:A` on the 1st and 5th, `Expenses:B`
/// on the 3rd, each against `Assets:Cash`.
fn distinct_aba_directives() -> Vec<Directive> {
    let tx = |d, narration, account| {
        Directive::Transaction(
            Transaction::new(d, narration)
                .with_flag('*')
                .with_synthesized_posting(Posting::new(account, Amount::new(dec!(1), "USD")))
                .with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(dec!(-1), "USD"),
                )),
        )
    };
    vec![
        Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Assets:Cash")),
        Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Expenses:A")),
        Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Expenses:B")),
        tx(date(2024, 1, 1), "a1", "Expenses:A"),
        tx(date(2024, 1, 3), "b3", "Expenses:B"),
        tx(date(2024, 1, 5), "a5", "Expenses:A"),
    ]
}

fn distinct_column(executor: &mut Executor<'_>, query: &str) -> Vec<String> {
    executor
        .execute(&parse(query).unwrap())
        .unwrap()
        .rows
        .into_iter()
        .map(|row| match row.as_slice() {
            [Value::String(s)] => s.clone(),
            [Value::Integer(n)] => n.to_string(),
            [first, ..] => format!("{first:?}"),
            [] => String::new(),
        })
        .collect()
}

/// DISTINCT keeps the first row of each value in ORDER BY order, not in
/// ledger order: `Expenses:A`'s latest posting (the 5th) sorts it before
/// `Expenses:B` (the 3rd) under `ORDER BY date DESC`. Deduplicating while
/// building the rows kept A's posting of the 1st and put A last (#3475).
/// Every expectation is bean-query 0.2.0's output on the same ledger.
#[test]
fn test_select_distinct_keeps_first_row_in_sorted_order() {
    let directives = distinct_aba_directives();
    let mut executor = Executor::new(&directives);
    let a_then_b = vec!["Expenses:A".to_string(), "Expenses:B".to_string()];

    for query in [
        // Posting path.
        "SELECT DISTINCT account WHERE account ~ 'Expenses' ORDER BY date DESC",
        // #postings table path.
        "SELECT DISTINCT account FROM #postings WHERE account ~ 'Expenses' ORDER BY date DESC",
        // Subquery path.
        "SELECT DISTINCT account FROM (SELECT account, date WHERE account ~ 'Expenses') \
         ORDER BY date DESC",
    ] {
        assert_eq!(distinct_column(&mut executor, query), a_then_b, "{query}");
    }

    // Aggregate path: groups keyed by an unselected date collapse to one row
    // per account, placed by the latest group.
    let grouped = executor
        .execute(
            &parse(
                "SELECT DISTINCT account, count(*) AS c WHERE account ~ 'Expenses' \
                 GROUP BY account, date ORDER BY date DESC",
            )
            .unwrap(),
        )
        .unwrap();
    assert_eq!(
        grouped.rows,
        vec![
            vec![Value::String("Expenses:A".to_string()), Value::Integer(1)],
            vec![Value::String("Expenses:B".to_string()), Value::Integer(1)],
        ]
    );
    // Each surviving aggregate row keeps its own GROUP BY key (#988).
    assert_eq!(grouped.rows.len(), grouped.row_group_keys.len());
    assert_eq!(
        grouped.group_key(0),
        Some(
            [
                Value::String("Expenses:A".to_string()),
                Value::Date(date(2024, 1, 5))
            ]
            .as_slice()
        )
    );

    // Table-aggregate path.
    let table_grouped = executor
        .execute(
            &parse(
                "SELECT DISTINCT account, count(*) AS c FROM #postings \
                 WHERE account ~ 'Expenses' GROUP BY account, date ORDER BY date DESC",
            )
            .unwrap(),
        )
        .unwrap();
    assert_eq!(table_grouped.rows, grouped.rows);
}

/// LIMIT counts distinct rows: it applies after DISTINCT, as in bean-query.
#[test]
fn test_select_distinct_limit_counts_distinct_rows() {
    let directives = distinct_aba_directives();
    let mut executor = Executor::new(&directives);
    assert_eq!(
        distinct_column(
            &mut executor,
            "SELECT DISTINCT account WHERE account ~ 'Expenses' ORDER BY date DESC LIMIT 1"
        ),
        vec!["Expenses:A".to_string()]
    );
    assert_eq!(
        distinct_column(
            &mut executor,
            "SELECT DISTINCT account FROM #postings ORDER BY date DESC LIMIT 2"
        ),
        vec!["Expenses:A".to_string(), "Assets:Cash".to_string()]
    );
    // Without ORDER BY: first-occurrence order, LIMIT after DISTINCT.
    assert_eq!(
        distinct_column(&mut executor, "SELECT DISTINCT account LIMIT 2"),
        vec!["Expenses:A".to_string(), "Assets:Cash".to_string()]
    );
    assert_eq!(
        distinct_column(&mut executor, "SELECT DISTINCT account"),
        vec![
            "Expenses:A".to_string(),
            "Assets:Cash".to_string(),
            "Expenses:B".to_string()
        ]
    );
}

/// The parallel posting path (at least `PARALLEL_THRESHOLD` postings) also
/// deduplicates after ORDER BY: the last transaction is `Expenses:A`, so A
/// and its `Assets:Cash` leg come first under `ORDER BY date DESC`.
#[test]
fn test_select_distinct_after_order_by_parallel_path() {
    let mut directives = vec![
        Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Assets:Cash")),
        Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Expenses:A")),
        Directive::Open(rustledger_core::Open::new(date(2024, 1, 1), "Expenses:B")),
    ];
    for idx in 0..=600u32 {
        let d = date(
            2024 + (idx / 336) as i32,
            ((idx / 28) % 12) + 1,
            (idx % 28) + 1,
        );
        let account = if idx % 2 == 0 {
            "Expenses:A"
        } else {
            "Expenses:B"
        };
        directives.push(Directive::Transaction(
            Transaction::new(d, "Item")
                .with_flag('*')
                .with_synthesized_posting(Posting::new(account, Amount::new(dec!(1), "USD")))
                .with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(dec!(-1), "USD"),
                )),
        ));
    }
    let mut executor = Executor::new(&directives);
    assert_eq!(
        distinct_column(&mut executor, "SELECT DISTINCT account ORDER BY date DESC"),
        vec![
            "Expenses:A".to_string(),
            "Assets:Cash".to_string(),
            "Expenses:B".to_string()
        ]
    );
}

/// `dedup_rows` keeps the first of each row with its own GROUP BY key, and
/// compares rows by `Value::same_value` rather than by 64-bit hash alone (a
/// tag set's order does not count, as a frozenset's does not).
#[test]
fn test_dedup_rows_keeps_first_and_its_sidecar() {
    let mut result = QueryResult::new(vec!["tags".to_string()]);
    let tags_ab = Value::StringSet(vec!["a".to_string(), "b".to_string()]);
    let tags_reversed = Value::StringSet(vec!["b".to_string(), "a".to_string()]);
    let c = Value::StringSet(vec!["c".to_string()]);
    result.add_aggregate_row(vec![tags_ab.clone()], vec![Value::Integer(1)]);
    result.add_aggregate_row(vec![c.clone()], vec![Value::Integer(2)]);
    result.add_aggregate_row(vec![tags_reversed], vec![Value::Integer(3)]);
    result.add_aggregate_row(vec![c.clone()], vec![Value::Integer(4)]);
    result.dedup_rows();
    assert_eq!(result.rows, vec![vec![tags_ab], vec![c]]);
    assert_eq!(result.group_key(0), Some([Value::Integer(1)].as_slice()));
    assert_eq!(result.group_key(1), Some([Value::Integer(2)].as_slice()));
    assert_eq!(result.row_group_keys.len(), 2);
}

#[test]
fn test_prices_meta_lineno_filename_and_source_order() {
    use rustledger_loader::SourceMap;
    use rustledger_parser::{Span, Spanned};

    let mut source_map = SourceMap::new();
    let source = "2020-01-01 open Assets:Cash\n2020-01-02 price ZZZ 2.00 USD\n2020-01-02 price AAA 1.10 USD\n";
    let file_id =
        u16::try_from(source_map.add_file("prices.beancount".into(), source.into())).unwrap();

    let line_span = |needle: &str| {
        let start = source.find(needle).unwrap();
        Span::new(start, start + needle.len())
    };
    let mut aaa_meta: Metadata = Metadata::default();
    aaa_meta.insert("note".to_string(), MetaValue::String("spot".to_string()));
    let mut aaa_price =
        rustledger_core::Price::new(date(2020, 1, 2), "AAA", Amount::new(dec!(1.10), "USD"));
    aaa_price.meta = aaa_meta.into();

    let spanned = vec![
        Spanned {
            value: Directive::Open(rustledger_core::Open::new(date(2020, 1, 1), "Assets:Cash")),
            span: line_span("2020-01-01 open Assets:Cash"),
            file_id,
        },
        Spanned {
            value: Directive::Price(rustledger_core::Price::new(
                date(2020, 1, 2),
                "ZZZ",
                Amount::new(dec!(2.00), "USD"),
            )),
            span: line_span("2020-01-02 price ZZZ 2.00 USD"),
            file_id,
        },
        Spanned {
            value: Directive::Price(aaa_price),
            span: line_span("2020-01-02 price AAA 1.10 USD"),
            file_id,
        },
    ];

    let mut executor = Executor::new_with_sources(&spanned, &source_map);
    // Source order within a date, as bean-query: ZZZ (line 2) before AAA
    // (line 3). Not `(date, currency)`, the order before #3493.
    let res = executor
        .execute(
            &parse(
                "SELECT currency, meta('filename'), meta('lineno'), meta('note'), meta \
                 FROM #prices",
            )
            .unwrap(),
        )
        .unwrap();
    // The `meta` column holds the location too, as bean-query's (#3517);
    // only rendering hides it (#2162).
    let meta = |lineno: i64, note: Option<&str>| {
        let mut map = std::collections::BTreeMap::from([
            (
                "filename".to_string(),
                Value::String("prices.beancount".to_string()),
            ),
            ("lineno".to_string(), Value::Integer(lineno)),
        ]);
        if let Some(note) = note {
            map.insert("note".to_string(), Value::String(note.to_string()));
        }
        Value::TableMeta(Box::new(map))
    };
    assert_eq!(
        res.rows,
        vec![
            vec![
                Value::String("ZZZ".to_string()),
                Value::String("prices.beancount".to_string()),
                Value::Integer(2),
                Value::Null,
                meta(2, None),
            ],
            vec![
                Value::String("AAA".to_string()),
                Value::String("prices.beancount".to_string()),
                Value::Integer(3),
                Value::String("spot".to_string()),
                meta(3, Some("spot")),
            ],
        ]
    );

    // SELECT * keeps bean-query's three columns, without `meta`, with or
    // without a location query.
    for query in [
        "SELECT * FROM #prices",
        "SELECT * FROM #prices WHERE meta('lineno') > 0",
    ] {
        let all = executor.execute(&parse(query).unwrap()).unwrap();
        assert_eq!(all.columns, vec!["date", "currency", "amount"], "{query}");
        assert_eq!(all.rows.len(), 2, "{query}");
    }
}

/// The calls the static check refuses (`refuse_call`) are refused by the
/// evaluator too, in bean-query's words, so `FUNCTIONS` and the evaluator
/// cannot drift apart: a value whose type is known only when its row is read
/// (a metadata value) is refused as the same call on a typed argument is
/// before any row is read. Every argument count of every function that
/// `signatures::takes_argument_count` says it does not take, and an unknown
/// name, each on a NULL, an integer, a string and a date; and every
/// combination of argument types, of every count each function takes, that
/// `signatures::has_signature` says no signature takes (#3606).
#[test]
fn test_static_call_refusals_are_refused_by_the_evaluator() {
    use super::signatures::{FUNCTIONS, has_signature, takes_argument_count};
    let directives = sample_directives();
    let executor = Executor::new(&directives);
    let samples = [
        (Value::Null, "nonetype"),
        (Value::Integer(1), "int"),
        (Value::String("Assets:Bank:Checking".to_string()), "str"),
        (Value::Date(date(2024, 1, 15)), "date"),
    ];
    let names: std::collections::BTreeSet<&str> = FUNCTIONS
        .iter()
        .map(|s| s.name)
        .chain(["dect"])
        // An aggregate is evaluated over its group, not here, and its
        // argument count checked there; the static check refuses one with
        // another (`tests/no_function_matches_test.rs`).
        .filter(|name| !Executor::is_aggregate_function(name))
        .collect();
    let mut refused = 0;
    for name in names {
        for count in (0..=4).filter(|count| !takes_argument_count(name, *count)) {
            for (sample, type_name) in &samples {
                let args = vec![sample.clone(); count];
                let expected = format!(
                    r#"no function matches "{name}({})" name and argument types"#,
                    vec![*type_name; count].join(", ")
                );
                match executor.evaluate_function_on_values(name, &args) {
                    Err(error) => assert_eq!(error.to_string(), expected),
                    Ok(value) => panic!("{name} of {args:?} answered {value:?}"),
                }
                refused += 1;
            }
        }
    }
    // Not vacuous: most functions take one or two counts of five.
    assert!(refused > 1000, "{refused}");

    // The types: every argument count each function takes, every argument
    // a sample of each type (strings that name an account, a currency, a
    // date, an interval and a unit, so a function reading one finds it),
    // and each combination of types no signature takes refused (#3606).
    let mut directives = sample_directives();
    let mut hool_meta = Metadata::default();
    hool_meta.insert("name".to_string(), MetaValue::String("Hooli".to_string()));
    directives.push(Directive::Commodity(rustledger_core::Commodity {
        date: date(2024, 1, 1),
        currency: "HOOL".into(),
        meta: hool_meta.clone().into(),
    }));
    directives.push(Directive::Price(rustledger_core::Price {
        date: date(2024, 1, 1),
        currency: "HOOL".into(),
        amount: Amount::new(dec!(6), "USD"),
        meta: Default::default(),
    }));
    let executor = Executor::new(&directives);
    let position = rustledger_core::Position::with_cost(
        Amount::new(dec!(2), "HOOL"),
        rustledger_core::Cost::new(dec!(5), "USD"),
    );
    let mut inventory = rustledger_core::Inventory::new();
    inventory.add(position.clone()).expect("add");
    let interval = executor
        .evaluate_function_on_values("interval", &[Value::String("1 day".to_string())])
        .expect("interval('1 day')");
    let samples: Vec<Value> = vec![
        Value::Integer(1),
        Value::Number(dec!(1.5)),
        Value::Number(dec!(2)),
        Value::String("Assets:Bank:Checking".to_string()),
        Value::String("HOOL".to_string()),
        Value::String("USD".to_string()),
        Value::String("2024-01-15".to_string()),
        Value::String("1 day".to_string()),
        Value::String("month".to_string()),
        Value::Boolean(true),
        Value::Date(date(2024, 1, 15)),
        Value::Amount(Amount::new(dec!(5), "USD")),
        Value::Position(Box::new(position)),
        Value::Inventory(std::sync::Arc::new(inventory)),
        Value::StringSet(vec!["t1".to_string()]),
        Value::Metadata(Box::new(hool_meta)),
        interval,
    ];
    let names: std::collections::BTreeSet<&str> = FUNCTIONS
        .iter()
        .map(|s| s.name)
        .filter(|name| !Executor::is_aggregate_function(name))
        .collect();
    let mut answered = std::collections::BTreeSet::new();
    let mut refused = 0;
    for name in names {
        for count in (1..=3).filter(|count| takes_argument_count(name, *count)) {
            let mut index = vec![0; count];
            loop {
                let args: Vec<Value> = index.iter().map(|i| samples[*i].clone()).collect();
                let types: Vec<&'static str> = args.iter().map(Value::type_name).collect();
                if !has_signature(name, &types) {
                    let expected = format!(
                        r#"no function matches "{name}({})" name and argument types"#,
                        types.join(", ")
                    );
                    match executor.evaluate_function_on_values(name, &args) {
                        Err(error) if error.to_string() == expected => refused += 1,
                        Ok(_) | Err(_) => {
                            answered.insert(format!("{name}({})", types.join(", ")));
                        }
                    }
                }
                let Some(slot) = index.iter().rposition(|i| *i + 1 < samples.len()) else {
                    break;
                };
                index[slot] += 1;
                index[slot + 1..].fill(0);
            }
        }
    }
    assert_eq!(
        answered,
        std::collections::BTreeSet::<String>::new(),
        "answered, or refused in other words, with no signature"
    );
    assert!(refused > 10_000, "{refused}");
}
