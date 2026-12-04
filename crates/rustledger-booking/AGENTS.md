# Booking Crate Guidelines

This document provides context for AI assistants working on the rustledger-booking crate.

## Overview

This crate handles transaction interpolation, balancing, and padding. It implements the core double-entry bookkeeping logic.

## Architecture

| File | Purpose |
|------|---------|
| `lib.rs` | Public API, tolerance/residual calculations (`transaction_tolerances`, `calculate_residual`, `calculate_residual_precise`) |
| `book.rs` | `BookingEngine`: lot matching, cost resolution, capital gains, applying transactions to the running inventories |
| `interpolate.rs` | Fill in missing amounts to balance transactions |
| `pad.rs` | Expand pad directives into balance adjustments |
| `record.rs` | `BookingRecord`: what booking computed, for Late validation to read instead of recomputing |
| `unread.rs` | `UnreadInventories`: the accounts whose running inventory booking never reads |

The parallel booking of large ledgers lives in the loader (`rustledger-loader/src/parallel_booking.rs`); the lot-matching methods themselves are on `rustledger_core::Inventory` (`crates/rustledger-core/src/inventory/booking.rs`).

## Core Concepts

### Interpolation

When a transaction has exactly one posting without an amount per currency, that amount is calculated to balance the transaction:

```
2024-01-15 * "Groceries"
  Expenses:Food  50.00 USD
  Assets:Cash              ; <- Inferred as -50.00 USD
```

### Tolerance

Decimal precision varies by currency. Tolerance is the maximum acceptable rounding error:

- `0.005` for 2-decimal currencies (USD, EUR)
- `0.00005` for 4-decimal currencies (BTC)

### Residual

The imbalance after summing all postings. Must be within tolerance for a valid transaction.

## Critical Rules

### Correctness is Paramount

Booking affects financial calculations. Double-check:

- Sign handling (positive/negative amounts)
- Currency isolation (never mix different currencies)
- Tolerance precision (use `Decimal`, not `f64`)

### Match Python Beancount Behavior

The booking logic MUST match Python beancount exactly. When implementing:

1. Read the Python source in `beancount/parser/booking_full.py`
1. Create test cases comparing both implementations
1. Document any intentional differences

### No Floating Point

Always use `rust_decimal::Decimal`:

```rust
// Good
let amount = Decimal::new(500, 2); // 5.00

// Bad - floating point errors
let amount = 5.00_f64;
```

## Testing

### Required Tests for Booking Changes

1. **Simple transactions**: One currency, two postings
1. **Multi-currency**: Each currency balances independently
1. **Cost basis**: Stock purchases with cost specs
1. **Price annotations**: Currency conversions
1. **Edge cases**: Zero amounts, maximum precision

### Test Commands

```bash
# Unit tests
cargo test -p rustledger-booking

# Differential booking fuzz against Python beancount (needs beancount
# importable and a release rledger; see the script's docstring). The
# semantic differential, scripts/compat-semantic-parity.py, runs in CI.
python3 scripts/compat-booking-fuzz.py --rledger target/release/rledger
```

## Common Tasks

### Adding a New Booking Method

1. Add a variant to `rustledger_core::BookingMethod`
1. Implement its lot selection in `rustledger-core/src/inventory/booking.rs`
1. Add comprehensive test cases
1. Compare with Python beancount (`scripts/compat-booking-fuzz.py`)

### Debugging Balance Errors

1. Print residuals: `dbg!(calculate_residual(&transaction))`
1. Check tolerance: `dbg!(calculate_tolerance(&amounts))`
1. Verify signs: positive = debit, negative = credit
