---
title: Error Codes Reference
description: Validation errors and how to fix them
---

# Error Codes Reference

This page documents the diagnostics `rledger check` can report: load, parse, validation, booking, option and plugin errors. `rledger explain CODE` prints the explanation of any code `rledger check` prints (`rledger explain` lists them all).

## Error Format

`rledger check` prints each error with its code, its message, and the source lines it points at:

```text
E1001

  x Account Expenses:X was never opened
   ,-[ledger.beancount:2:1]
 1 |     2024-01-01 open Assets:A
 2 | ,-> 2024-01-02 * "x"
 3 | |     Assets:A  1 USD
 4 | |->   Expenses:X
   : `---- here
   `----
✗ 1 error
```

Some diagnostics, such as option and plugin errors, are printed on one line:

```text
ledger.beancount:2: warning[E7010]: Option "account_previous_balances" names a leaf under the equity root, ...
```

`rledger check --format json` gives every diagnostic as a record with its file, line and column range, severity, phase, code and message.

Errors are listed in the order bean-check lists them, pass by pass: load and parse errors first, then booking errors (`E3002`, `E4xxx`), a missing document (`E8001`), the plugins' errors, pad (`E2003`) and balance assertions (`E2001`), then the validation passes in beancount's order: open and close (`E1002`, `E1004`), unknown and inactive accounts (`E1001`, `E1003`), currency constraints (`E5002`), duplicate balances (`E2006`), duplicate commodities (`E5004`) and unbalanced transactions (`E3001`). Within a pass, findings come in entry order, and one transaction's unknown accounts in account order. Columns count characters, not bytes.

## Error Code Categories

| Range | Category |
|-------|----------|
| E0xxx | Load errors (files and includes) |
| Pxxxx | Parse errors |
| E1xxx | Account errors |
| E2xxx | Balance errors |
| E3xxx | Transaction errors |
| E4xxx | Booking/lot errors |
| E5xxx | Currency errors |
| E7xxx | Option errors |
| E8xxx | Document and plugin errors |
| E10xxx | Date warnings/info |
| E11xxx | Budget errors |
| `BOOK` | Booking or interpolation failures no E4xxx code describes |
| `PLUGIN` | Errors and warnings a plugin reports |
| `LOAD` | A file's parse errors folded into one, from a program that runs the pipeline without taking them out first |

## Load Errors (E0xxx)

Raised while reading the ledger file and the files it `include`s. An error about an included file is reported at its `include` line.

| Code | Meaning |
|------|---------|
| E0001 | A file cannot be read: missing, unreadable, or a directory |
| E0002 | Include cycle, reported at the `include` that closed it |
| E0003 | An `include` path escapes the ledger directory |
| E0004 | A file included more than once ("Duplicate filename", as in beancount), or an encrypted file that cannot be decrypted |
| E0005 | A glob `include` matches no files |
| E0006 | A glob `include` pattern is invalid |
| E0007 | The include tree loads more files than the loader's limit |

## Parse Errors (Pxxxx)

Parse errors follow beancount's grammar: a line beancount reports gets as many errors as `bean-check` gives it, and a line its error recovery swallows gets none. A directive beancount's grammar discards is left out of the loaded ledger, so it causes no follow-on balance or account errors. Most syntax errors are `P0012`, whose message names the offending token. Run `rledger explain P0012` (or any other code) for the details.

| Code | Meaning |
|------|---------|
| P0001 | Unexpected character |
| P0002 | Unexpected end of file |
| P0003 | Expected a different token |
| P0004 | Invalid date |
| P0005 | Invalid number |
| P0006 | Invalid account |
| P0007 | Invalid currency |
| P0008 | Unclosed string |
| P0009 | Invalid escape sequence |
| P0010 | Missing required field |
| P0011 | Indentation error |
| P0012 | Syntax error (also bytes that are not UTF-8, one error per invalid run) |
| P0013 | Missing final newline |
| P0014 | Expected an account name |
| P0015 | Invalid date value |
| P0016 | Expected an amount |
| P0017 | Expected a currency after a number |
| P0018 | Invalid account format |
| P0019 | Expected a directive after the date |
| P0020 | `poptag` of a tag never pushed |
| P0021 | `pushtag` never popped |
| P0022 | `popmeta` of a key never pushed |
| P0023 | `pushmeta` never popped |
| P0024 | Deprecated pipe symbol |
| P0025 | Invalid booking method |
| P0026 | Byte-order mark inside the file |

## Account Errors (E1xxx)

### E1001: Account Not Opened

**Cause**: Transaction uses an account without an `open` directive.

**Example**:

```beancount
; No 'open' for Expenses:Food
2024-01-15 * "Coffee"
  Expenses:Food   5.00 USD
  Assets:Cash    -5.00 USD
```

**Fix**: Add an open directive:

```beancount
2020-01-01 open Expenses:Food
2020-01-01 open Assets:Cash  USD
```

Or use `rledger doctor missing-open` to generate them.

### E1002: Account Already Open

**Cause**: Duplicate `open` directive for same account.

**Fix**: Remove the duplicate open directive.

### E1003: Account Used After Close

**Cause**: A transaction, or a `pad` (its target or its source account), dated after the account's `close` date. On the close date itself the account is still active.

**Example**:

```beancount
2024-01-01 close Assets:OldBank

2024-02-15 * "Late transaction"
  Assets:OldBank   100.00 USD   ; Account is closed
```

**Fix**: Use correct account or adjust close date.

### E1004: Account Close With Non-Zero Balance (Warning)

**Cause**: Closing an account that still has a balance.

**Fix**: Zero out the account balance before closing.

### E1005: Invalid Account Name

**Cause**: Account name doesn't match required format.

**Example**:

```beancount
2024-01-15 * "Coffee"
  expenses:food   5.00 USD    ; Lowercase not allowed
```

**Fix**: Use Title:Case:Accounts starting with Assets, Liabilities, Equity, Income, or Expenses.

## Balance Errors (E2xxx)

### E2001: Balance Assertion Failed

**Cause**: Account balance doesn't match assertion.

**Example**:

```beancount
2024-01-15 balance Assets:Checking  1000.00 USD
; But actual balance is 950.00 USD
```

The message says how far off the account is, as beancount's does: `too little` when the account holds less than asserted, `too much` when it holds more.

```text
Balance failed for Assets:Checking: expected 1000.00 USD, got 950.00 USD (50.00 USD too little)
```

**Fix**:

1. Check for missing transactions
1. Verify the expected amount
1. Use `rledger doctor context` to see surrounding transactions

### E2002: Balance Exceeds Tolerance

**Cause**: A balance assertion written with an explicit tolerance (`2024-01-31 balance Assets:Bank  100.00 ~ 0.05 USD`) is off by more than that tolerance. An assertion without one that fails is `E2001`. The message ends with the difference the same way:

```text
Balance exceeds explicit tolerance for Assets:Bank: expected 100.00 USD ~ 0.05, got 99.90 USD (0.10 USD too little)
```

**Fix**: Adjust the balance assertion or find the discrepancy.

### E2003: Pad Without Balance Assertion

**Cause**: A `pad` directive never inserted padding (beancount's `Unused Pad entry`): no `balance` assertion follows it, the account already held the asserted amount (within the balance's tolerance), or a later `pad` on the same account superseded it. A balance uses only the latest pad before it, once per currency.

**Fix**: Add a balance assertion after the pad, or remove the pad.

### E2004 (removed in 0.25.0)

Formerly "Multiple Pads for Same Balance". It is no longer reported: as in beancount, a balance uses only the latest pad before it, and a pad superseded by a later one is an unused pad (`E2003`). The code is retired and will not be reused.

### E2005: Pad of a Currency Held at Cost

**Cause**: A `pad` inserted padding for a `balance` in a currency the padded account (or one of its sub-accounts) holds at cost. Padding has no cost, so a pad cannot say which lot the difference belongs to. As in beancount (`Attempt to pad an entry with cost`), the padding is still inserted, and the error is reported once for each lot held at cost.

**Fix**: Record the purchase or sale that explains the difference, with its cost, instead of padding it.

### E2006: Duplicate Balance Assertion With Different Amounts

**Cause**: Two `balance` assertions for the same account and currency on the same date assert different amounts. Beancount has no time of day, so the two cannot both describe the account. As in beancount (`Duplicate balance assertion with different amounts`), the error is reported at the later assertion, and only the amounts are compared, not the tolerances: an identical repeat, as importers often emit, is allowed. Each assertion is still checked against the balance.

**Example**:

```beancount
2020-01-03 balance Assets:A  0.00 ~ 0.01 EUR
2020-01-03 balance Assets:A  0.01 ~ 0.01 EUR   ; E2006, even if both pass
```

**Fix**: Delete the wrong assertion, or move it to the date it belongs to.

## Transaction Errors (E3xxx)

### E3001: Transaction Does Not Balance

**Cause**: Postings don't sum to zero.

**Example**:

```beancount
2024-01-15 * "Coffee"
  Expenses:Food    5.00 USD
  Assets:Cash     -4.00 USD   ; Doesn't balance
```

**Fix**: Ensure postings sum to zero:

```beancount
2024-01-15 * "Coffee"
  Expenses:Food    5.00 USD
  Assets:Cash     -5.00 USD
```

### E3002: Multiple Missing Amounts

**Cause**: More than one posting is missing an amount for the same currency.

**Fix**: Only one posting per currency can have an inferred amount.

### E3003: Transaction Has No Postings

**Cause**: Transaction has no posting lines.

**Fix**: Add at least two postings to the transaction.

### E3004: Transaction Has Single Posting (Warning)

**Cause**: Transaction has only one posting line.

**Fix**: Add a second posting to complete the transaction.

## Booking Errors (E4xxx)

### E4001: No Matching Lot

**Cause**: Can't find a lot to reduce when selling/removing inventory.

**Example**:

```beancount
2024-01-15 * "Sell AAPL"
  Assets:Brokerage  -10 AAPL {150.00 USD}  ; No lot at this cost
```

**Fix**: Check cost basis matches existing lot, or use `{}` for automatic matching.

A `{*}` merge reports it too when the spec states something the merged pool is
not. `{*}` computes the pool's cost, so a cost beside it is checked as a claim:
it must be the pool's cost rounded to the decimal places written
(`{*, 106.67 USD}` for a pool of 106.666… USD), a total or compound cost must
be what the units sold cost at that price, and a currency must be the pool's.
A date or label is an error, because the merged lot has neither.

A `{*}` on a posting that reduces no lot is reported as well: a buy, a sale
from an account holding nothing, or any sale in an account booked `NONE`. `{*}`
merges the pool and then sells from it, so where nothing is sold there is no
pool to merge. Remove the `*`; to keep an account at its average cost, book it
`AVERAGE`. A `{*}` must also write its units (`-5 X {*}`, not `X {*}`): the
merge runs while booking, before interpolation could solve them. Beancount
refuses every `{*}` (`Cost merging is not supported yet`).

A sale from an account booked `AVERAGE` reports it when its spec states a cost
the pool is not. The sale is booked at the pool's average cost, so a cost
written on it is a claim about that average, checked the way a cost on any
other method's sale must match a lot:

```beancount
2024-01-01 open Assets:Brokerage X "AVERAGE"
; ... the pool holds 20 X at an average of 11.00 EUR
2024-03-01 * "Sell"
  Assets:Brokerage  -1 X {99.00 EUR}  ; the pool costs 11.00 EUR per unit
  Assets:Cash       99.00 EUR
  Income:Gains
```

The claim holds when it is a correct rounding of the pool's exact average at
the precision written: no more than half a unit in its last written digit away,
the half-way case included. That is the rule a `{*}` claim follows. For a pool
of 106.666… USD, `{106.67 USD}` and `{107 USD}` hold and `{106.66 USD}` does
not. The verdict depends only on the claim and the pool, never on the
transaction's other postings or on `infer_tolerance_from_cost`. A total cost is
compared as a total: it must round what the units sold cost at the average, to
half a unit in the total's last digit. A compound `{a # b}` states the total
`a × units + b`, and holds within the units sold times half a unit of `a`,
plus half a unit of `b`, since each part is rounded to its own places. A spec that names no
cost (`{}` or `{EUR}`) books at the pool as before. Beancount has no `AVERAGE`
booking (it refuses the method), so this rule is rustledger's own.

A sale from an account booked `AVERAGE` reports it when its spec writes a date
or label (`-1 X {2024-01-02}`, `-1 X {"lot-a"}`): the sale takes from the
account's pool, one lot with neither, so the date or label describes no lot,
as on a `{*}` sale. This holds even when the pool is a single lot bought on
that date, since a pool is undated on purpose. A buy keeps its date and label.
Beancount has no `AVERAGE` booking to compare with
(`AVERAGE method is not supported`).

### E4002: Insufficient Units

**Cause**: Trying to reduce more units than available in the lot.

**Fix**: Check the quantity being sold matches available holdings.

### E4003: Ambiguous Lot Match

**Cause**: In STRICT booking mode, multiple lots could match.

**Fix**: Specify the exact lot using cost basis `{cost}` or date `{date}`.

### E4004: Arithmetic Overflow

**Cause**: An amount, or a running total built from amounts, exceeds the range
of rledger's decimal type: about ±7.9×10²⁸, with at most 28-29 significant
digits. Booking reports it when an account's inventory, a lot's cost basis or
an interpolated posting amount cannot be represented. rledger reports the
overflow rather than rounding or clamping the value, since a clamped figure
would be printed as if it were exact. Python beancount has no such limit.

**Example**:

```beancount
2024-01-01 open Assets:Stock
2024-01-01 open Assets:Cash

2024-01-02 * "buy"
  Assets:Stock  50000000000000000000000000000 X {1 USD}
  Assets:Cash

2024-01-03 * "buy"
  Assets:Stock  50000000000000000000000000000 X {1 USD}  ; the account would hold 1e29 X
  Assets:Cash  -50000000000000000000000000000 USD
```

**Fix**: Split the transaction, denominate it in larger units (thousands,
millions) so the numbers are smaller, or write fewer decimal places.

### BOOK: Cannot Infer Currency

`BOOK` is the code for a transaction booking could not complete when no
E4xxx code describes the failure: every interpolation failure, the ones below
and the others that leave a posting's amount, cost or price undetermined. A
lot-matching failure carries its E4xxx code instead (E4001, E4002, E4003, or
E4004 for an overflow). `rledger check` and the editor (LSP) give a failure
the same code, message and posting.

**Cause**: A posting writes a number but no currency (`Assets:Cash  42.50`),
and nothing determines which currency it is in. Reported as
`interpolation failed: cannot infer currency for posting to account Expenses:Food`
(for the example below). rledger reads the currency the
same way Python beancount does, in this order:

1. If the posting has no cost and no price, is the only posting in the
   transaction whose currency is still open, and every other posting is in one
   currency, it takes that currency.
2. Otherwise it takes the currency the account already holds, if the account
   held exactly one currency before this transaction.

Neither an `open` directive's currency list nor a `pad` counts: pads are
expanded after booking, so an account funded only by a pad holds nothing yet.
The currency the transaction is out of balance in is not used either.

**Example**:

```beancount
2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Food

2024-01-15 * "Lunch"
  Expenses:Food   12.50   ; Expenses:Food holds nothing yet
  Assets:Cash
```

**Fix**: Write the currency (`12.50 USD`). A posting with a cost or price
(`-5 {300 USD}`) can only take its commodity from the account, because the cost
or price names its own currency, not the commodity being counted.

### BOOK: Per-Unit Cost Below 1e-28

**Cause**: A total cost spread over so many units that its per-unit cost is
below `1e-28`, the smallest positive number rustledger's decimal holds. The
per-unit would round to zero, a cost nobody wrote, so the posting is refused:
`Assets:Broker: the per-unit cost of 1 USD over 50000000000000000000000000000
units is below 1e-28, the smallest number a decimal holds, so the lot cannot
record it`. A cost solved from the transaction's balance (`{USD}`) gives the
same message, after `interpolation failed:`. A per-unit that is merely tiny
(a total cost of 1 USD over 30000000000 units) books.

**Fix**: Denominate the commodity in larger units (thousands, millions), so
there are fewer of them.

### E4005: Negative Cost

**Cause**: A cost specification resolves to a negative amount.

**Fix**: Ensure cost values are non-negative (e.g., `{10 USD}` not `{-10 USD}`). Zero cost is allowed.

### E4006: Zero Units Held at a Cost

**Cause**: A posting's units are written as zero and it states a cost, so it
records a lot of nothing. Beancount reports it as `Amount is zero`. Reported
on the posting.

```beancount
2024-01-02 * "buy"
  Assets:Stock   0 HOOL {10 USD}   ; E4006
  Assets:Cash    0 USD
```

A zero price without a cost (`0 HOOL @ 10 USD`) is allowed, as is a cost spec
with no number (`0 HOOL {}`), as in beancount.

**Fix**: Write the number of units, or remove the posting.

## Currency Errors (E5xxx)

### E5001: Currency Not Declared

**Cause**: Using a currency without a `commodity` directive (when strict mode enabled).

**Fix**: Declare the currency:

```beancount
2020-01-01 commodity USD
```

### E5002: Currency Not Allowed in Account

**Cause**: Posting uses currency not allowed for account.

**Example**:

```beancount
2020-01-01 open Assets:Bank  USD  ; Only USD allowed

2024-01-15 * "Deposit"
  Assets:Bank    100.00 EUR       ; EUR not allowed
```

**Fix**: Use allowed currency or update account declaration.

### E5003: Invalid Precision Metadata (Warning)

**Cause**: A `commodity` directive has invalid `precision` metadata.

**Fix**: Correct the `precision` metadata value on the commodity directive.

### E5004: Duplicate Commodity Directive

**Cause**: A currency has more than one `commodity` directive, whatever their dates or metadata. As in beancount (`Duplicate commodity directives for '<CUR>'`), the error is reported at every declaration after the first.

**Example**:

```beancount
2020-01-01 commodity EUR
2020-02-01 commodity EUR   ; E5004
```

**Fix**: Keep one `commodity` directive per currency, merging the metadata into it.


## Budget Errors (E11xxx)

### E11001: Malformed Budget Directive (Warning)

A `custom "budget"` directive has Fava's shape but carries content rledger cannot use, so `rledger report budget` ignores it.

```beancount
2024-01-01 custom "budget" Expenses:Food "fortnightly" 400.00 USD   ; not an interval keyword
2024-01-01 custom "budget" Expenses:Food "monthly" 400.00 USD 300.00 EUR  ; two amounts
```

**Fix:** use one of `daily`, `weekly`, `monthly`, `quarterly` or `yearly` (each also accepted as the bare noun), and write one budget per directive.

Only directives rledger is confident are budgets get reported. Ownership is one rule: a real interval keyword in the interval slot, or an account and an amount in a payload short enough to be Fava's. A `custom "budget"` meeting neither is NOT flagged: `custom` is beancount's open extension point and the name is not rledger's alone — beancount's own documented example is `custom "budget" "weekly < 1000.00 USD" 2016-02-28 TRUE 43.03 USD 23`. `rledger report budget` still reports those, because a user who asked about budgets is owed the news that one could not be read.

## Option Errors (E7xxx)

Every option diagnostic is reported at the file and line of its `option`, an
included file's among them. `bean-check` locates its option errors the same
way, with one difference: rustledger reports `E7006` (a missing `documents`
root) at its `option` line, where bean-check reports it at line 0 of the main
file.

### E7001: Unknown Option

**Cause**: Unrecognized option name.

**Fix**: Check option spelling. Use `rledger doctor list-options` to see valid options.

### E7002: Invalid Option Value

**Cause**: Option value is invalid. For an option whose value beancount
validates (`name_*`, `account_*`, `booking_method`, `plugin_processing_mode`,
the tolerance and precision options), the value is not applied: the option
keeps its default, or an earlier valid setting, as in beancount.

The tolerance and precision maps (`inferred_tolerance_default`,
`display_precision`) are read as beancount reads them: `CURRENCY:NUMBER`, split
at the last colon followed by a number (so `A:B:0.01` is currency `A:B`), with
no sign (`USD:-0.01` is invalid). One deliberate difference: text after the
number (`USD:0.01abc`, or an exponent as in `USD:1e-2`) is invalid here, where
beancount reads the number before it. Trailing whitespace is accepted, as
there.

`tolerance_multiplier` is read as beancount's `D()` reads it: an empty value is
0, commas, spaces and underscores are dropped, and exponents are accepted.

A number rustledger's decimal type cannot hold exactly is invalid, though
beancount accepts it: `NaN`, `sNaN`, `Infinity`, a value outside `rust_decimal`'s range
(`1e100`, `1e-29`), a value with more digits than it holds
(`0.0000000000000000000000000000001` is rejected, not rounded), and non-ASCII
digits (`"١"`, `"１"`) in any numeric option value. `display_precision` holds
at most 28 decimal places, where beancount keeps any number of places, and
dropping a trailing zero to fit 96 bits lowers it
(`USD:10000000000000000000000000000.0` reads as 0 places, beancount reads 1).

The boolean options never give E7002: see
[E7011](#e7011-unrecognized-boolean-option-value).

An invalid `booking_method` that leaves the ledger booked with a method other
than the one it asks for also stops `rledger query` and `rledger report` from
answering (see [rledger query](../commands/query.md#when-it-refuses-to-answer)).

**Fix**: Check the expected format for the option.

### E7003: Duplicate Option

**Cause**: Non-repeatable option specified multiple times. The last value wins,
matching `bean-check`, so this is a warning rather than an error.

**Fix**: Remove duplicate option directives, or rely on the last one deliberately.

### E7004: Deprecated Option

**Cause**: A deprecated option was set: `inferred_tolerance_multiplier` (renamed
`tolerance_multiplier`), `allow_pipe_separator`, or
`allow_deprecated_none_for_tags_and_links`. The message names what replaces it.

**Fix**: Use the replacement the message names, or remove the option.

### E7005: Option May Not Be Set

**Cause**: A read-only option was set: `filename`, or `plugin`
(`option "plugin" "..."`), as in beancount. The value is not applied, from the
top-level file or an included one.

**Fix**: Load a plugin with the `plugin` directive: `plugin "module.name"`.

### E7006: Documents Directory Does Not Exist

**Cause**: An `option "documents"` names a directory that does not exist. A
relative path resolves against the directory of the top-level ledger.

**Fix**: Create the directory or correct the path.

### E7008: Invalid Account Type Name

**Cause**: A `name_*` option (`name_assets`, `name_liabilities`, `name_equity`,
`name_income`, `name_expenses`) is not a valid account root, as beancount's
`is_valid_root` checks it: empty, lowercase (`"capital"`), containing a `:`, or
containing a character outside letters, digits and `-` (`"A😀"`). The value is
not applied: the root keeps its previous value (the default, or an earlier
valid setting), so accounts under it stay valid, and the option error is the
only error, as in beancount.

**Fix**: Write a root that starts with an uppercase letter and holds only
letters, digits and `-`, e.g. `option "name_equity" "Capital"`.

### E7009: Option in an Included File Is Ignored

**Cause**: An option was set in an `include`d file rather than the top-level
ledger, with a value beancount accepts. Most options are taken from the
top-level file only, so the included value has no effect.

The options beancount aggregates across files still apply from anywhere:
`operating_currency`, `display_precision` and `insert_pythonpath`, and
`plugin` directives. `documents` is not one of them: as in beancount, an
included `documents` root is ignored, never scanned for documents or checked
for existence. Everything else, notably `booking_method` and
`inferred_tolerance_default`, comes from the top-level ledger, so a sub-ledger
cannot change how the whole tree books or what counts as balanced.

An included option is still checked, as beancount checks it when it parses the
included file: an invalid value is its own error (`E7002`, `E7008`, ...) at the
included file's line, not this warning, so `rledger check` exits 1 on it as
`bean-check` does. A deprecated option is `E7004` there too.

One deliberate difference from beancount: an included file's `name_*` option
does not root that file's own accounts. beancount checks account roots while it
parses each file, with that file's options, so `option "name_equity" "Capital"`
followed by `open Capital:Z` in the same included file loads. rustledger keeps
the top-level file's roots for the whole tree, so that `open` is `E1005`.

**Fix**: Move the option to the top-level ledger if it should govern, or remove
it if the sub-ledger only needed it when loaded standalone.

### E7010: Account Option Written as a Full Name

**Cause**: An account-name option (`account_previous_*`, `account_current_*`)
starts with one of the ledger's root names, e.g.
`option "account_previous_balances" "Equity:Opening-Balances"`. These options
are leaf names under the equity root, as beancount defines them, so the root is
joined on and the value names `Equity:Equity:Opening-Balances`, in rustledger
and in beancount alike. It is a warning because the value is legal; it is almost
always the full-name form rustledger used to require.

**Fix**: Drop the root: `option "account_previous_balances" "Opening-Balances"`.
The warning says so only when the root is the equity root. A value that is the
root itself (`"Equity"`), or that starts with another root (`"Income:Oops"`),
has no leaf form: these options can only name accounts under equity.

### E7011: Unrecognized Boolean Option Value

**Cause**: A boolean option's value is not a word beancount recognizes, e.g.
`option "render_commas" "bogus"`. It reads as false, as in beancount, which
reports nothing for it; this is a warning, so `rledger check` passes as
`bean-check` does.

beancount has two boolean vocabularies, and rustledger reads each option with
its own:

| Options | True | Recognized as false |
|---------|------|---------------------|
| `render_commas`, `use_precise_interpolation`, `allow_pipe_separator`, `allow_deprecated_none_for_tags_and_links`, `insert_pythonpath` | `1`, `true`, `yes` | `0`, `false`, `no` |
| `infer_tolerance_from_cost` | `1`, `true`, `on` | `0`, `false`, `off` |

Case does not matter. So `infer_tolerance_from_cost "yes"` reads as false and
warns, and `render_commas "on"` does too.

**Fix**: Write `TRUE` or `FALSE`.

E7007 ("option accepted but has no effect") is no longer reported: a valid
`account_rounding` gives no diagnostic, as in beancount, where the option is
inert.

## Document Errors (E8xxx)

### E8001: Document Not Found / Plugin Not Found

**Cause**: A `document` directive references a missing file, or a `plugin` name does not match any built-in, WASM, or resolvable Python plugin.

**Fix**: Ensure the document file exists at the specified path; for plugins, check the name against the [Plugins Reference](plugins.md).

A relative document path is resolved next to the file the `document` directive is written in, as beancount resolves it, never inside an `option "documents"` folder. If the file is missing there but exists under a documents folder, the error carries a hint with the path to write, relative to that file (for example `write "documents/statement.pdf"`). See [documents](options.md#documents).

### E8002: Plugin Execution Failed

**Cause**: A plugin file was found but failed to load or run (e.g. a Python plugin raised, or its runtime could not be initialized). The message carries the underlying error.

**Fix**: Read the embedded error. For Python plugins, ensure the file is [self-contained](plugins.md#the-plugin-sandbox-plugins-must-be-self-contained) (the sandbox cannot see your virtualenv).

### E8004: Python Plugin Referenced by Module Name

**Cause**: A custom Python plugin was referenced by **module name** (e.g. `plugin "mypackage.mymodule"`). rustledger does not search the system Python path, so only file-path references load.

**Fix**: Reference the `.py` file directly — e.g. `plugin "/abs/path/to/mymodule.py"`. See [Referencing a Python Plugin](plugins.md#referencing-a-python-plugin).

### E8005: Python Plugin Requires Feature

**Cause**: A Python plugin was referenced in a build without the plugin runtimes. Release binaries (GitHub Releases, Homebrew, Scoop, `cargo binstall`) are built that way on purpose. A WASM plugin in such a build is the same error under the code `PLUGIN` ("requires the wasm-plugins feature"), and `check --plugin` and `extract --wasm-importer` stop with a message saying the runtimes are missing.

**Fix**: Install with `cargo install rustledger` (or build from source with default features), which includes the Python and WASM plugin runtimes; or use a built-in native plugin. See [Plugin Runtimes](../getting-started/installation.md#plugin-runtimes).

### E8006: Plugin Skipped in the Editor (Information)

**Cause**: The language server does not run WASM or Python plugins, in any build. It marks each such `plugin` line with this information diagnostic, since its verdict on the ledger can differ from `rledger check`.

**Fix**: None needed; run `rledger check` for the full result.

### PLUGIN: Plugin Error

**Cause**: A plugin reported an error or a warning, failed, or returned an entry that is not valid (its changes are then discarded). Also used for a WASM plugin in a build without the WASM runtime, and for a plugin path outside the ledger directory. The native validation plugins report beancount's messages, as errors, at the entries beancount reports them on.

**Fix**: Read the message, which names the plugin; for a built-in plugin, see the [Plugins Reference](plugins.md) for what it checks.

## Date Warnings (E10xxx)

### E10002: Entry Dated in Future (Warning)

**Cause**: Entry has a date in the future.

**Note**: This is a warning that may indicate a typo.

## Using Error Information

### Find Context

```bash
# See what's around an error
rledger doctor context ledger.beancount 42
```

### Check Specific Account

```bash
# View account history
rledger query ledger.beancount \
  "SELECT date, narration, position WHERE account = 'Assets:Bank' ORDER BY date"
```

### Generate Missing Opens

```bash
# Auto-generate open directives
rledger doctor missing-open ledger.beancount
```

## See Also

- [check command](../commands/check.md) - Running validation
- [doctor command](../commands/doctor.md) - Debugging tools
- [Plugins](plugins.md) - Plugin-specific errors
