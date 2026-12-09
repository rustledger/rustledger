---
title: rledger query
description: Run BQL queries on your ledger
---

# rledger query

Run BQL (Beancount Query Language) queries against your ledger.

## Usage

```bash
rledger query [OPTIONS] [FILE] [QUERY]
```

## Arguments

| Argument | Description |
|----------|-------------|
| `FILE` | The beancount file (uses `$RLEDGER_FILE` or config if not specified) |
| `QUERY` | BQL query string (read from stdin when stdin is not a terminal, interactive mode otherwise, if not specified) |

## Options

| Option | Description |
|--------|-------------|
| `-P, --profile <PROFILE>` | Use a profile from config |
| `-F, --query-file <FILE>` | Read query from file |
| `-o, --output <FILE>` | Output file (default: stdout) |
| `-f, --format <FORMAT>` | Output format: `text`, `csv`, `json`, `beancount` |
| `-m, --numberify` | Remove currencies, output raw numbers |
| `-q, --no-errors` | Suppress ledger validation errors on load |
| `-v, --verbose` | Show verbose output |
| `--no-cache` | Disable the on-disk parse cache (always re-parse) |

## Examples

### One-shot Query

```bash
rledger query ledger.beancount "SELECT account, sum(position) GROUP BY account"
```

### Query on stdin

```bash
rledger query ledger.beancount < query.bql
```

With no `QUERY` and no `-F`, a piped or redirected stdin is read whole and run as one query, as `-F` runs a file and as bean-query reads stdin. It is not fed to the interactive shell line by line, so a query may span lines. Empty input runs nothing.

### Interactive Mode

```bash
rledger query ledger.beancount
```

Opens an interactive shell with tab completion:

```
rledger> SELECT date, narration WHERE account ~ 'Expenses'
rledger> BALANCES
rledger> .exit
```

### Output Formats

```bash
# Text (default)
rledger query ledger.beancount "BALANCES"

# CSV (for spreadsheets)
rledger query ledger.beancount "BALANCES" -f csv > balances.csv

# JSON (for scripts)
rledger query ledger.beancount "BALANCES" -f json | jq '.rows[]'
```

The text table is laid out exactly as `bean-query` lays it out (trailing
spaces not shown):

```text
   account                 position
-------------  -------------------------------
Assets:Broker      10    VTSAX {   100.00 USD}
Assets:Cash     -1000.00 USD
Assets:Broker       0.5  BTC   { 30000.00 USD}
Assets:Cash    -15000.00 USD
Assets:Broker       3    X     {     1.50 USD}
Assets:Cash        -4.50 USD
```

- Numbers line up on the decimal point within a column, with a space kept
  for a sign. In an amount, position or inventory column, each currency is
  shown at the precision most common among its values in that column (each
  value first rounded to the currency's precision in the ledger, see
  [Output precision](#output-precision)), and the currencies are padded to
  the widest. A cost lines up inside its braces.
- An inventory column holding at most five positions per row gives each
  currency its own slot, so the same currency lines up from row to row;
  past five, a row lists its positions.
- Integers are right-aligned; tags and links are sorted and joined by two
  spaces; a `NULL` is an empty cell.
- A column is as wide as its widest value. Its header never widens it: the
  name is cut to the column's width and centred in it.
- Every line is padded to the full width of the table. There is no row-count
  line, and a query that returns no rows prints nothing. To count rows in a
  script, use `-f json`'s `row_count` or `-f csv`.

Unlike `bean-query`, `option "render_commas"` groups thousands in the table,
and a control character in a string is shown escaped.

### Common Queries

```bash
# Account balances
rledger query ledger.beancount "BALANCES"

# Expenses by category
rledger query ledger.beancount "
  SELECT account, sum(position)
  WHERE account ~ 'Expenses'
  GROUP BY account
  ORDER BY sum(position) DESC
"

# Recent transactions
rledger query ledger.beancount "
  SELECT date, payee, narration, account, position
  ORDER BY date DESC
  LIMIT 20
"

# Transactions matching pattern
rledger query ledger.beancount "
  SELECT date, narration, position
  WHERE narration ~ 'Coffee'
"

# Monthly expenses
rledger query ledger.beancount "
  SELECT month(date) as month, sum(number) as total
  WHERE account ~ 'Expenses'
  GROUP BY month
  ORDER BY month
"
```

### Using with Pipes

```bash
# Filter output with grep
rledger query ledger.beancount "BALANCES" | grep Expenses

# Process JSON with jq. `rows` are arrays, positional against `columns`.
# Index by position when you want one field:
rledger query ledger.beancount "BALANCES" -f json | jq -r '.rows[][0]'

# Or pair them up for access by name. `from_entries` collapses duplicate
# column names, so use this only when the query's names are unique:
rledger query ledger.beancount "BALANCES" -f json \
  | jq -c '.columns as $c | .rows[] | [$c, .] | transpose
           | map({key: .[0], value: .[1]}) | from_entries'

# Export to file
rledger query ledger.beancount "SELECT date, flag, payee, narration, account, position" -f csv > transactions.csv
```

## BQL Reference

See [BQL Reference](../reference/bql.md) for complete query language documentation.

### Quick Reference

```sql
/* Select columns */
SELECT date, narration, account, position

/* Filter rows */
WHERE account ~ 'Expenses' AND year(date) = 2024

/* Aggregate */
GROUP BY account
HAVING sum(number) > 100

/* Sort and limit */
ORDER BY date DESC
LIMIT 10

/* Built-in reports */
BALANCES [AT ...] [FROM ...] [WHERE ...]
JOURNAL 'Account:Name'
```

## When it refuses to answer

`rledger query` reports the ledger's errors on stderr and answers anyway, as
`bean-query` does, except when the figures would be wrong. It prints no rows
and exits non-zero when:

- a file did not parse, or could not be read or decrypted;
- a transaction could not be booked (its lots did not resolve);
- the last `option "booking_method"` has an invalid value (`E7002`, for
  example the lowercase `"fifo"`) and the ledger is booked with a method other
  than the one it asks for. The option keeps its previous method, as in
  beancount, so every lot reduction would be booked with a method the ledger
  did not ask for. `bean-query` answers here with the figures of the kept
  method; rledger refuses, naming the option, its line, the value that is not
  a booking method, and the method the figures would be booked with.

  The last value wins, so `"fifo"` followed by a valid `"FIFO"` answers. A
  rejected value that reads as the method kept answers too: `"FIFO"` then
  `"fifo"` books FIFO, which both lines ask for. `"fifo"` alone, `"bogus"`,
  and `"FIFO"` then `"bogus"` refuse.

Any other error, including another rejected option (which keeps its default),
is reported beside the rows. Run [`rledger check`](check.md) to see them all.
`--no-errors` does not change this.

## Output precision

Numbers in query output are rendered using a per-currency precision inferred from the input file. This matches Python `bean-query`'s default behavior, so a column of `Position` values for USD prints with the same number of decimal places `bean-query` would use.

### How precision is inferred

For each currency, rledger tracks a frequency distribution of decimal-place counts seen across postings, balances, and price annotations during loading. The displayed precision for that currency is the **mode** of the distribution — i.e. the most common dp count. Outliers (a single 28-decimal computed price annotation, a single integer-valued cost amid mostly 2-decimal postings) don't dominate the inferred precision.

Inspect the inferred precision and the underlying distribution with:

```bash
rledger doctor display-context my-ledger.beancount
```

Sample output:

```
Display Context for my-ledger.beancount
============================================================

Inference policy: MostCommon (default; matches Python bean-query)

USD:
  effective: 2 dp
  distribution: dp=0: 5, dp=2: 141
  mode (MostCommon): 2
  max (Maximum):     4

VBMPX:
  effective: 3 dp
  distribution: dp=3: 4
```

`mode` and `max` are shown side-by-side when they differ, so you can see why a particular column rendered at the precision it did.

### Overriding inference

Inferred precision is a heuristic. There are two ways to pin a currency's display precision explicitly.

**`option "display_precision"`** — file-level setting (precision is the scale of the example value):

```beancount
option "display_precision" "USD:0.01"      ; 2dp
option "display_precision" "BTC:0.00000001" ; 8dp
```

**`precision: N` metadata on a `commodity` directive** (rledger extension, issue #991):

```beancount
2024-01-01 commodity USD
  precision: 2

2024-01-01 commodity BTC
  precision: 8

2024-01-01 commodity JPY
  precision: 0
```

Both achieve the same outcome — pinning the displayed precision for that currency regardless of what the inferred distribution shows. Use whichever is more ergonomic: `option "display_precision"` keeps the configuration in one place, while `precision:` metadata co-locates the precision with the rest of the commodity declaration (asset class, ticker, etc.).

**Precedence.** When both are set for the same currency, the per-commodity `precision:` metadata wins:

```beancount
option "display_precision" "USD:0.01"  ; 2dp

2024-01-01 commodity USD
  precision: 4    ; this wins — USD renders at 4dp
```

If the same currency has `precision:` metadata on multiple `commodity` directives, the last one in load order wins.

**Validation.** `precision:` metadata must be a non-negative integer (0 through 4_294_967_295). Invalid values — strings, negatives, fractions, out-of-range — produce an `E5003` warning during validation and the loader ignores that declaration. The currency's effective precision then falls back through the precedence stack: any other valid `precision:` metadata on the same currency, then `option "display_precision"` if set, then inference. Loading does not fail. (A second `commodity` directive for one currency is itself an `E5004` error, as in beancount.)

**Reserved key.** The `precision` key on `commodity` directives is reserved by the loader — pre-existing user-defined uses of this key on commodity directives will be reinterpreted as a precision override. Pick a different key (e.g. `display_precision`, `precision_note`) if you need to attach unrelated metadata.

### Naked-decimal columns

Columns that produce bare numbers (no associated currency) — `cost_number`, `SUM(number)`, etc. — are tracked independently per column. Each value renders at its own natural decimal scale (matching `bean-query`'s `DecimalRenderer`), with one exception: if an aggregate collapses to literal zero, the column's inferred default precision is used to pad it (so `SUM(0.00)` renders as `0.00`, not `0`).

## See Also

- [BQL Reference](../reference/bql.md) - Full query language docs
- [Common Queries](../guides/common-queries.md) - Useful query examples
