---
title: Importing Data
description: Import transactions from bank statements
---

# Importing Data

Import transactions from CSV and OFX bank statements into beancount format.

## Quick Start

```bash
# Basic CSV import
rledger extract bank-statement.csv -a Assets:Bank:Checking

# With duplicate detection
rledger extract statement.csv -a Assets:Bank --existing ledger.beancount

# Append to ledger
rledger extract statement.csv -a Assets:Bank >> ledger.beancount
```

## CSV Import

### Basic Usage

Most bank CSV exports work with minimal configuration:

```bash
rledger extract chase-statement.csv -a Assets:Bank:Chase
```

The importer auto-detects common CSV formats and column layouts.

### Custom Configuration

For non-standard formats, create `importers.toml`:

```toml
[[importers]]
name = "chase"
account = "Assets:Bank:Chase"
currency = "USD"  # required unless the ledger's `open` names one (see below)

# Column mapping (0-indexed or by header name)
date_column = 0
payee_column = 1
narration_column = 2
amount_column = 3

# Date format
date_format = "%m/%d/%Y"

# Options
skip_header = true
invert_amounts = false  # Set true for credit cards

# Default for unmatched transactions
default_expense = "Expenses:Unknown"
```

Use with:

```bash
rledger extract --importer chase chase-statement.csv
```

An entry without `currency` takes the currency from the account's `open`
directive when you pass the ledger with `--ledger` or `--existing` and that
directive names exactly one currency (`2024-01-01 open Assets:Bank:Chase USD`).
`--ledger` decides when it opens the account; `--existing` is read only when it
does not. Included files are followed. Otherwise extract stops with an error
naming the importer. A configured `currency` (or `--currency`) always wins
over the `open`, but if the `open` does not allow it, extract warns, since
`rledger check` would reject every imported posting. A value that is not a
commodity at all (`usd`, `€`, an empty string) is an error naming its source. It never guesses a
currency, since amounts booked in the wrong one corrupt the ledger silently.

The `importers.toml` file is searched for automatically in these locations (first found wins):

1. Path specified via `--config path/to/importers.toml` (the legacy spelling `--importers-config` is still accepted as an alias)
1. `importers.toml` in the current directory
1. `$RLEDGER_CONFIG_DIR/importers.toml` if set
1. The platform default (`~/.config/rledger/importers.toml` on Linux,
   `~/Library/Application Support/rledger/importers.toml` on macOS)
1. Fallback on macOS (`~/.config/rledger/importers.toml`)

### Amount formats

By default amounts are read with a `.` decimal point and `,` grouping. A
currency symbol (`$`, `€`, a three-letter code such as `USD`) is dropped, and
a leading `-`, parentheses (`(12.34)`), a trailing `-` (`7.00-`) or a `DR` /
`CR` suffix give the sign. That covers `1,234.56`, `$1,234.56`, `-4.50` and
`5.00 DR`, whatever their width.

A cell has to be exactly one number. Grouping comes in groups of three (or the
Indian `1,23,456`), there is at most one sign (so `(-3)` and `-3 CR` are
refused), nothing else may be left over, and a value too precise to hold
exactly is refused rather than rounded. A cell that breaks any of these is a
row error (`INVALID_AMOUNT`), never imported as some other number: `12,34`
read with the default settings is refused, not imported as 1234.

For a comma decimal (`1.234,56`, `-4,50`), set the locale. `--auto` infers it
from the file.

```toml
amount_locale = "de_DE"   # or --amount-locale de_DE
```

`amount_format` (`--amount-format`) is something else: a **fixed-width
pattern** for fixed-width columns, and it has to match the **whole** cell,
place by place. `#` is a digit, space or sign, `0` a digit, `,` a grouping
place and `.` the decimal place. The locale (POSIX, that is `.` and `,`, when
none is set) decides which characters go in the grouping and decimal places.
So the German pattern is `#,##0.00` with `amount_locale = "de_DE"`, not
`#.##0,00`.

| Cell         | default    | `de_DE`    | `#,##0.00` | `###,##0.00` |
| ------------ | ---------- | ---------- | ---------- | ------------ |
| `1,234.56`   | 1234.56    | refused    | 1234.56    | no match     |
| `  1,234.56` | 1234.56    | refused    | no match   | 1234.56      |
| ` -1,234.56` | -1234.56   | refused    | no match   | -1234.56     |
| `-1,234.56`  | -1234.56   | refused    | no match   | no match     |
| `5.00`       | 5.00       | refused    | no match   | no match     |
| `    5.00`   | 5.00       | refused    | 5.00       | no match     |
| `1.234,56`   | refused    | 1234.56    | no match   | no match     |

(refused: the cell is not a number with that locale's separators, and the row
is reported as an error. Pick the setting that matches your file.)

A pattern only suits columns whose cells all have the same width, such as a
right-aligned, space-padded column. A normal CSV export, where `5.00` and
`-1,234.56` sit in the same column, wants `amount_locale` or the default. A
cell the pattern does not match is skipped with a warning that names the cell
and the pattern:

```text
warning: Row 3: Failed to parse amount "5.00": does not match amount_format #,##0.00 (it must cover the whole cell): ParseInvalidGroupingSep
```

### Columns by index

Every column key (`date_column`, `narration_column`, `payee_column`,
`amount_column`, `debit_column`, `credit_column`, `currency_column`,
`transaction_id_column` and `secondary_date_column`) takes either a header
name (a string) or a 0-based column index (an integer), and one entry may mix
the two. The column flags (`--date-column`, `--debit-column`, ...) do the
same: a value that is a number is an index.

A credit card file with no header row and separate debit and credit columns:

```csv
01/15/2024,COFFEE SHOP,4.50,
01/20/2024,PAYMENT THANK YOU,,250.00
```

```toml
[[importers]]
name = "card"
account = "Liabilities:CreditCard"
currency = "USD"
skip_header = true        # the file has no header row
date_column = 0
date_format = "%m/%d/%Y"
narration_column = 1
debit_column = 2          # money out, imported as negative
credit_column = 3         # money in, imported as positive
```

A blank debit or credit cell counts as zero; a cell that is not a number
rejects the row. An index past the last cell of a row rejects that row as
`COLUMN_UNREADABLE`, naming the row; in a file with a header, a required
column (date, amount, debit, credit, currency) past the header's last column
fails the whole file instead.

Indexes also work in a file that has a header. That helps when the header
does not match what you would write, for example a header with a space before
each name (`Date, Description, Debit, Credit`): leave `skip_header` out, so
the header row is still read as a header and not imported, and give the
columns by index. Names are matched exactly as they appear in the header,
spaces included, so `date_column = " Description"` would also work.

### Preserving a second date column

Bank statements often carry **two** dates per row — a booking/posted date and a
value/settlement date. `date_column` becomes the transaction date; rather than
dropping the other one, rledger preserves it as transaction **metadata** (#1623).

Auto-detect mode does this automatically: when a CSV has a second date-named
column (e.g. `Value Date` next to `Booking Date`), it is preserved under a key
slugified from its header (`value_date`):

```beancount
2024-01-15 * "Coffee Shop"
  value_date: 2024-01-17
  Assets:Bank:Checking  -4.50 USD
  Expenses:Unknown        4.50 USD
```

For explicit `importers.toml` configs, name the column:

```toml
[[importers]]
name = "mybank"
date_column = "Booking Date"
date_format = "%Y-%m-%d"

# Preserve the value date as `value_date:` metadata
secondary_date_column = "Value Date"
# secondary_date_format = "%Y-%m-%d"   # optional, defaults to date_format
# secondary_date_key    = "value_date" # optional, defaults to a slug of the column
#                                      # (`secondary_date` for an index)
```

The value is stored as a typed `date` metadatum, so it round-trips through the
ledger and is queryable in BQL via `meta("value_date")`.

### Time of day

A statement row can carry a time as well as a date. The convention for keeping
it is metadata on the transaction:

- `time` holds an RFC 3339 instant as a string, with the offset the source gave:
  `time: "2024-01-15T09:31:07+01:00"`. Keep that offset rather than converting
  to UTC, so the wall-clock time on the statement or receipt survives.
- `end_time` is optional and takes the same form, for a span.
- The entry's date is normally the date part of `time`. An importer with a
  `time_zone` dates the entry in that zone instead: a `2024-01-15T23:30:00Z`
  cell is a 16 January entry in Berlin, while `time` keeps the source's offset
  and reads the 15th.
- An entry dated by something else, such as the bank's posting date, is the
  exception. There `time` can fall on an earlier day than the entry date.

```beancount
2024-01-15 * "Coffee Shop"
  time: "2024-01-15T09:31:07+01:00"
  Assets:Bank:Checking  -4.50 EUR
  Expenses:Coffee        4.50 EUR
```

A ledger may already use `time:` for something else, such as `time: "09:31"` or
free text. That stays legal. Tooling that follows this convention treats a
`time` value that is not RFC 3339 as not set when ordering.
[`rledger lint time-order`](../commands/lint.md#time-order) reports same-day
transactions whose booking order (date, then file rank, then position in the
file) contradicts `time`, and lists `time`
values that are not RFC 3339.

This is a convention for how the metadata is written. The CSV importer writes
`time` from a date column that carries a time of day: see
[Time of day](../commands/extract.md#time-of-day) in the `extract` docs. No
importer writes `end_time` yet.

### Transaction ids

If the bank's CSV has a unique id per transaction (Monzo's `Transaction ID`,
for example), name the column and every imported transaction carries it as a
`^csv-<id>` link, the CSV counterpart of OFX's `^ofx-<FITID>`. For a
Monzo-style export (`Transaction ID,Date,Time,Type,Name,…,Amount,Currency,…,Description,…`,
dates like `15/01/2024`):

```toml
[[importers]]
name = "monzo"
account = "Assets:Monzo"
currency = "GBP"
date_column = "Date"
date_format = "%d/%m/%Y"
payee_column = "Name"
narration_column = "Description"
amount_column = "Amount"
transaction_id_column = "Transaction ID"
```

`rledger extract --importer monzo monzo.csv` then writes:

```beancount
2024-01-15 * "Bakery" "Croissant" ^csv-tx_0000A1b2C3
  Assets:Monzo  -2.50 GBP
  Expenses:Unknown
```

Characters a link may not contain become `-`, and a blank cell adds no link.
A column the file does not have is an error naming the file's columns (with a
hint when the name differs from a header only in case or spaces), as is an
index past the last column or a column the importer already reads as
`amount_column`, `date_column` and so on. Ids
that repeat within one statement get a warning: the column must be unique per
transaction, since `--existing` treats an equal id with an equal amount as the
same transaction on any date.
Duplicate detection treats the id, together with the amount, as identity, so a
re-import with `--existing` matches a transaction even after you rename its
payee or narration, rather than relying on a fuzzy guess (see below).

### Account Mapping

Map transaction descriptions to accounts automatically:

```toml
[[importers]]
name = "checking"
account = "Assets:Bank:Checking"
# ... other settings ...

[importers.mappings]
"AMAZON" = "Expenses:Shopping"
"WHOLE FOODS" = "Expenses:Food:Groceries"
"SHELL" = "Expenses:Transport:Gas"
"NETFLIX" = "Expenses:Entertainment:Streaming"
"PAYROLL" = "Income:Salary"
"INTEREST" = "Income:Interest"
```

Patterns are matched case-insensitively against the payee field first, then the
narration. Longer patterns are matched first, so more specific patterns take
priority over shorter ones. Patterns of the same length are tried in the order
the file lists them, so when two equally long patterns both match (`"foo"` and
`"bar"` against `FOOBAR`), the one written first wins, on every run. The first
match wins. A mapping table can also select `field = "payee"` or
`field = "narration"`, require `mode = "exact"`, and use separate `outflow` and
`inflow` accounts; direction is based on the amount after sign inversion, with
zero treated as inflow. See the [account mapping reference](../commands/extract.md#account-mappings)
for the complete TOML forms and fallback behavior.

To change the payee itself, say from the bank's `Hofer Dankt` to the `Hofer`
your ledger uses, add a `[payees]` table. Account mappings still match the
bank's original text. See
[Payee Rewriting](../commands/extract.md#payee-rewriting):

```toml
[payees]
"Hofer Dankt" = "Hofer"
"/^AMZN Mktp/" = "Amazon"
```

## OFX Import

OFX (Open Financial Exchange) files from banks import directly:

```bash
rledger extract statement.ofx -a Assets:Bank:Checking
```

OFX files contain structured data, so no column mapping is needed.

## WASM Importers (custom formats)

For bank formats CSV and OFX don't cover — proprietary `.dat` files, PDF, MT940, FinTS, vendor-specific JSON — you can load a sandboxed `.wasm` module that implements the `Importer` trait. WASM importers participate in the same `identify`-then-`extract` dispatch as the built-ins; they're indistinguishable to the CLI once loaded.

```bash
# Single .wasm file (highest precedence — overrides discovered + built-in)
rledger extract --wasm-importer ./my-bank.wasm statement.dat -a Assets:Bank

# Or scan a directory at startup
rledger extract --wasm-importer-dir ~/.config/rledger/importers.d statement.dat -a Assets:Bank
```

Persistent setup goes in `importers.toml`:

```toml
# All `.wasm` files in this dir are loaded at startup. Subdirectories are
# not recursed into. Override on the CLI with --wasm-importer-dir.
wasm_importer_dir = "/etc/rledger/importers.d"
```

The sandbox is the same one used for directive plugins: no filesystem, no network, no WASI, with a memory cap (256 MiB by default) and a time budget (at most 30 seconds per call by default). They are raised with `[plugins] max_memory_mb` and `max_time_secs` in the rledger config file, or `--plugin-max-memory-mb` and `--plugin-max-time-secs`; see [Plugin Time Budget](../getting-started/configuration.md#plugin-time-budget) and [Plugin Memory Cap](../getting-started/configuration.md#plugin-memory-cap). To **author** a WASM importer, depend on `rustledger-plugin-types` with the `guest` feature and use the `wasm_importer_main!` macro — see [`examples/wasm-importer-csv-example`](https://github.com/rustledger/rustledger/tree/main/examples/wasm-importer-csv-example) for a reference implementation.

### Transaction ids from a WASM importer

A WASM importer can give each transaction the source format's own id, so
`--existing` recognizes it the way it recognizes `^ofx-<FITID>` and
`^csv-<id>`. The importer adds a link built by
`rustledger_plugin_types::wasm_id_link(name, id)`, which comes out as
`^wasm-<importer>/<id>`:

```beancount
2024-01-15 * "Bakery" "Croissant" ^wasm-MT940/2024-0001
  Assets:Bank  -2.50 EUR
  Expenses:Unknown
```

The importer name is encoded so that two different names never share a
namespace (`My Bank` becomes `My_20Bank`), and the id is sanitized as for CSV
ids. Each importer is its own namespace: ids are only compared with ids from the same
importer, so moving a bank's statements to a different importer or format
falls back to comparing text. An importer that adds no such link dedups by
date, amount and text.

## Multiple Accounts

Configure multiple importers for different accounts:

```toml
[[importers]]
name = "checking"
account = "Assets:Bank:Checking"
date_column = "Date"
amount_column = "Amount"
narration_column = "Description"

[[importers]]
name = "credit_card"
account = "Liabilities:CreditCard:Chase"
date_column = "Trans Date"
amount_column = "Amount"
narration_column = "Description"
invert_amounts = true  # Credit card amounts need inverting

[[importers]]
name = "savings"
account = "Assets:Bank:Savings"
date_column = 0
amount_column = 3
narration_column = 1
```

Select which importer to use:

```bash
rledger extract --importer credit_card chase-card.csv
```

Without `--importer`, an entry is chosen by its `filename_pattern`. When several
entries match a file, extract reads the file's header and keeps only the entries
whose named columns are all present, so two exports that share a file name but
differ in their columns (`Amount (GBP)` and `Amount (EUR)`) each find their own
entry. If more than one entry is still left, or an entry cannot be judged by the
header (index or default columns only, no header, OFX, `preprocess`), extract
refuses and lists, per entry, which of its columns the header lacks; pass
`--importer` then.

Flags given on the command line override the entry: the precedence is built-in
default, then the entry, then the flag, so `--account`, `--currency`,
`--invert-sign`, `--skip-rows` and every column flag behave exactly as if their
key were written in the entry. One entry can therefore serve several accounts at
the same bank (`--importer chase --account Assets:Bank:Chase:Savings`).

Or specify a custom config path:

```bash
rledger extract --config path/to/importers.toml --importer credit_card chase-card.csv
```

## Enriched Imports

The import pipeline can automatically enrich transactions beyond basic CSV/OFX
extraction:

- **Auto-inference**: Automatically detect CSV delimiter, date format, and column roles
- **Merchant dictionary**: 75 built-in merchant patterns (grocery, dining, transport, subscriptions, etc.) for automatic account categorization
- **Transaction fingerprinting**: Stable structural hashes for deduplication against existing ledger entries
- **Confidence scores**: Every enrichment decision carries a confidence value

### Auto-Detect Mode

Use `--auto` to skip manual column configuration. The importer will infer
delimiter, date format, and column roles from the file content:

```bash
rledger extract bank-statement.csv -a Assets:Bank:Checking --auto
```

This conflicts with manual column options (`--date-column`, `--amount-column`,
etc.) since the whole point is to infer them automatically.

### Merchant Dictionary

The built-in merchant dictionary maps common payee patterns (Amazon, Starbucks,
Netflix, Uber, etc.) to expense accounts. It is used as a low-priority fallback
-- user-defined mappings in `importers.toml` always take priority.

To enable the merchant dictionary in your importer configuration, use
`use_merchant_dict` in the library API via `CsvConfigBuilder`. This is not
yet available as a TOML config field.

### Regex Mappings

In addition to substring-based `[importers.mappings]`, the library supports
regex-based mappings via the `CsvConfigBuilder::regex_mappings()` API. Regex
patterns are compiled as case-insensitive and matched against payee and
narration fields.

### How Enrichment Works

All enrichment operations live in the `rustledger-ops` crate, which provides
pure functions with no I/O coupling:

- `rustledger_ops::categorize::RulesEngine` -- the rules engine that evaluates
  substring, regex, and merchant dictionary rules in priority order
- `rustledger_ops::fingerprint` -- structural hashing for deduplication
- `rustledger_ops::dedup` -- duplicate detection (structural and fuzzy)
- `rustledger_ops::enrichment::Enrichment` -- metadata describing how each
  transaction was categorized, with confidence and alternatives

The importer crate (`rustledger-importer`) consumes these operations and returns
`EnrichedImportResult` with directive-enrichment pairs.

## What Happens to Each Row

`extract` accounts for every row of a CSV statement and every transaction of
an OFX statement. Each one ends up as exactly one of:

- **imported**: it became a transaction;
- **skipped**: it was read, and left out on purpose (a zero amount, a blank
  date);
- **rejected**: it could not be read (a date or an amount that does not
  parse, a row with the wrong number of cells).

A skipped row prints as a `note:`, one line per reason, with the first few row
numbers. A rejected row prints as a `warning:` of its own, as before:

```text
note: skipped 3 zero-amount rows (4, 9, 12); --include-zero-amounts keeps them
note: skipped 1 row with a blank date (31)
warning: Row 7: failed to parse date '2024-13-01' with format '%Y-%m-%d'
```

Row numbers count the data rows of the file: the header is not counted, and
the rows `skip_rows` (`--skip-rows`) skips are. They are the numbers in
`Row 7:`. The rows `skip_rows` skips are your own choice, so nothing is said
about them. An empty line is not a row.

Earlier versions dropped a zero-amount row, a row with a blank date, and two of
the three ways an OFX statement's closing balance is left out without
a word.

### Reason codes

Every reason has a stable code. `ag-rledger extract` reports one record per
row in its `warnings`, with the code, the file, the row's physical line (what
an editor shows, which differs from the row number when the file has a header
or a cell spans lines) and the message. A code is never renamed or reused; the
messages are not stable, so match on the code.

| Code | What happened |
|------|---------------|
| `ROW_MALFORMED` | Rejected: not a well-formed CSV record (wrong number of cells, broken quoting) |
| `INVALID_DATE` | Rejected: the date does not parse with `date_format` (OFX: `DTPOSTED` missing or invalid) |
| `INVALID_AMOUNT` | Rejected: the amount, debit or credit does not parse (OFX: `TRNAMT`) |
| `INVALID_CURRENCY` | Rejected: the `currency_column` cell is not a commodity |
| `NO_CURRENCY` | Rejected: the currency cell is blank and the importer sets no `currency` |
| `COLUMN_UNREADABLE` | Rejected: a configured column is past the row's last cell (a headerless file). A required column (date, amount, debit, credit, currency) that the header lacks fails the whole file instead, naming the setting |
| `BLANK_DATE` | Skipped: the date cell is blank (a footer, a total, a separator; also where a wrong `date_column` shows) |
| `ZERO_AMOUNT` | Skipped: the amount is zero (`--include-zero-amounts` keeps such rows) |
| `PENDING` | Skipped: the source marks the transaction pending (bank feeds) |
| `INFORMATION_ONLY` | Skipped: the source marks the transaction as information only (bank feeds) |
| `NO_DATE` | Skipped: the transaction has no date to use (bank feeds) |
| `TEXT_NEUTRALIZED` | Imported: control characters in the row's text were replaced |
| `REPEATED_TRANSACTION_ID` | Imported: the row's `transaction_id_column` value is on another row too (one record per such row; one `warning:` line for all of them) |
| `TIME_OMITTED` | Imported: the row keeps its date but not the time of its date-time cell, which cannot be written as RFC 3339 (no offset and no `time_zone`, a daylight-saving gap or fold, an offset with seconds, a zone name, or a taken metadata key); the message says which, and one record covers a row's every time (one `note:` line for all of them) |
| `BALANCE_OMITTED_MULTIPLE_STATEMENTS` | The OFX file holds several statements with a `LEDGERBAL`, so no balance assertion was written |
| `BALANCE_OMITTED_PARTIAL` | The OFX `LEDGERBAL` lacks a readable `BALAMT` or `DTASOF`, so no balance assertion was written |
| `BALANCE_OMITTED_NO_TRANSACTIONS` | The OFX statement has a `LEDGERBAL` but no transaction was imported, so no balance assertion was written |
| `ACCOUNT_KIND_MISMATCH` | The OFX statement describes the other side of the balance sheet from `--account` |
| `IMPORTER_REPORTED` | A WASM importer's message with no code |

The last four are about the statement, not a row. The codes are the same
everywhere: `ag-rledger`, the WIT component (`importer.extract` warnings carry
them in `code`, and `importer.extract-outcomes` returns every row's outcome),
and the Rust API (`ImportResult::diagnostics`, with each directive's row in
`ImportResult::sources`).

Duplicates that `--existing` leaves out are reported separately, after
extraction, under their own codes (see [Duplicate Detection](#duplicate-detection)).

A WASM importer accounts for its rows when it is built against plugin ABI 4
and reports them (see [Custom Plugins](custom-plugins.md#importer-row-outcomes)).
For one that does not, rledger cannot tell what became of each row, and
treats the absence of a note as unknown, not as "nothing skipped".

## Duplicate Detection

Avoid importing the same transactions twice:

```bash
# Check against existing ledger
rledger extract statement.csv -a Assets:Bank --existing ledger.beancount
```

Only transactions posting to the importer's account, in the same commodity,
are compared. A new transaction is a duplicate when:

1. it shares an id link (`^ofx-…` from OFX, `^csv-…` from
   `transaction_id_column`, `^wasm-<importer>/…` from a WASM importer) with an
   existing transaction and moves the same
   amount, whatever the date or text say; or
1. it has the same date and amount as an existing transaction and the same
   or a similar payee/narration — unless both carry ids of the same kind and
   those ids differ, which makes them two different transactions.

A ledger entry that splits the account's leg over several postings is
compared by its net movement too, and a transfer you already imported from the
other account's statement counts as a duplicate, since it already records this
account's leg. A row from a custom (WASM) importer that does not post to the
importer's account at all is compared by its first posting instead. Two rows
with no payee or narration match when date and amount do, so a statement with
no description column still re-imports to nothing; such a skip is flagged on
stderr (`-- check: nothing but the date and amount ties these together`),
because two different description-less rows on one day for one amount cannot
be told apart. Text is compared case-insensitively and in either Unicode
normalization form: `é` written as one character and as `e` plus a combining
accent match. Compatibility forms (`ﬁ` and `fi`, `²` and `2`, full-width
letters) deliberately do not. Which rows are kept does
not depend on the order the statement or the ledger lists them in.

Each existing transaction absorbs at most one new one, so two identical
coffees on the same day are both kept when the ledger holds only one of them.
Skips are counted on stderr by kind, and up to 20 of each kind (ordinary, and
the flagged date-and-amount-only ones) are listed with the reason and the
existing entry they matched; the rest are summarized as `... and N more`. If
the `--existing` ledger has errors, a warning says so: transactions in the
parts that failed to load cannot be compared, so their duplicates may be
imported again.

## Workflow

### Initial Import

```bash
# 1. Test import (preview output)
rledger extract statement.csv -a Assets:Bank

# 2. Review and append
rledger extract statement.csv -a Assets:Bank >> ledger.beancount

# 3. Validate
rledger check ledger.beancount
```

### Monthly Routine

```bash
# Download statements, then:
rledger extract march-statement.csv \
  --importer checking \
  --existing ledger.beancount \
  >> ledger.beancount

# Fix any unmatched accounts
rledger check ledger.beancount
```

### Categorization Tips

1. **Start broad**: Use `Expenses:Unknown` for unmatched
1. **Add patterns**: When you see repeated merchants, add mappings
1. **Refine over time**: Your mappings improve with each import

## Troubleshooting

### Wrong Date Format

If dates parse incorrectly, specify the format:

```toml
date_format = "%m/%d/%Y"   # US: 03/15/2024
date_format = "%d/%m/%Y"   # EU: 15/03/2024
date_format = "%Y-%m-%d"   # ISO: 2024-03-15
date_format = "%d.%m.%Y"   # German: 15.03.2024
```

### Wrong Amount Signs

Credit card statements often show purchases as positive. Invert them:

```toml
invert_amounts = true
```

### Encoding Issues

If you see garbled characters:

```bash
# Convert to UTF-8 first
iconv -f ISO-8859-1 -t UTF-8 statement.csv > statement-utf8.csv
rledger extract statement-utf8.csv -a Assets:Bank
```

### Column Detection Failed

Explicitly specify columns by index (0-based):

```toml
date_column = 0
amount_column = 3
narration_column = 2
```

Or by header name:

```toml
date_column = "Transaction Date"
amount_column = "Amount"
narration_column = "Description"
```

## See Also

- [extract command](../commands/extract.md) - Full command reference
- [doctor missing-open](../commands/doctor.md) - Generate missing account Open directives
