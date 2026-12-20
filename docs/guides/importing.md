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
```

The value is stored as a typed `date` metadatum, so it round-trips through the
ledger and is queryable in BQL via `meta("value_date")`.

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
match wins.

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

## SimpleFIN Import

> **Experimental.** The SimpleFIN converter and the feed-snapshot record it
> goes through (#3398) may change.

[SimpleFIN](https://www.simplefin.org/protocol.html) syncs recent activity
from many accounts at once. `rledger extract` reads a **saved** response; it
never fetches one, because a SimpleFIN access URL embeds your credentials.
Fetch with the `simplefin` CLI or `curl`, then extract:

```bash
curl -L "$ACCESS_URL/accounts?version=2&start-date=..." > simplefin.json
rledger extract simplefin.json --existing ledger.beancount -o new.beancount
# Detected SimpleFIN (raw Bridge response, v2): 3 account(s), 214 transaction(s)
```

### Input shapes

Both shapes are recognized by their structure, not their name or extension,
and `extract` always says what it found:

- **The raw Bridge response** to `GET /accounts`, protocol v1 or v2: one
  JSON document with every account, epoch timestamps, and the `errors` (v1)
  or `errlist` (v2) list.
- **The `simplefin` CLI layout**: one `transactions_<account-id>.json` per
  account, an `accounts.json` from `simplefin accounts --format json`, or a
  directory holding them. Point `extract` at one file or at the directory.
  `accounts.json` adds each account's `available-balance`.

The `simplefin` CLI can write a line break inside a JSON string, which strict
JSON refuses. `extract` reads it as a space and names the file and line in a
warning. Any other JSON error names the file, line and column.

`-i simplefin`, an `importers.toml` entry with `type = "simplefin"`, or an
`open` with `importer: "simplefin"` (read with `--ledger`) forces SimpleFIN on
a file it would not recognize, so the error says what is wrong with it.

### Mapping accounts

One file holds several accounts, so the accounts come from the ledger: each
ledger account names its SimpleFIN account with metadata on its `open`. The
ledger is `--ledger`, or `--existing` when there is no `--ledger`.

```beancount
2024-01-01 open Liabilities:Card USD
  simplefin-id: "ACT-2c177bd4-4023-46f9-84a9-9a659efbb136"
  simplefin-key: "card"
```

| Key | Meaning |
|---|---|
| `simplefin-id:` | The SimpleFIN account id, matched exactly. Ids can contain spaces (`"Demo Savings"`). |
| `simplefin-connection:` | The SimpleFIN connection (`conn_id`, protocol v2) the account is on. Optional: needed only when the file lists the account's id under more than one connection, since an account id is unique only within its connection. Then an `open` without it is an error naming the connections, and the account is imported only from the connection it names. |
| `simplefin-key:` | **Required.** The account's short key in its links, `^simplefin-<key>/<id>`: letters, digits, `-`, `_` and `.`. A link is permanent once written, so the key is never derived: an account mapped without one is refused, and the error suggests one from the account's last component. Two accounts with the same key are an error. |
| `simplefin-invert: TRUE` | Negate every amount and the balance. For institutions that report the wrong sign (a card's charges as positive). |
| `simplefin-currency:` | The commodity for an account whose SimpleFIN currency is empty or a custom-currency URL. Without it, such an account is an error naming it: there is no default currency. |
| `simplefin-ignore: TRUE` | Import nothing for this account. A `close` directive does the same. |
| `simplefin-default-credit:` | The contra account for money coming in to this account (a positive amount) when no rule categorizes it, e.g. `Income:Interest` on a savings account. The ledger must open it. |
| `simplefin-default-debit:` | The contra account for money going out (a negative amount) when no rule categorizes it. The ledger must open it. |

Two accounts with the same `simplefin-key:` are an error, and so are two with
the same `simplefin-id:`, unless each names a different `simplefin-connection:`.

**How the keys are named.** A key whose meaning is the source's own keeps
the source's name: `simplefin-id:` is the id SimpleFIN gives the account, so
it is spelled as SimpleFIN tools spell it, and the other `simplefin-…` keys
above describe how to read that source. A key that is rledger's own
bookkeeping takes the `rledger-` prefix, so it is never mistaken for a note
of yours: `rledger-transacted:` (the purchase date) and `rledger-pending:`
(the pending marker) on the entries `extract` writes.
The SimpleFIN accounts no `open` maps are reported on one line, the same every
run (`3 simplefin account(s) not mapped: "ACT-…" (Brokerage), …`); `-v` lists
each with the line to add to import it. A mapped
account missing from the file is reported as *not refreshed*, not as closed:
accounts drop out of a feed, and a failed connection leaves its accounts out.
The note names the failed connection the account is on, when its
`simplefin-connection:` or the error says which; otherwise it lists the
failed connections the account may be on.

### What it produces

```beancount
2026-11-14 * "Corner Grocer" "CORNER GROCER #12" ^simplefin-card/TRN-0001
  rledger-transacted: 2026-11-12
  Liabilities:Card  -42.10 USD
  Expenses:Unknown
```

- **Link**: `^simplefin-<key>/<id>`, the bank's whole transaction id.
  Letters, digits, `-` and `.` are kept as they are; any other character is
  written as `_` and its two hex digits (`TRN 1` is `TRN_201`, `TRN:1` is
  `TRN_3A1`), so two different ids never share a link.
- **Date**: the bank's posting date; the purchase date goes in `rledger-transacted:`.
  A statement's closing balance counts posting dates, so this is what keeps
  boundary purchases in the right period when the statement arrives
  (`rledger verify`).
- **Time zones.** Bridge sends a date with no time as exactly `12:00:00` UTC;
  that date is taken as is, in every time zone. Any other timestamp is a real
  moment, and its date is taken in `--timezone` (an IANA name such as
  `America/New_York`, `UTC`, or an offset such as `-05:00`), else the entry's
  `timezone =`, else the system's time zone.
- **Link**: `^simplefin-<key>/<transaction-id>`, scoped to the account, since
  SimpleFIN ids are unique only within an account. It is a feed link, not a
  statement link: the entry stays provisional until a statement settles it.
- **Narration** is the description; **payee** is the cleaned payee when
  SimpleFIN sends one.
- **Memo** becomes `memo:` metadata only when it adds something: non-empty and
  different from both the description and the payee (ignoring case).
- **Contra account**, the first that applies:
  1. a rule: the `importers.toml` entry's `mappings` or `use_merchant_dict`;
  2. a transfer between two mapped accounts (below): the transfer account;
  3. the account's `simplefin-default-credit:` (money in) or
     `simplefin-default-debit:` (money out);
  4. by the account's type: money coming in to a liability is a payment, so
     it goes to the transfer account (`Assets:Transfers`); any other money in
     to `Income:Unknown`, and money out to `Expenses:Unknown` (or the entry's
     `default_income` / `default_expense`).

  `--suggest-categories` and `[payees]` work as for any import.
- **Order**: by posting date, then id, whatever order the file lists them in.
- **Transfers between mapped accounts.** A payment from checking to a card
  shows up on both accounts, often days apart and in either order. The two
  legs are paired by the matcher `rledger lint transfers` uses: the same
  amount with opposite signs, the same currency, dated at most 5 days apart
  (`--transfer-window`, or `transfer_window_days` in the entry). Each leg
  stays its own transaction on its own posting date, its contra is the
  transfer account instead of `Income:Unknown` / `Expenses:Unknown`, and both
  carry one shared link, `^transfer-<id>`, computed from the two feed ids, so
  it is the same whichever leg arrives first:

  ```beancount
  2026-11-26 * "Payment" "ONLINE PAYMENT - THANK YOU" ^simplefin-card/TRN-e1 ^transfer-6ed7cc348f87
    rledger-transacted: 2026-11-26
    Liabilities:Card       300.00 USD
    Assets:Transfers
  2026-11-30 * "Card" "CARD EPAYMENT ACH PMT" ^simplefin-checking/TRN-d1 ^transfer-6ed7cc348f87
    rledger-transacted: 2026-11-30
    Assets:Bank:Checking  -300.00 USD
    Assets:Transfers
  ```

  When the other leg is already in the ledger (an earlier import, with its
  feed link), it gains the link in place, like any update below: shown as a
  diff, written only with `--update-existing`. If that entry's contra is not
  the transfer account, a warning says so; `extract` never rewrites
  postings. A hand-entered transaction (no feed link) is never taken for a
  leg. A leg a rule categorized is left alone. `rledger lint linked-transit
  ledger.beancount --link-prefix transfer- --account Assets:Transfers`
  checks that the transfer account nets to zero over every pair.

  The transfer account is `Assets:Transfers` unless `--transfer-account` or
  the entry's `transfer_account` names another. The ledger must open it: an
  import that would post to an account it does not open stops with the
  `open` line to add.
- **Pending** transactions are skipped. `--include-pending` keeps them,
  flagged `!` and dated by the purchase, since they have not posted; when
  they post, the next import updates them in place (see below).
- **Zero-amount** transactions are skipped with a note.
- Skipped transactions print as a CSV's skipped rows do: one `note:` per
  reason, naming the first few by their transaction ids
  (`note: skipped 2 pending transactions (TRN-101, TRN-102); …`), under the
  codes of [What Happens to Each Row](#what-happens-to-each-row).
- **Future dates** are imported with a warning.
- **Errors** in `errlist` (or, in a v1 response with no `errlist`, `errors`),
  and the undocumented `x-api-message`, are shown with their connection and
  account; the accounts that did come back are still imported.
- **Text from the feed** (names, descriptions, payees, memos, error and API
  messages) loses any control character, bidirectional override or line
  separator on reading, so a bridge cannot write terminal escapes to your
  screen or ledger.

**The balance is checked, never asserted.** SimpleFIN's balance was true at one
moment and the feed is provisional, so `extract` writes no `balance`
directive. Instead it compares the feed's balance with the ledger plus this
import, using the tolerance a `balance` assertion would get, and warns on a
mismatch. A balance dated before the account's newest posted transaction, or
more than 7 days before the newest date in the file that is not after today,
is stale: noted, not checked. A future-dated balance is warned about and never
taken for today, so it cannot make the other accounts' balances stale. Only a
bank statement asserts a balance (see `rledger verify`).

Whether a bank's balance counts pending transactions varies, and the feed
does not say. The balance therefore agrees when it matches the ledger as it
is, the ledger without its pending entries (those marked
`rledger-pending: TRUE`), or the ledger without them plus every pending
transaction the feed reports, with or without `--include-pending`. The note
says which reading agreed; a mismatch says that pending transactions were
counted both ways.

A mismatch also says where it arises. The feed's balance less every posted
transaction it reports is what the account held the day before the feed's
window (its earliest posted transaction); the ledger's balance that day tells
the two cases apart:

```text
warning: Assets:Bank:Checking holds 975.00 USD at the end of 2026-12-09 with this import, but the feed says 1000.00 USD (difference -25.00); a feed balance is only checked, never asserted. The -25.00 USD difference is before the feed window (entries before 2026-11-27 are missing; only a statement can settle this: the ledger holds 1000.00 USD on 2026-11-26, the feed implies 1025.00 USD)
```

or `The difference arises inside the feed window, from 2026-11-27 (an import
or matching problem)`, or, when it is both, how much of it is each.

### Reporting by purchase date

Entries are dated by the bank's **posting** date, always: that is the date a
bank statement counts, so an account stays verifiable against its statements
(`rledger verify`), and a purchase on the 30th that posts on the 2nd lands in
the statement period that shows it. The purchase date is kept in
`rledger-transacted:`. There is deliberately no per-account switch to date
entries by purchase: it would make that account permanently unverifiable.

To report by purchase date, read the metadata in BQL and fall back to the
entry's date where there is none (a hand entry, or a bank that sends no
purchase date). The key is on the transaction, so use `entry_meta()`;
`meta()` reads a posting's metadata, as in beancount:

```sql
SELECT date,
       COALESCE(entry_meta('rledger-transacted'), date) AS purchased,
       narration, position
WHERE account ~ '^Expenses:'
```

Monthly spending by purchase date:

```sql
SELECT year(COALESCE(entry_meta('rledger-transacted'), date)) AS year,
       month(COALESCE(entry_meta('rledger-transacted'), date)) AS month,
       account, sum(position) AS total
WHERE account ~ '^Expenses:'
GROUP BY year, month, account
ORDER BY year, month, account
```

```text
year  mo     account       total
----  --  -------------  ----------
2026  10  Expenses:Food   40.00 USD
2026  11  Expenses:Food   10.00 USD
```

Here a purchase on 2026-10-30 that posted on 2026-11-02 counts in October.

### Re-importing and in-place updates

SimpleFIN returns a rolling window, so consecutive downloads overlap. With
`--existing`, each transaction is matched first by its link, then by date,
amount and text, per ledger account. Every skip is reported; nothing is
dropped silently. A re-run reports the certain matches, those by id link, as
one line per account (`Liabilities:Card: 24 already imported (id link)`);
`-v` / `--verbose` lists each one. Every other match is listed.

- **A near-dated entry.** A transaction with the same account and amount as
  an existing entry whose date is within `--date-tolerance` days (default 3)
  of it is taken for the same purchase, by the same rule `rledger verify`
  pairs statement lines with: each side's own date and its `rledger-transacted:`
  date are compared, and the text plays no part. It is **not imported**, and
  a check line says where the existing entry is:

  ```text
  2026-11-18 "Bookstore" "BOOKSTORE 3" -60.00 USD -- check: possible duplicate of 2026-11-20 "Bookstore purchase" ledger.beancount:12 (dates 2 day(s) apart) — not imported; use --force-import TRN-b2 to import it
  ```

  A hand entry or a statement-derived entry is often dated a day or two from
  the feed's posting date; importing the feed's copy would count the purchase
  twice, which the totals hide. If it really is a second charge, import it
  with `--force-import <id>` (repeatable). `--date-tolerance 0` keeps to
  same-date matching.

- **The same id on another account** is a different transaction.
- **A reissued id** (the same charge under a new id, as some institutions
  do): matched by date, amount and text, and skipped. The existing entry gains
  the new feed link next to the old one, and nothing else changes.
- **An unlinked entry** (entered by hand, or imported before links existed)
  matched by date, amount and text gains the feed link, and nothing else
  changes, so the next run matches it by id and `rledger verify` counts it
  as provisional. Only when the match is clean: no other entry or new
  transaction has the same date, account and amount. A near-dated match, a
  match on the amount alone, or an ambiguous one is never linked.
- **A pending charge that posts.** With `--include-pending` a pending charge
  is imported flagged `!`, dated by its purchase, and marked
  `rledger-pending: TRUE`. When it posts, SimpleFIN sends it again with its
  posting date, under the same id or a new one, depending on the
  institution. Under the same id it is matched by its feed link; under a new
  id, by the marker, the account, the amount and the `rledger-transacted:`
  date. Either way it is never matched by the flag, which is yours to change,
  and the pending entry is updated in place:
  - its date becomes the posting date;
  - its flag goes from `!` to `*`, but only while it is still the importer's
    `!`: a flag you set is kept;
  - under a new id, the new feed link is added next to the old one;
  - the `rledger-pending: TRUE` line is removed.

  A hold that never posts stays pending, and `rledger verify` reports it as
  extra once a statement covers its dates. If the amount changed when it
  posted (a tip), it does not match: the posted charge is imported as a new
  entry and the pending one is left for you to remove.

  Only an entry carrying the marker is ever taken for a pending one. An
  entry imported already posted has no marker, so it is never updated this
  way, even beside an identical charge from the same day.

An in-place update changes only those facts, which the bank owns (and a
transfer's shared link), and
removes the marker, which the importer owns. Your categorization and every
posting (splits, accounts, amounts), the payee and narration, tags, other
links, metadata (`rledger-transacted:` included, every key but the marker),
comments and formatting are kept byte for byte.

Updates are a **dry run by default**: `extract` prints them as a diff on
stderr, next to its usual output of new entries, and changes nothing.
`--update-existing` writes them, all or nothing across every file of the
ledger: each file is re-checked against the bytes it was read from, and the
ledger is loaded again afterwards; any failure restores every original. When
every file is tracked and unmodified in git, no backup is written and
`extract` prints the `git -C <repository> checkout -- <files>` command that
undoes the update; otherwise the originals are backed up under
`.rledger-backup/` and `extract` prints where. Running it again changes
nothing.

```diff
-2026-12-07 ! "Northwind" "NORTHWIND FUEL 42" #roadtrip ^simplefin-card/TRN-pend-1 ; my note
+2026-12-09 * "Northwind" "NORTHWIND FUEL 42" #roadtrip ^simplefin-card/TRN-pend-1 ^simplefin-card/TRN-post-77 ; my note
   rledger-transacted: 2026-12-07
-  rledger-pending: TRUE
   receipt: "scanned"
```

### `importers.toml`

An entry with `type = "simplefin"` applies to every SimpleFIN file when it is
the only one, or when named with `-i`:

```toml
[[importers]]
name = "simplefin"
type = "simplefin"
timezone = "America/New_York"
transfer_account = "Assets:Transfers"   # the default
transfer_window_days = 5                # the default

[importers.mappings]
"GROCER" = "Expenses:Food"
```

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
| `COLUMN_UNREADABLE` | Rejected: a configured column is not in the header, or past the row's last cell |
| `BLANK_DATE` | Skipped: the date cell is blank (a footer, a total, a separator; also where a wrong `date_column` shows) |
| `ZERO_AMOUNT` | Skipped: the amount is zero (`--include-zero-amounts` keeps such rows) |
| `PENDING` | Skipped: the source marks the transaction pending (bank feeds) |
| `INFORMATION_ONLY` | Skipped: the source marks the transaction as information only (bank feeds) |
| `NO_DATE` | Skipped: the transaction has no date to use (bank feeds) |
| `TEXT_NEUTRALIZED` | Imported: control characters in the row's text were replaced |
| `REPEATED_TRANSACTION_ID` | Imported: the row's `transaction_id_column` value is on another row too (one record per such row; one `warning:` line for all of them) |
| `BALANCE_OMITTED_MULTIPLE_STATEMENTS` | The OFX file holds several statements with a `LEDGERBAL`, so no balance assertion was written |
| `BALANCE_OMITTED_PARTIAL` | The OFX `LEDGERBAL` lacks a readable `BALAMT` or `DTASOF`, so no balance assertion was written |
| `BALANCE_OMITTED_NO_TRANSACTIONS` | The OFX statement has a `LEDGERBAL` but no transaction was imported, so no balance assertion was written |
| `ACCOUNT_KIND_MISMATCH` | The OFX statement describes the other side of the balance sheet from `--account` |
| `FUTURE_DATE` | Imported: the feed transaction is dated after today |
| `NO_LINK` | Imported: the feed transaction's id has no letter or digit, so it gets no link |
| `BALANCE_FUTURE_DATE` | A feed balance is dated after today |
| `BALANCE_OMITTED_STALE` | A feed balance is too old to check, so it was not checked |
| `SOURCE_ERROR` | The feed reported an error alongside its (partial) result |
| `SOURCE_MESSAGE` | The feed sent a message for you |
| `ACCOUNT_UNMAPPED` | Feed accounts that no ledger account maps (one line naming them all) |
| `ACCOUNT_UNMAPPED_DETAIL` | One unmapped feed account, with what to add to its `open` (`-v`) |
| `ACCOUNT_NOT_REFRESHED` | A mapped account the feed did not include |
| `ACCOUNT_EXCLUDED` | A feed account mapped to an ignored or closed ledger account |
| `IMPORTER_REPORTED` | A WASM importer's message with no code |

The `BALANCE_*`, `ACCOUNT_*` and `SOURCE_*` codes are about the statement (or a
bank feed's snapshot, or one of its accounts), not a row. The codes are the same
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

A transaction with the same amount as an existing one dated **within
`--date-tolerance` days** (default 3) is not imported either, whatever its
text: a bank's posting date, a statement's date and a hand entry often differ
by a day or two, and importing it again would count the purchase twice. Both
dates of each side count, its date and its `rledger-transacted:`. This is the rule
`rledger verify` matches statement lines with. Such a row is reported with
the entry it matches and how to import it anyway:

```text
2024-01-15 "BOOKSTORE 3" -60.00 USD -- check: possible duplicate of 2024-01-17 "Bookstore purchase" ledger.beancount:4 (dates 2 day(s) apart) — not imported; use --force-import row:2 to import it
```

`--force-import` takes the row's id as printed: its id link (`ofx-…`,
`csv-…`, `wasm-<importer>/…`, a SimpleFIN `TRN-…`), or `row:<n>` for a row
with no id, `<n>` being the input row as the importer's warnings count them
(the data row of a CSV file, the Nth OFX transaction). It is repeatable. A
SimpleFIN transaction id is unique only within its account: when one file has
the same id on two accounts, each is printed, and must be given, as its whole
link (`simplefin-<key>/<id>`); a bare id that names transactions on more than
one account forces none of them, and the warning lists the links to use.
`--date-tolerance 0` keeps to same-date matching.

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
