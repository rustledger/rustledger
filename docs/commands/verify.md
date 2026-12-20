---
title: rledger verify
description: Check ledger periods against bank statements (experimental, read-only)
---

# rledger verify

::: warning Experimental
`rledger verify` is a prototype of the statement settlement designed in
[#3399](https://github.com/rustledger/rustledger/issues/3399). Its flags,
its output and the statement-record format it reads may change in any
release.
:::

Check each bank statement in a ledger against the ledger's entries for that
period, and report what agrees and what does not. `verify` never writes:
it adds no links and changes no file.

## Usage

```bash
rledger verify <FILE> [--account ACCOUNT] [--statement FILE] [--feed PATH]
               [--date-tolerance DAYS] [-f text|json]
```

| Option | Meaning |
|--------|---------|
| `--account ACCOUNT` | Verify only this account's statements |
| `--statement FILE` | Read this statement-record file instead of the one the statement's `document` names. It is matched to the document by path, else by period (add `--account` when several statements share the period) |
| `--feed PATH` | A saved SimpleFIN feed, a file or a directory: for each account, report the days between its last statement and the start of its own feed window (see [Feed gap](#feed-gap)) |
| `--date-tolerance DAYS` | How many days a statement line's date (or purchase date) may be from its entry's date or `rledger-transacted:` (default 3) |
| `-f, --format text\|json` | Output format (default `text`) |

## In the ledger

A statement is a `document` with `rledger-statement-start:`. Its period runs from
`rledger-statement-start` to the document's date, both inclusive, and it carries
exactly one link. Its closing balance is a `balance` assertion dated the day
after the period. Beancount does not allow links on `balance`, so the
assertion names its statement in metadata:

```beancount
2026-11-30 document Liabilities:Card "statements/card-2026-11.json" ^stmt-card-2026-11
  rledger-statement-start: 2026-11-01

2026-12-01 balance Liabilities:Card  -1234.56 USD
  rledger-statement: "stmt-card-2026-11"

2026-11-14 * "Grocer" "" ^simplefin-card/TRN-0001
  rledger-transacted: 2026-11-12
  Liabilities:Card  -42.10 USD
  Expenses:Food
```

A statement can also be declared without a `document`, with a
`custom "rledger-statement"` directive. Beancount checks no file for it, so a
private, git-ignored PDF cannot break `bean-check` or Fava:

```beancount
2026-11-30 custom "rledger-statement" "stmt-card-2026-11" Liabilities:Card
  rledger-statement-start: 2026-11-01
  rledger-statement-record: "statements/card-2026-11.json"
  rledger-statement-pdf: "private/card-2026-11.pdf"
```

- **Values:** the link (a string, without `^`) and the account, in that
  order. The directive's date is the period's last day.
- **`rledger-statement-start:`** is required.
- **`rledger-statement-record:`** names the statement-record file, resolved
  like a `document` path.
- **`rledger-statement-pdf:`** optionally names the PDF. `verify` reports
  whether it exists, and a missing PDF does not fail the run (whether PDFs
  are required is not configurable yet).

Settlement, matching and the chain work the same for both forms.

Every metadata key rledger defines starts with `rledger-`, so your own
`statement:` or `transacted:` notes are never read as rledger's. Keys whose
meaning comes from the source, such as `simplefin-id:`, keep the source's
name.

An entry is **settled** on an account when one of its links is the link of a
statement of that account, **provisional** when it has a feed link
(`^simplefin-…`), and **unaccounted** otherwise.

## The statement file

The document's path is resolved like any `document` path, relative to the
file that contains it. For now it must be a statement-record JSON file, a
draft of the record format in
[#3398](https://github.com/rustledger/rustledger/issues/3398). A PDF, OFX or
CSV statement is reported as an unsupported statement file type.

```json
{
  "version": "rustledger-record/0.1-draft",
  "kind": "statement",
  "account": { "source": "simplefin", "account": "ACT-…" },
  "period": { "start": "2026-11-01", "end": "2026-11-30" },
  "opening_balance": { "amount": "-1100.00", "currency": "USD" },
  "closing_balance": { "amount": "-1234.56", "currency": "USD" },
  "lines": [
    { "date": "2026-11-14", "amount": "-42.10", "currency": "USD",
      "description": "GROCER #12", "id": "L01" }
  ]
}
```

Amounts are decimal strings, positive for money into the account. Leave
`lines` out, or empty, for a statement that gives only balances. A line's
`date` is its posting date; when the statement prints the purchase date too,
give it as `"transacted": "YYYY-MM-DD"` (optional); matching compares it too.

A statement can cover several commodities, currencies and securities alike.
`opening_balance` and `closing_balance` then hold one balance per commodity,
as arrays, and each line names its commodity in `currency`. A security's
amount is its units: lots and cost basis are not part of the record.

```json
{
  "version": "rustledger-record/0.1-draft",
  "kind": "statement",
  "account": { "source": "pdf", "account": "BRK-0042" },
  "period": { "start": "2026-11-01", "end": "2026-11-30" },
  "opening_balance": [
    { "amount": "5000.00", "currency": "USD" },
    { "amount": "10", "currency": "AAPL" }
  ],
  "closing_balance": [
    { "amount": "4000.00", "currency": "USD" },
    { "amount": "15", "currency": "AAPL" }
  ],
  "lines": [
    { "date": "2026-11-03", "amount": "-1000.00", "currency": "USD", "description": "BUY 5 AAPL" },
    { "date": "2026-11-03", "amount": "5", "currency": "AAPL", "description": "BUY 5 AAPL" }
  ]
}
```

Each closing balance has its own `balance` assertion in the ledger, every
one with the statement's `rledger-statement:` metadata:

```beancount
2026-12-01 balance Assets:Broker  4000.00 USD
  rledger-statement: "stmt-broker-2026-11"
2026-12-01 balance Assets:Broker  15 AAPL
  rledger-statement: "stmt-broker-2026-11"
```

`account` names the source's id for the account. It is compared with the
account's `simplefin-id:` for a `simplefin` statement, and with its
`rledger-statement-id:` for any other source:

```beancount
2026-01-01 open Assets:Broker
  rledger-statement-id: "BRK-0042"
```

A hand-written statement may leave `account` out.

## What is checked

For each statement, on its own account:

- **Account id.** When the statement and the account's `open` both name
  an id, they must agree; a mismatch is an error naming both ids and the
  account, and nothing else about the statement is checked. When either
  side has none, the check is skipped and the report says so.
- **Each commodity on its own.** Matching and the balance check below run
  separately for every commodity the statement covers. A security is
  matched and balanced by units, never by cost.
- **Candidates** are the entries dated in the period that move the account
  in the commodity, sub-accounts included (the same scope as the closing
  `balance` assertion), and that no other statement of the account settles.
  A deposit posted to `Assets:Broker:Cash` is a candidate for a statement on
  `Assets:Broker`; a transfer between the account and its sub-accounts that
  nets to zero is not.
- **Nothing is ignored.** A posting on the account or a sub-account in the
  period in a commodity the statement does not cover is reported as **not
  covered**.
- **Matching.** Each line matches exactly one candidate with an equal amount
  and a date at most `--date-tolerance` days away. Both dates of each side
  count: a line's posting date and its `transacted` purchase date, an
  entry's date and its `rledger-transacted:` metadata; the closest pair
  decides. This is the same rule `rledger extract` uses to spot a
  near-dated duplicate (`rustledger_ops::matching::date_amount_match`), so
  the two commands agree on what is the same transaction: a receipt entered
  on its purchase date matches a line posted days later that gives that
  purchase date. As many lines as possible are paired and, among the
  pairings that pair as many, the one whose lines lie closest to their
  entries' dates is taken, so a same-day entry wins over one three days
  away, whichever order the statement lists its lines in. When lines and
  candidates could still pair up in more than one way, what matters is
  which entries would be linked:
  - if every such pairing links the same entries (two identical same-day
    lines and two identical entries, for example), they match, and the
    report says identical lines were paired with identical entries;
  - if different pairings would link different entries (one line and two
    same-day entries of its amount, for example), the lines and entries
    involved are reported as **ambiguous**, never guessed. Only those are:
    one duplicated entry in a month of daily identical charges makes that
    day's line ambiguous, not the whole month.

  A line with no entry is **missing**; an entry with no line is **extra**
  (for example a pending hold that never posted). When a missing line and
  an extra entry have the same amount and commodity, and their dates are
  more than `--date-tolerance` but at most twice it apart, the report adds
  a hint (`near_misses` in JSON): they are probably the same transaction,
  and the tolerance or the date needs changing. The hint changes nothing:
  they stay missing and extra, and the statement does not settle.
- **Entries just outside the period.** A line that no candidate matches is
  then matched, by the same rule, against the entries dated outside the
  period but within `--date-tolerance` of it (either of their dates) that
  no statement settles: a line on the 29th whose entry is booked on the 1st
  of the next month. A pair found is shown as matched, with an issue saying
  to date the entry within the period, and the statement does not settle:
  the closing balance cannot count an entry outside the period. An entry in
  the period always wins over one outside it, and an entry outside it that
  no line matches is not extra.
- **Balance.** The ledger's balance at the end of the period, sub-accounts
  included, must equal the statement's closing balance within the tolerance
  `rledger check` gives the closing `balance` assertion: its explicit
  `~ tolerance` if it has one, otherwise `tolerance_multiplier` × 2 units of
  its last digit (0.01 for a 2-decimal amount by default). `verify` and
  `check` therefore never disagree about a closing balance. A statement with
  no lines must instead have its candidates move the opening balance to the
  closing one, within the same tolerance.
- **The file itself**: its period is the document's, its lines lie in the
  period and, per commodity, add up from the opening to the closing balance,
  and each commodity's closing `balance` assertion exists and agrees.

A statement **would settle** only when all of that holds for every
commodity: every line matched, nothing extra, ambiguous or not covered, and
every closing balance holds.

Two statements of one account that would both settle the same entry settle
neither: each gets an issue naming the other (`resolve the overlap`). An
entry carries one statement link per account, so this happens only when
periods overlap (a mistyped `rledger-statement-start:`) or the same statement
is declared twice, and it keeps `settle` from planning links its own check
would reject.

For each account, `verify` also counts settled, provisional and unaccounted
entries (entries before the first statement are not judged), and checks the
chain of statements: each starts the day after the previous one ends, and
opens, in each commodity, at the previous closing balance.

## Warnings

A warning is printed, and listed under `warnings` in JSON, without failing
the run:

- **A statement Beancount may discover twice.** When a statement
  `document`'s file lies inside an `option "documents"` folder, Beancount's
  document discovery may add it as a second `document`. Move the file out of
  that folder, or drop the `document` and declare the statement with
  `custom "rledger-statement"` instead.

## `rledger check` and statements

`rledger check` stays Beancount's check: it never reads statement files or
PDFs, and its output and exit code do not depend on them. When the ledger
declares statements, it adds one line on stderr (not with `--quiet`):

```text
note: 3 statement(s) present — run 'rledger verify' to check them against their sources
```

## Feed gap

With `--feed`, each account mapped to the feed (its `open` has a
`simplefin-id:` the feed contains) is checked for days that neither its
statements nor the feed cover: from the day after its last statement to the
day before its feed window starts.

Each account's window is its own. No feed shape `verify` reads records the
request window (`start-date`): the raw Bridge response and the `simplefin`
CLI files do not carry it. The window is therefore inferred from the
account's own earliest posted transaction, and the report says so
("inferred from this account's earliest transaction"). Another account's
transactions are never used.

A quiet account is normal, and the feed's balance check and the next
statement catch anything really missing, so neither of these fails
`verify`; both are reported:

- an account in the feed with no transactions: "no transactions in feed;
  gap cannot be bounded";
- a gap measured from an inferred window: its earliest transaction only says
  when the account was first active in the feed, not where the window starts,
  so the gap is printed as a warning ("possible gap").

Only a gap measured from a window the snapshot records fails.

## Exit codes

| Code | Meaning |
|------|---------|
| 0 | Everything verifies |
| 1 | Something does not verify, or there is no statement to verify |
| 2 | `verify` could not run: a missing or unloadable ledger, an unknown `--account`, an unusable `--statement` or `--feed` |

## Example

```text
$ rledger verify ledger.beancount --account Liabilities:Card:Travel
rledger verify (experimental, read-only): date tolerance 3 days

Liabilities:Card:Travel  DOES NOT VERIFY
  entries: 0 settled, 5 provisional, 0 unaccounted (1 before the first statement)
  ^stmt-travel-2026-11  2026-11-01..2026-11-30  statements/travel-2026-11.json  5 lines  would NOT settle
    matched: 4
    missing:   2026-11-24     -312.40  SKYWAY AIRLINES (statement line 5)
    extra:     2026-11-14     -200.00  Grand Hotel  ledger.beancount:238
    balance: statement -1054.67 USD, ledger -942.27 USD, difference 112.40 USD (tolerance 0.010)

0 of 1 statement(s) would settle; 1 account(s) do not verify.
```
