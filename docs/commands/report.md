---
title: rledger report
description: Generate financial reports
---

# rledger report

Generate standard financial reports from your ledger.

## Usage

```bash
rledger report [OPTIONS] [COMMAND] [FILE]
rledger report [OPTIONS] [FILE] [COMMAND]
```

A report subcommand (e.g. `balances`, `journal`) is required — running `rledger report FILE` with no subcommand errors. `FILE` may come after the subcommand (`rledger report balances ledger.beancount`) or before it (`rledger report ledger.beancount balances`).

## Subcommands

| Command | Alias | Description |
|---------|-------|-------------|
| `balances` | | All account balances |
| `balsheet` | `bal` | Balance sheet (Assets, Liabilities, Equity) |
| `income` | `is` | Income statement (Income, Expenses) |
| `journal` | | Transaction journal |
| `register` | | Transaction register (journal with running balances) |
| `holdings` | | Investment holdings with cost basis |
| `returns` | | Investment returns — money-weighted (XIRR) and time-weighted |
| `capgains` | | Realized capital gains/losses per tax lot (short vs long term) |
| `budget` | | Budgeted vs actual spending, from Fava-compatible `custom "budget"` directives |
| `networth` | | Net worth over time |
| `accounts` | | List all accounts |
| `commodities` | | List all currencies/commodities |
| `prices` | | List price entries |
| `stats` | | Ledger statistics |

## Global Options

| Option | Description |
|--------|-------------|
| `-P, --profile <PROFILE>` | Use a profile from config |
| `-f, --format <FORMAT>` | Output: `text`, `csv`, `json` |
| `-v, --verbose` | Show verbose output |
| `--no-pager` | Disable pager for output |
| `--no-cache` | Disable the on-disk parse cache (always re-parse) |

`rledger report` refuses, as [`rledger query`](query.md#when-it-refuses-to-answer)
does, on a file that did not parse or could not be read, a transaction that
could not be booked, and an invalid last `option "booking_method"` (`E7002`)
whose ledger is booked with a method other than the one it asks for (a later
valid value, or a rejected one that reads as the method kept, still answers).

## Date Windows

`balances`, `balsheet`, `income`, `journal`, `register` and `holdings` (and `budget`) take one shared set of window flags:

| Option | Meaning |
|--------|---------|
| `--from <YYYY-MM-DD>` | First day of the window, **inclusive**. |
| `--to <YYYY-MM-DD>` | End of the window, **exclusive**: the first day *not* reported. A single day is `--from 2024-03-15 --to 2024-03-16`. |
| `--year <YYYY>` | One calendar year: `--from YYYY-01-01 --to <YYYY+1>-01-01`. |
| `--time <EXPR>` | A window in Fava's time-filter syntax, parsed exactly as Fava parses it (below). |

`--from` and `--to` combine with each other (either may be left open). `--year` and `--time` each name the whole window, so they combine with no other window flag; a conflicting combination is an error. The flags keep these meanings in every report. They do not change `capgains --year`/`--end`, `returns --end` (a valuation date) or `networth --period`, which keep their own meanings.

```bash
rledger report ledger.beancount income   --year 2024
rledger report ledger.beancount balsheet --to 2025-01-01
rledger report ledger.beancount journal  --time 2024-Q1
rledger report ledger.beancount balances --time "2024-01 - 2024-03"
rledger report ledger.beancount income   --time year-1
```

**`--time` expressions.** Everything Fava's time filter accepts, with the same meaning:

| Expression | Window |
|------------|--------|
| `2024` | the year 2024 |
| `2024-03` | March 2024 |
| `2024-03-15` | that day |
| `2024-Q1` | the first quarter of 2024 |
| `2024-W05` | ISO week 5 of 2024 (Monday to Sunday) |
| `FY2024`, `FY2024-Q2` | a fiscal year or fiscal quarter (see below) |
| `2024-01 - 2024-03`, `2024-01 to 2024-03` | from the start of the first to the end of the second |
| `year`, `quarter`, `month`, `week`, `day` | the current one, by your local date |
| `year-1`, `month+2`, `(quarter-1)` | the current one, offset |
| `fiscal_year`, `fiscal_quarter-1` | the current fiscal year or quarter, offset |

The relative forms combine with ranges (`year-1 - month`). Case does not matter. Fava's corner cases are kept as well: a range splits at the first `-` or `to` followed by a four-digit year, so `2020-2021-2022` runs from 2020 through 2022, and `today` is rejected (Fava reads it as `to` and today's date, a range with no start). The parser is checked against a table of several thousand expressions generated from Fava's own `parse_date`.

**Fiscal years** follow the ledger's own Fava option, read the way Fava reads it:

```beancount
2024-01-01 custom "fava-option" "fiscal-year-end" "03-31"
```

With that option, `FY2024` is 2023-04-01 through 2024-03-31 and `FY2024-Q1` is April to June 2023. The last valid option wins, and an invalid value is warned about and ignored. Without the option, fiscal years are calendar years.

**The window clamps the ledger; it does not filter it.** Reports run over the ledger as Fava's time filter presents it (through the same clamp `rustfava` uses, modeled on beancount's `clamp_opt`):

- Activity before the window becomes one opening-balance transaction per account, dated the day before the window, against `account_previous_balances` (`Equity:Opening-Balances` by default). Each position is carried in with its lot and balanced by its cost amount, as beancount's `clamp_opt` writes it. An AVERAGE account carries in its one pooled lot.
- Income and expenses before the window are rolled into `account_previous_earnings` (`Equity:Earnings:Previous`).
- Nothing on or after `--to` is included.
- When `@` price conversions inside the window leave its balance at cost off zero, the window ends with beancount's conversions entry: one transaction flagged `C`, narrated `Conversion for (…)` and dated the window's last day, that books the residual to `account_current_conversions` (`Equity:Conversions:Current`) at a zero price in `conversion_currency`. So the windowed balances sum to zero at cost, as beancount's do.

So **`income`** and **`journal`** cover the window: the income statement is the income and expenses within it, and the journal lists the window's transactions after the opening balances that carry in what came before (flagged `S`), and ends with the conversions entry when there is one. The plain journal does not list pad transactions, with or without a window, but what they padded is in the opening balances; `register` and `journal --running` list the ones inside the window (see [Transaction Register](#transaction-register)). **`balances`**, **`balsheet`** and **`holdings`** show the state at the window's end: `balances --year 2024` is the balances on 2024-12-31, with the year's income and expenses still in their accounts and earlier earnings in `Equity:Earnings:Previous`.

**The balance sheet balances.** With or without a window, the equity section carries the lines that make assets + liabilities + equity zero at cost, as Fava's balance sheet does: the period's net income in `account_current_earnings` (`Equity:Earnings:Current`) and, when `@` price conversions moved value between currencies, the residual in `account_current_conversions` (`Equity:Conversions:Current`). Each appears only when it is not zero.

**Holdings** lists units and cost basis, so no price is involved. (For reference, Fava's holdings view under a time filter prices the window-end holdings with the ledger's latest price, not the price at the window's end, because it adds every price directive back into the filtered entries.)

## Examples

### Account Balances

```bash
rledger report ledger.beancount balances
```

Filter by account:

```bash
rledger report ledger.beancount balances -a Expenses
rledger report ledger.beancount balances -a Assets:Bank
```

A commodity held at cost is listed by lot, with its per-unit cost and date (`2 X { 200.00 USD, 2024-01-03}`), numbers rendered at the ledger's display precision. Units keep the decimal places they have, up to the most the ledger writes for the commodity: a 15.5-unit lot of a commodity otherwise written in whole units shows as `15.5`, not `16` (a `display_precision` option still wins). The same holds for the units in `holdings`, `balsheet`, `income` and `networth`. An account booked `AVERAGE` is listed as its pool, one undated lot per commodity, cost currency and side at the weighted-average cost, as `BALANCES` shows it; see the [BQL reference](../reference/bql.md).

### Balance Sheet

```bash
rledger report ledger.beancount balsheet
# or
rledger report ledger.beancount bal
```

Output:

```
Balance Sheet
============================================================

Assets
------------------------------------------------------------
       5234.00 USD    Assets:Bank:Checking
           0.5 BTC    Assets:Crypto
            40 VTSAX  Assets:Investments

           0.5 BTC    Total Assets
       5234.00 USD    Total Assets
            40 VTSAX  Total Assets

Liabilities
------------------------------------------------------------
       -450.00 USD    Liabilities:CreditCard

       -450.00 USD    Total Liabilities

Equity
------------------------------------------------------------
      -1784.00 USD    Equity:Earnings:Current
      -3000.00 USD    Equity:Opening-Balances
          -0.5 BTC    Equity:Opening-Balances
           -40 VTSAX  Equity:Opening-Balances

          -0.5 BTC    Total Equity
      -4784.00 USD    Total Equity
           -40 VTSAX  Total Equity

Net Worth
------------------------------------------------------------
           0.5 BTC
       4784.00 USD
            40 VTSAX
```

Every currency is padded to the widest one in the report, so the account column lines up across all sections (`income` lays out its rows the same way). A lot held at cost shows its cost after the currency, and its account follows the cost.

### Income Statement

```bash
rledger report ledger.beancount income
# or
rledger report ledger.beancount is
```

### Transaction Journal

```bash
# All transactions
rledger report ledger.beancount journal

# Filter by account
rledger report ledger.beancount journal -a Expenses:Food

# Limit entries
rledger report ledger.beancount journal -l 20

# The same list with the running-balance column (see below)
rledger report ledger.beancount journal --running
```

### Transaction Register

`register` is the journal with a running-balance column — what hledger's
`register` prints. `journal --running` is the same list under the journal's
name.

```bash
rledger report ledger.beancount register
rledger report ledger.beancount register -a Assets:Bank
rledger report ledger.beancount register -a Assets:Bank --from 2024-01-01
```

```
Transaction Register
================================================================================

2024-01-05 * salary
  Assets:Bank                                             1000.00 USD | 1000.00 USD
  Income:Salary                                          -1000.00 USD |

2024-01-07 * fx
  Assets:Euro                                              200.00 EUR | 200.00 EUR
  Assets:Bank                                             -220.00 USD | 200.00 EUR, -220.00 USD
```

The column is the running **inventory** of the postings the report's
`--account` filter matched — every posting when there is no filter — shown
after each posting, one amount per currency with zero balances dropped
(`200.00 EUR, -220.00 USD`). Consequences of that rule:

- **`--account Assets:Bank` is the bank's balance over time** (only the
  matched postings move the total, though both legs of each matched
  transaction are still listed).
- **Unfiltered, a balanced ledger's column zigzags back to zero** like
  hledger's, and stays non-zero only where a cost or price conversion
  changed the currency mix.
- **`--limit` drops rows from the top**; the totals are computed over the
  whole report first, so a limited register still shows the total as of
  each row, not a subtotal of its own tail.
- **With a date window**, the opening-balance summaries sort first among
  same-date rows (they *are* the pre-window history), so every row shows
  the carried-in balance plus the window's activity up to it.
- **A `pad` inside the report is a row**: the transaction it inserted,
  flagged `P` and narrated `(Padding inserted for Balance of … for
  difference …)`, as bean-query's `JOURNAL` and Fava's journal list it.
  So the total after the last row is the account's balance, as `balances`
  gives it, whether the pad is inside the window or before it (then the
  opening balance carries it in). The plain `journal` lists what the file
  says and leaves these rows out.

Each number in the column is shown at the ledger's **display precision**
for its currency, as `balances` shows amounts and as bean-query's running
`balance` and Fava's journal show theirs: the most common number of decimal
places the currency is written with in the ledger, or the precision
`option "display_precision"` sets. Rounding is half-to-even, Python's
`decimal` default (`0.125 USD` shows as `0.12 USD`). The total itself is
summed exactly — a two-place ledger whose expenses are split three ways
shows `5.33 USD`, not `5.3333333333333333333333333334 USD` — so a total
that is not zero but rounds to it shows as `0.00 USD` (or `-0.00 USD`),
and only a total that is exactly zero is left out. bean-query sums in 28
digits instead, so a residue that small can be an empty cell there and
`0.00 USD` here (see R-6 in the [compatibility reference](../reference/compatibility.md)).

The column is also in the machine formats: CSV gains a `running_total`
column (escaped — a mixed total contains commas), and JSON gains a
`running_total` string on each posting. Both are rounded to the display
precision like the text, as bean-query's CSV is, without thousands
separators.

### Holdings

```bash
rledger report ledger.beancount holdings
```

Output:

```
Holdings
================================================================================

Account                                                   Units   Curr   Cost Basis   Curr
--------------------------------------------------------------------------------
Assets:Bank                                              687.50    USD       687.50    USD
Assets:Brokerage:AAPL                                         2   AAPL       300.00    USD
```

The report lists units and cost basis for the Assets and Liabilities accounts, as Fava's holdings report does (a short option held in Liabilities is a row with negative units and cost basis; Assets rows come first, whatever the roots are named), one row per account, commodity and cost currency (bean-query's `GROUP BY account, currency, cost_currency`): lots of one commodity bought in EUR and in USD are two rows, and units held without a cost are a row of their own, their cost basis the units themselves. Units keep the decimal places they have (25.5 shares stay `25.5` even when the ledger mostly writes whole shares); the cost basis is shown at the display precision. For market value at the latest price, query it: `rledger query ledger.beancount "SELECT account, sum(value(position)) GROUP BY account"`.

### Investment Returns

`returns` reports the annualized return of a portfolio, both:

- **Money-weighted return (MWR / XIRR)** — the internal rate of return on *your*
  cash: it accounts for how much you invested and *when*. This is "what did I
  earn on the money I put in".
- **Time-weighted return (TWR)** — the return of the *investments themselves*,
  with the effect of contribution timing removed (the GIPS / fund-comparison
  metric). This is "how did my picks perform", independent of when you added money.

You must tell it which accounts form the portfolio. Because a return is a single
number in one currency, the report is always single-currency.

| Option | Description |
|--------|-------------|
| `-i, --investments <PREFIX>` | **Required, repeatable.** Account prefix(es) holding the investments — the portfolio boundary, e.g. `Assets:Brokerage`. |
| `-n, --income <PREFIX>` | Repeatable. Account prefix(es) for the investments' income/expenses — dividends, realized gains, broker fees, e.g. `Income:Dividends`. Including them makes the return **dividend-inclusive**. |
| `-c, --currency <CCY>` | Reporting currency. Defaults to the ledger's first `operating_currency`. |
| `-e, --end <YYYY-MM-DD>` | Valuation date — the horizon (later activity is ignored) and the date the still-held position is priced. Defaults to today. |
| `--by-group` | Add one row per `returns-group:` group (see below). |

```bash
rledger report ledger.beancount returns \
  --investments Assets:Brokerage \
  --income Income:Dividends \
  --end 2023-12-31
```

Output:

```
Returns
============================================================

Reporting currency      USD (as of 2023-12-31)
Cash flows              5
Invested                22700 USD
Distributions           60 USD
Current value           25550 USD

Money-weighted return   6.43%
Time-weighted return    6.24%
```

> **Prices are required.** The report errors — naming the missing commodity and
> date — if it can't value the position still held at `--end`, or convert a
> boundary cash flow to the reporting currency. (A missing price at an
> *intermediate* cash-flow date is less fatal: it degrades the time-weighted
> return to `n/a` while the rest of the summary is still reported.) Provide
> `price` directives to cover your holdings at the report date, or declare
> `plugin "beancount.plugins.implicit_prices"` to make each priced posting's
> `@` price (or cost) a price.

#### What the report computes over

Both returns are derived from two things: your **cash flows** — money crossing the
portfolio boundary, i.e. contributions in and withdrawals/dividends out — and the
**market value** of the position still held at `--end` (`net units × price`). They
do **not** depend on cost basis or lot matching. Cost lots matter for *realized
capital gains*, which these figures don't use.

A practical consequence: an **imperfect or freshly-imported ledger still reports.**
Brokerage imports routinely leave cost-basis gaps — an empty-cost `{}` sale with no
matching lot, a sale of more units than the ledger records buying, or a holding
whose opening purchase predates the import. `report returns` sums the *net* units
(a net-short position simply values **negative** at market) and reports the return;
it does not refuse. Validate the bookkeeping itself — unmatched lots, unbalanced
transactions — separately with [`rledger check`](check.md) (the equivalent of
`bean-check`). **`report returns` is a reporting tool, not a validator.**

What this means in practice:

- **Short / negative positions** value at market (negatively) and are reported, not
  treated as errors.
- **Losing portfolios** produce a real **negative** rate (e.g. `-42.10%`), never a
  crash or a silent `n/a`.
- Because returns ignore cost basis, they can **disagree with `report balances` /
  `report holdings`** (which lot-match) on a ledger with **booking / lot errors**
  (e.g. an over-sell that does not book cleanly) — the over-sell shows as a negative
  net position here but is ignored there. That is a signal the ledger's bookkeeping
  is broken; run [`rledger check`](check.md) to find and fix it.
- **Only two things** actually stop a figure. First, a missing **price** for a
  *held position at `--end`* or an *unconvertible boundary flow* — note a missing
  price at an intermediate cash-flow date is **not** fatal (it degrades only TWR to
  `n/a`, per the callout above). Second, a posting whose **units are elided** and
  could not be interpolated — either a held quantity (unknown holding) or a boundary
  cash leg (unknown flow). Both errors name exactly what is missing.

#### Per-group breakdown

To see the return of each part of your portfolio with `--by-group`, tag the relevant `open`
directives with `returns-group: "Name"` and pass `--by-group`. A group that also
tags its dividend/income account reports a **dividend-inclusive** return.

```beancount
2022-01-01 open Assets:Brokerage:AAPL
  returns-group: "Stocks"
2022-01-01 open Assets:Brokerage:VOO
  returns-group: "Stocks"
2022-01-01 open Assets:Brokerage:BND
  returns-group: "Bonds"
2022-01-01 open Income:Dividends
  returns-group: "Stocks"
```

```bash
rledger report ledger.beancount returns \
  --investments Assets:Brokerage \
  --income Income:Dividends \
  --by-group --end 2023-12-31
```

Output:

```
Returns  (USD, as of 2023-12-31)
===============================================================================

Group                        MWR      TWR    Invested Distributions     Current
-------------------------------------------------------------------------------
Bonds                     -5.58%   -5.58%        8000             0        7200
Stocks                    11.96%   11.97%       14700            60       18350
-------------------------------------------------------------------------------
TOTAL                      6.43%    6.24%       22700            60       25550
Note: TOTAL is the whole portfolio, not the sum of the groups.
```

Notes on grouping:

- **Opt-in and independent.** Grouping only happens with `--by-group`. Each group
  is an *independent sub-portfolio* — its return is computed over just its own
  accounts, like a separate report. This matches how beangrow and hledger `roi`
  present grouped returns.

- **Groups do not sum to TOTAL.** The `TOTAL` row is the whole portfolio, printed
  for reference — not the sum of the group rows. (Untagged in-scope holdings are
  counted in TOTAL but appear in no group.) Two groups that share a cash account,
  for instance, can't be added up cleanly.

- **Warnings.** rledger prints a `warning:` to stderr for cases that would
  otherwise mislead:

  - a `returns-group:` tag on an account outside `--investments`/`--income`;
  - a non-string `returns-group:` value;
  - two groups whose accounts overlap by prefix (the shared holding is counted
    in both);
  - a group that is **not self-contained** — it shares an in-scope account
    (typically pooled settlement cash) with the rest of the portfolio, so its
    return counts an internal transfer as a flow;
  - a group named `TOTAL` (it collides with the total row in text/CSV output);
  - `--by-group` with no in-scope `returns-group:` tags (the report then shows
    only the TOTAL row).

- **Partial reports.** Because each group is valued independently, a group (or the
  `TOTAL`) that hits one of the two blockers above — an unpriced commodity or an
  elided posting — shows `n/a` across its row, with a `warning:` naming the reason,
  while the other groups still report their figures. The rows are always rendered;
  only when *every* row is unvaluable is nothing shown. In `--format json` an
  unvaluable row carries an `"error"` field (with `null` figures); a computed row's
  `"error"` is `null`, so the schema is the same for both.

  **Exit status.** When any row is unvaluable, `rledger` **exits non-zero** even
  though it still prints the partial report — an incomplete report is not a full
  success, so a script gating on the exit code (`rledger ... && ...`) stops rather
  than consuming a report with silent `n/a` holes. For CSV and text (which have no
  error column) the exit code is the only machine-readable "incomplete" signal.

See [`returns-group:` metadata](../reference/syntax.md#returns-group-metadata) for
the tagging syntax.

### Realized Capital Gains

`capgains` reports **realized** gains and losses — what you *sold*, one row per
disposed tax lot — where `holdings` shows what you still *hold*. Each row carries
the lot's acquisition date, holding period, proceeds, cost basis, and gain/loss,
classified short vs long term.

```bash
rledger report ledger.beancount capgains
```

```text
Realized capital gains
===============================================================================

Sold       Commodity / account      Units  Acquired    Term   Proceeds       Gain
-------------------------------------------------------------------------------
2024-03-01 AAPL Stock                   8  2020-01-01    LT       1200        400
2024-04-01 AAPL Stock                   2  2020-01-01    LT        350        150
2024-04-01 AAPL Stock                   2  2023-06-01    ST        350        110
-------------------------------------------------------------------------------
Short-term    1 disposals   proceeds          350   gain          110 USD
Long-term     2 disposals   proceeds         1550   gain          550 USD
TOTAL       net realized gain          660 USD
```

| Option | Description |
|--------|-------------|
| `-a, --account <PREFIX>` | Only disposals from accounts under this prefix. |
| `-y, --year <YYYY>` | Only disposals in this calendar/tax year. |
| `-e, --end <YYYY-MM-DD>` | Exclude disposals after this date. |
| `--long-term-days <N>` | Override the long-term threshold with a fixed day count (held strictly more than `N` days is long-term). |
| `--irr` | Add the annualized realized return of each closed lot, plus a pooled rate per term and currency (see below). |

**Realized IRR (`--irr`).**

Each closed lot is a round trip — money out at acquisition, money back at sale — so
it has an annualized money-weighted return:

```bash
rledger report ledger.beancount capgains --irr
```

```text
Sold       Commodity / account        Units  Acquired    Term       Proceeds           Gain       IRR
-----------------------------------------------------------------------------------------------------
2020-12-31 AAA Stock                     10  2020-01-01    ST           1250            250    25.00%
2021-12-31 BBB Stock                     10  2020-01-01    LT           1440            440    20.00%
-----------------------------------------------------------------------------------------------------
Short-term    1 disposals   proceeds            1250   gain             250 USD   IRR 25.00%
Long-term     1 disposals   proceeds            1440   gain             440 USD   IRR 20.00%
TOTAL       net realized gain             690 USD   IRR 21.67%
```

The second lot gained 44% in total but reads 20% — the rate is *annualized*, so a
1.44× return over two years is 20%/year compounded. The summary rates pool every
eligible lot's flows into one series and solve once (a money-weighted return over
all the capital that cycled through), which is why the TOTAL is 21.67% and not the
22.50% average of the two rates.

When some lots in a bucket have no defined rate, the summary says so explicitly —
`IRR 25.00% (1 of 3 lots)` — because the disposal count, proceeds and gain on that
line cover *every* lot while the rate can only cover the eligible ones.

> **This is a realized-only return.** It can only see lots you actually closed, so
> it is **not** your portfolio's total return — a position you still hold
> contributes nothing, however it has performed. For the total return including
> unrealized holdings valued at market, use [`report returns`](#investment-returns)
> (money-weighted **and** time-weighted). The two answer different questions:
> `returns` is the portfolio-level view; this is the per-lot view.

A lot shows `n/a` (and is excluded from the pooled rates) when the rate is
undefined: **short sales** (money-in-then-out makes an IRR unconventional and
misleading), lots with **no acquisition date** (e.g. under `AVERAGE` booking, which
merges lots and drops their dates), **same-day round trips** (a zero-day holding
cannot be annualized), a non-positive cost basis, and negative proceeds. A **total
loss** is *not* undefined — it is exactly `-100.00%` at any horizon, and it stays in
the pooled rate, since dropping it would flatter the result by hiding capital that
never came back.

In CSV and JSON the rate is a 2-decimal **percent** in an `irr_pct` field (empty /
`null` when undefined) — the same unit as `report returns`' `money_weighted_return_pct`,
so the two reports' rates are directly comparable. The JSON summaries also carry
`irr_lots` / `irr_lots_total` (the rate's coverage).

A very short hold annualizes to an enormous number — a one-day 20% gain compounds to
about 8×10³⁰ %/yr, arithmetically true but meaningless, and far more digits than a
consumer (or this project's own decimal type) can read back. Rates **above 9999%**
are therefore shown as `>9999%` in the text table and reported as empty / `null` in
CSV/JSON, rather than as a fabricated figure. There is no lower cap: a round trip
cannot lose more than its basis, so no rate falls below -100%.

With `--year` or `--end`, the rate is computed from the flows of the lots that
*closed* in the window; a lot bought in 2019 and sold in 2024 contributes its full
five-year span to a `--year 2024` rate. The rate answers "what did the round trips
I closed in this window earn, annualized", not "what did this window earn".

**How it works.**

- A **disposal** is a reduction that carries a sale price (`@` per-unit or `@@`
  total). A sale crossing several lots produces **one row per lot** — each with its
  own acquisition date and cost basis — which is the shape tax forms (e.g. US Form
  8949) want. A costless transfer of a lot is not a disposal.
- **Proceeds** come from the sale price. For a `@@` total price the proceeds are
  pro-rated across the matched lots so they **sum exactly to the stated total**
  (a single-lot `@@` records the total verbatim, with no division rounding).
- **Cost basis** is the matched lot's booked cost; **gain = proceeds − cost basis**.
- **Short vs long term.** By default a lot is long-term when the sale is **more than
  one calendar year** after acquisition — the leap-year-correct US rule (a 366-day
  holding across a leap day is *not* yet long-term). `--long-term-days N` replaces
  this with a fixed day count. A lot with **no acquisition date** — e.g. under
  `AVERAGE` booking, which merges lots and drops their dates — has an indeterminate
  holding period and is reported as **`unknown`**, never silently short.
- **Short positions.** Covering a short is a disposal: the proceeds are what you
  received opening the short and the cost basis is what you paid to cover (the
  mirror of a long sale, so a cover *below* the short price is a gain). Short-sale
  gains are always **short-term**.
- **Lot matching** uses the ledger's own booking method (`option "booking_method"`,
  per-account `open ... "METHOD"`), so results match `rledger check`. A sale the
  ledger cannot book unambiguously (e.g. a bare `{}` reduction spanning
  different-cost lots under strict booking) is **skipped, not guessed** — run
  `rledger check` first to see those errors.
- **Consumes the loader's booking.** The gains come straight from the ledger's own
  booking pass (`report capgains` never re-books), so the report cannot disagree
  with `rledger check`. A transaction the ledger cannot book is reported as a normal
  load error on stderr, so an incomplete report is never silently mistaken for a
  complete one.
- **Sales without an `@` price.** A reduction at cost with no sale price is a sale
  when its units are not re-acquired at cost in the same transaction; its gain is
  what the transaction's one Income account records. When there is no Income
  posting in the cost currency, or two or more Income accounts book an amount (a
  dividend received in the same transaction as the sale), the gain cannot be told
  apart without a guess: the sale is omitted from the rows and a `warning:` with
  the count is printed to stderr.
- **Total prices split exactly.** For a multi-lot `@@` (total) sale, each lot gets
  its exact pro-rata share (`total × units ÷ total_units`), unrounded — so the split
  is faithful (matching Python beancount) and never distorts or goes negative.
  Rounding to a display precision is left to the presentation layer.
- **Cross-currency disposals are refused by booking.** A sale priced in a different
  currency than the lot's cost basis has no realized gain without an FX rate, so
  `rledger check` reports it (`Cost and price currencies must match`) and it never
  reaches the report. Should a library caller hand the report such a disposal, it is
  omitted from the rows and a `warning:` with the count is printed to stderr.

Not a tax filing: wash-sale adjustments, separating currency gains from asset
gains, lots seeded by `pad` (no well-defined cost basis), and jurisdiction rules
beyond the long-term threshold are out of scope. Gains are reported in each lot's
**cost currency**, summarized per currency for a multi-currency ledger.

### Budget

`budget` reports budgeted versus actual spending. Budgets are declared with
**Fava's `custom "budget"` directive** — plain, unextended Beancount syntax, so a
ledger already budgeted for Fava works here unchanged and the ledger stays the only
source of truth:

```beancount
2024-01-01 custom "budget" Expenses:Food      "monthly" 400.00 USD
2024-01-01 custom "budget" Expenses:Transport "weekly"   70.00 USD
2024-06-01 custom "budget" Expenses:Food      "monthly" 450.00 USD   ; supersedes from June
```

```bash
rledger report ledger.beancount budget --from 2024-02-01 --to 2024-03-01
```

```text
Budget
====================================================================================

Period      2024-02-01 to 2024-03-01 (end exclusive)

Account                      Ccy       Budgeted       Actual    Remaining     Used
------------------------------------------------------------------------------------
Expenses:Food                USD         400.00       120.00       280.00    30.0%
Expenses:Transport           USD         290.00        60.00       230.00    20.7%
------------------------------------------------------------------------------------
TOTAL                        USD         690.00       180.00       510.00    26.1%
```

Totals are per currency (summing across currencies would be meaningless), and each
budget and each posting is counted once — under `--children` a parent row and a child
row overlap by design, so the TOTAL is *not* the sum of the rows. `--format csv` and
`--format json` carry the same TOTAL rows, and JSON adds an `errors` array naming any
directive that could not be read. A figure too large to represent is reported as absent
rather than clamped: `n/a` in text, an empty cell in CSV, `null` in JSON (and named in
`errors`).

Each row is rounded for display independently, and the TOTAL is computed from the
unrounded figures, so on a pro-rated window the printed rows may not add up to the
printed TOTAL by a cent. The TOTAL is the accurate number; it is also *not* the sum of
the rows under `--children`, where a parent row and a child row overlap by design.

A currency the ledger never posts in — a budget added before any spending is recorded —
has no display convention to infer, so a pro-rated figure for it is rounded to 8 decimal
places rather than to the scale of the declared amount. That scale describes the
declaration, not the pro-rated result: rounding `0.5 BTC` accrued over half a month to
one decimal would report `0.2` for a true `0.22580645`.

| Option | Description |
|--------|-------------|
| `-a, --account <PREFIX>` | Only accounts starting with this prefix — the same raw prefix test `balances`, `holdings`, `journal` and `networth` use, so one value selects the same accounts everywhere. (Budget *coverage* under `--children` is matched by account component instead; see below.) |
| `--from <YYYY-MM-DD>` | Window start, inclusive. Defaults to the start of the year being reported on (the year of `--to`), not the current year. |
| `--to <YYYY-MM-DD>` | Window end, **exclusive**. Defaults to *tomorrow*, so the default window includes today's own spending. Because it is exclusive, `--from X --to X` is an empty window and is rejected. |
| `--year <YYYY>` / `--time <EXPR>` | The window as a calendar year or in Fava's time-filter syntax; see [Date windows](#date-windows). Budget sums the postings inside the window itself rather than clamping, which gives the same figures. |
| `--children` | Count spending in subaccounts toward a parent's budget (see below). |

**Intervals** are `daily`, `weekly`, `monthly`, `quarterly` and `yearly` (the bare
nouns `day`, `week`, `month`, `quarter`, `year` are also accepted, case-insensitively,
matching Fava's implementation). An unrecognized interval is reported as a warning and
that directive is skipped — it does not silently become a zero budget.

**How the budget is pro-rated.** Each day in the window accrues its share of the
budget for the calendar interval containing it, so the denominator is a real calendar
length: a monthly budget divides by 28, 29, 30 or 31, and a yearly one by 365 or 366.
Two consequences worth knowing:

- A **whole** calendar period always accrues *exactly* the stated amount — a monthly
  400 over February reads 400.00, in a leap year too.
- An **arbitrary** window pro-rates automatically: the first half of February 2024 is
  14/29 of the monthly figure, no special case needed.

Intervals anchor to **calendar boundaries** (month = the 1st, quarter = Jan/Apr/Jul/Oct 1,
year = Jan 1, week = ISO Monday), *not* to the date on the directive. A budget declared
mid-month starts accruing that day, but each day is still divided by the surrounding
calendar month.

**Superseding.** A later directive replaces an earlier one for the same account **and
currency**, from its own date. Budgets in different currencies for one account stay
simultaneously active and are reported as separate rows — one rate never silently
replaces another denominated differently. Nothing accrues before the first declaration:
a budget is not retroactive.

**Pad-synthesized postings count as spending.** A `pad`/`balance` pair that
reconciles a budgeted account books the difference to it, and `report budget`
counts that like any other posting — the same figure `report balances` and
`report income` show for the same account. It can look surprising, because no
transaction in the file corresponds to it; the plug is the ledger saying that
money did move. If you would rather it did not count against a budget, pad to a
dedicated adjustment account instead of a budgeted one.

**Spending before the budget existed is excluded too.** Both sides of the comparison
start on the day the budget was declared, so adding a budget in June and running the
default year-to-date window compares June's budget against June's spending — not
against January-to-June's. A posting carrying a price or a cost counts toward a budget
in *either* currency it moved: `Expenses:Travel 90.00 EUR @ 1.10 USD` is 90.00 against
a EUR budget and 99.00 against a USD one.

**Parent and child accounts.** By default a budget on `Expenses:Food` covers only
postings booked to `Expenses:Food` itself, matching Fava. Pass `--children` to also
count subaccounts, which *sums* the parent's own budget with any child budgets (they
add; the child is not absorbed).

> **A deliberate deviation from Fava.** Fava selects children with a plain string
> prefix test, so a budget on `Expenses:Food` also captures `Expenses:FoodCourt` — a
> different account that merely shares a name prefix. rledger compares account
> *components*, so only true subaccounts (`Expenses:Food:Restaurant`) match.

`remaining` is `budgeted − actual`, so an overspent account goes negative rather than
clamping at zero, and `used` is `n/a` (not 0%) when nothing was budgeted. Totals are
per currency; summing across currencies would be meaningless. Accounts with spending
but no budget are not listed — [`report balances`](#account-balances) already answers
that question.

This is periodic budget-vs-actual, not envelope budgeting: there is no rollover of
unspent amounts between periods, and no allocation of income into envelopes.

**Warnings.** A budget renders as a perfectly ordinary row even when it can never
match any spending, so the report says what the figures cannot: an account that is
never opened or already closed, a currency the account never posts in, a figure too
large to represent, and a budget smaller than its currency's display precision (which
would otherwise render as `0.00` with `used` `n/a` — indistinguishable from having no
budget). Warnings are written to stderr in every format, and JSON additionally
carries them in-band in its `errors` array, so a consumer parsing only stdout
still sees them. `ag-rledger` puts them in its envelope as structured
`warnings` records, since it discards the process's stderr.

A `custom "budget"` directive that rledger is confident IS a budget but cannot use is
also reported by [`rledger check`](check.md) as `E11001`. Directives whose payload is
not recognizably a Fava budget are left alone everywhere — `custom` is beancount's
open extension point and the name is not rledger's alone.

**Empty reports.** "No budgets declared", "none were in force in this period" and
"the `--account` filter excluded them all" are three different answers, and the report
distinguishes them. JSON carries an `empty` object with a stable `code`
(`none_declared`, `all_rejected`, `none_in_window`, `filtered_out`) alongside the
prose; CSV notes it on stderr, since a comment row would break the parsers CSV exists
for.

### Net Worth Over Time

```bash
rledger report ledger.beancount networth
rledger report ledger.beancount networth -p yearly -c USD
```

| Option | Description |
|--------|-------------|
| `-p, --period <PERIOD>` | Group by period: `daily`, `weekly`, `monthly` (default) or `yearly` |
| `-c, --currency <CURRENCY>` | Only this currency |
| `-a, --account <ACCOUNT>` | Only accounts starting with this prefix |
| `--no-zero` | Hide zero balances |

Amounts are not converted at prices: each currency and commodity is summed in its own units.

### Statistics

```bash
rledger report ledger.beancount stats
rledger report ledger.beancount stats -f json
```

`-f json` prints one object and `-f csv` prints `key,value` rows, both with the same keys in this order: `transactions`, `postings`, `accounts`, `commodities_declared`, `currencies_used`, `balance_assertions`, `prices`, `pads`, `events`, `notes`, `documents`, `queries`, `custom`, `total_directives`, `first_date`, `last_date`. The dates are `null` (JSON) or empty (CSV) when the ledger has no transactions.

The counts are of the ledger after includes and plugins, so an entry a plugin adds (an `auto_accounts` open, an `implicit_prices` price) counts. `commodities_declared` is the number of distinct currencies a `commodity` directive declares; `currencies_used` is the number of distinct currencies anything else names: account currency constraints, posting units, costs and prices, balance assertions, both sides of a `price` directive, and currency metadata. A currency declared and never used counts only in the first; one used and never declared only in the second. [`rledger doctor stats`](doctor.md#statistics) computes the same statistics and prints a subset of them.

Output:

```
Ledger Statistics
========================================

File: ledger.beancount

Date Range:
  First: 2024-01-05
  Last:  2024-01-07

Directives:
  Transactions:              3
  Postings:                  6
  Accounts:                  5
  Commodities declared:      0
  Currencies used:           2
  Balance Assertions:        0
  Prices:                    1
  Pads:                      0
  Events:                    0
  Notes:                     0
  Documents:                 0
  Queries:                   0
  Custom:                    0

Total Directives:            9
```

### Output Formats

```bash
# CSV for spreadsheets
rledger report -f csv ledger.beancount balances > balances.csv

# JSON for scripts
rledger report -f json ledger.beancount balances | jq '.'
```

## See Also

- [query](query.md) - Custom queries with BQL
- [Common Queries](../guides/common-queries.md) - More report examples
