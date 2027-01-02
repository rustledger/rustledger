---
title: BQL Reference
description: Beancount Query Language syntax reference
---

# BQL Reference

BQL (Beancount Query Language) is a SQL-like language for querying beancount ledgers.

## Basic Syntax

```sql
SELECT columns
FROM source
WHERE condition
GROUP BY columns
ORDER BY columns
LIMIT n
```

### Comments

A query may hold `/* ... */` comments wherever it may hold whitespace, as in bean-query:

```sql
/* Net worth, by currency. */
SELECT sum(position) AS net_worth  /* a total, not a running balance */
WHERE account ~ '^(Assets|Liabilities):'
```

A comment may span lines and end the query without a newline after it. It does not nest (the first `*/` closes it), text inside a string is never a comment, and an unclosed `/*` is an error.

`--` is **not** a comment, in bean-query or here: `SELECT 3--2` is `3 - -2`. Text other than whitespace and comments after the `;` that ends a query is an error; bean-query drops it without a word.

## SELECT Clause

### Columns

```sql
/* Basic columns */
SELECT account, date, narration, payee, position

/* The postings wildcard: date, flag, payee, narration, position, as in bean-query */
SELECT *

/* Expressions */
SELECT account, sum(position) AS total

/* Functions */
SELECT year(date), month(date), sum(cost(position))
```

#### Available Columns

Each row in a default `SELECT` is one posting from one transaction. The columns below are evaluated against that pair. Posting-level columns vary across postings in the same transaction; transaction-level columns are identical for every posting in a given transaction. A `?` after a type means the column may be `NULL`. `StringSet` columns are queried with [`IN` / `NOT IN`](#in-operator), not `=` or `~`.

**Transaction columns**

| Column | Type | Description |
|--------|------|-------------|
| `date` | Date | Transaction date |
| `flag` | String | Transaction flag (`*`, `!`, etc.) |
| `payee` | String? | Transaction payee, or `NULL` |
| `narration` | String | Transaction narration |
| `description` | String | `"payee \| narration"` over the non-empty parts: `payee` alone when the narration is empty, `narration` alone when there is no payee |
| `tags` | StringSet | All `#tag` values on the transaction |
| `links` | StringSet | All `^link` values on the transaction |
| `accounts` | StringSet | The accounts of every posting in the transaction, sorted, each once |
| `year`, `month`, `day` | Integer | Date parts (shortcuts for `year(date)` etc.) |
| `id` | Integer? | Stable directive index (matches Python beancount's `id`) |
| `type` | String | Always `"transaction"` for default `SELECT` |
| `entry` | Object | Whole transaction as a structured object (`date`, `flag`, `payee`, `narration`, `tags`, `links`, `meta`, `accounts`) |

**Posting columns**

| Column | Type | Description |
|--------|------|-------------|
| `account` | String | This posting's account |
| `other_accounts` | StringSet | The accounts of every *other* posting in the transaction, sorted, each once. A list, as in bean-query: `str()` and `repr()` give `['Income:Bonus', 'Income:Job']`, and `ORDER BY` compares two lists element by element |
| `position` | Position? | Units + cost (when present) |
| `units` | Amount? | Just the units (number + currency) |
| `number` | Number? | The numeric part of `units` |
| `currency` | String? | The currency part of `units` |
| `cost` | Amount? | Per-posting cost basis, total |
| `cost_number` | Number? | Per-unit cost (`{}` syntax) |
| `cost_currency` | String? | Cost currency |
| `cost_date` | Date? | Cost lot date |
| `cost_label` | String? | Cost label |
| `has_cost` | Boolean | Whether this posting carries a cost |
| `weight` | Amount? | Cost-converted amount used for balancing |
| `price` | Amount? | Posting's `@`/`@@` price annotation |
| `posting_flag` | String? | Per-posting flag, distinct from the transaction's `flag` |
| `meta` | Metadata | This posting's metadata (see [Metadata Functions](#metadata-functions)) |

**Cumulative / contextual columns**

| Column | Type | Description |
|--------|------|-------------|
| `balance` | Inventory? | Cumulative running total across `WHERE`-filtered postings (matches `bean-query`; an `AVERAGE` account is shown as its pool, see below) |
| `account_balance` | Inventory? | Per-account running balance, independent of `WHERE`. Within a transaction it follows booking: a sale never reduces a lot bought earlier in the same transaction (see below) |

`account_balance` realizes lots through the booking engine, the same way `report balances` does. Booking reads each sale against the inventory before its transaction plus the transaction's earlier sales, never its purchases, so the row for a posting shows the account after the transaction's postings up to and including it, read that way. For an `AVERAGE` account or a `{*}` sale, a purchase written earlier in the same transaction therefore stays out of the pool the sale is taken from, matching the cost the journal books the sale at. `balance` adds positions as `bean-query` does, except for an `AVERAGE` account's.

An `AVERAGE` account is shown as its pool on every surface, before a sale and after one: `BALANCES`, `sum(position)`, `balance`, `account_balance`, `JOURNAL` and `report balances`. A pool is one lot per commodity, cost currency and side (long or short), undated, at the weighted-average cost of the lots it holds; `X` held at a USD cost and at a EUR cost are two pools. Booking is unchanged underneath: the dated lots stay for `report capgains`. In `balance`, an `AVERAGE` account's rows are realized as `sum(position)` realizes them (below), so after a sale it shows the pool that remains, not the lots bought plus the sale as a negative lot.

**Source location columns**

| Column | Type | Description |
|--------|------|-------------|
| `filename` | String? | Source file the directive came from |
| `lineno` | Integer? | Line number in that file |
| `location` | String? | `"filename:lineno:"`, with the trailing colon bean-query prints |

An in-memory source (the WASM `query`, a `ParsedLedger`, the FFI `query`) is named `<string>`, as beancount's `load_string` names it. A directive a plugin created is where the plugin located it, as in beancount: an `auto_accounts` Open reports `<auto_accounts>` and its position in the plugin's output, and a Python plugin's `new_metadata('<myplug>', 7)` reports `<myplug>`, 7. A WASM `Ledger` restored with `fromCache` keeps no source, so its source columns are NULL. A pad's synthesized transaction is at its `pad` line in `#entries`, and its postings at the `balance` they satisfy. The columns are NULL only for a directive with no origin at all, such as entries an embedder hands in.

#### Attribute access

A structured value takes `.name` to read one of its fields, as in bean-query. Attributes chain, so `position.units.number` is the number of the posting's units.

| Value | Attributes |
|-------|------------|
| amount (`price`, `weight`, `units(...)`, `cost(...)`, `#balances.amount`, ...) | `number`, `currency` |
| position (`position`) | `units` (an amount), `cost` (a cost, `NULL` without one) |
| cost (`position.cost`) | `number` (per unit), `currency`, `date`, `label` |
| transaction (`entry`) | `date`, `flag`, `payee`, `narration`, `tags`, `links`, `meta`, `accounts` |
| `open` on `#accounts` | `date`, `account`, `currencies` (a list, in the order the directive declares them: `['USD', 'EUR']`; `NULL` when it names none), `booking`, `meta` |
| `close` on `#accounts` | `date`, `account`, `meta` |
| date (`date`, `open.date`, `position.cost.date`, ...) | `year`, `month`, `day` |

```sql
SELECT date, position.units.number, position.cost.date WHERE position.cost IS NOT NULL

SELECT account, open.date, close.date FROM #accounts
```

An attribute the value's type does not have is an error, raised before any row is read, as bean-query's compile error is: `SELECT entry.naration` is `structured type transaction has no attribute 'naration'; its attributes are accounts, date, flag, links, meta, narration, payee, tags`, even when no row matches. A field the type has but the entry leaves empty is `NULL`, as an absent payee is. An attribute of `NULL` is `NULL`. Attribute names are case-insensitive (`entry.NARRATION`), as in bean-query.

The type is known from the table's column (`entry`, `position`, `open`, ...), a subquery's column, and the attributes above. Where it is not known before the rows are read (most function results), an object's missing field is `NULL` as each row is read. A metadata map is not structured: read a key with a subscript, `entry.meta['key']`. `entry.meta.key` also reads it, and is `NULL` where the entry has no such key; bean-query refuses it (`column type is not structured`).

### Column Aliases

```sql
SELECT account AS acc, sum(position) AS balance
SELECT year(date), sum(cost(position)) AS "Total spent" GROUP BY 1
```

Keywords, column names, function names and table names are case-insensitive, as in bean-query: `SELECT ACCOUNT` reads the `account` column. An unquoted alias is folded to lower case (`AS Total` heads the column `total`). An alias in double quotes keeps its case and may start with a digit or hold spaces (`AS "2023"`); write `""` for a `"` inside it.

A string in double quotes that is exactly the name of a column of the table being read is that column, in any clause, as in bean-query: `SELECT "account"` reads the `account` column (headed `"account"`), and `SELECT "x" FROM (SELECT account AS x)` reads the subquery's `x`. Any other double-quoted string is a string (`WHERE account ~ "Cash"`, `SELECT "ACCOUNT"`), and a single-quoted one always is. Write single quotes for a string that must stay one, such as a metadata key: `meta('account')`. In `PIVOT BY`, a double-quoted name always names a target (`PIVOT BY "2023", account`).

## FROM Clause

Without a `FROM`, a query reads the postings of every transaction. `FROM` narrows or replaces that source:

```sql
SELECT account, sum(position) FROM year = 2024 GROUP BY account
SELECT account, sum(position) FROM OPEN ON 2024-01-01 CLOSE ON 2025-01-01 CLEAR GROUP BY account
SELECT date, currency, amount FROM #prices
```

| Form | Effect |
|------|--------|
| `FROM expr` | Keeps the entries `expr` holds for (`FROM has_account('Bank')`, `FROM year = 2024`). A posting column in it filters rows instead; see [String Functions](#string-functions) |
| `OPEN ON date` | Summarizes everything before `date` into entries dated the day before: each balance-sheet account's balance against `account_previous_balances`, the income and expenses into `account_previous_earnings`, and the conversion residual into `account_previous_conversions` |
| `CLOSE ON date` | Drops every entry on or after `date`, and books the period's conversion residual to `account_current_conversions` |
| `CLOSE` | The same, at the end of the ledger |
| `CLEAR` | Transfers the income and expense balances to `account_current_earnings` |

The filter expression comes first, as in beanquery: `FROM year = 2024 OPEN ON 2024-01-01`. The summary, conversion and transfer entries are the ones bean-query books, with its narrations (`Conversion for (-11.0 USD, 10 EUR)`), numbers at its scale and entries in its order. Each residual and earning is computed exactly, so a remainder that rounding would lose is booked rather than dropped. The account names come from the [account-name options](options.md#account-name-options). `PRINT` prints these entries; see [PRINT](#print).

`FROM #name` reads one of the system tables instead of the postings: `#postings`, `#entries`, `#transactions`, `#accounts`, `#balances`, `#commodities`, `#documents`, `#events`, `#notes` and `#prices`. In the `rledger query` shell, `.describe <table>` lists a table's columns. `SELECT *` reads a table's columns as bean-query's `*` does, which is not always all of them: `SELECT * FROM #accounts` is `account`, `open` and `close`, and the `currencies` and `booking` columns, rledger's own copies of `open.currencies` and `open.booking`, are read by name. `FROM` also takes a [subquery](#subqueries), or the name of a table `CREATE TABLE` made earlier in the same session (the query shell, a WASM ledger, or the FFI component's `session`).

## WHERE Clause

### Comparison Operators

```sql
WHERE date = 2024-01-15
WHERE date > 2024-01-01
WHERE date >= 2024-01-01
WHERE date < 2024-12-31
WHERE date <= 2024-12-31
WHERE date != 2024-01-15
```

The two sides must be comparable, as in bean-query: numbers (integers and
decimals in any mix), two dates, or two strings. A date is written bare,
`2024-01-15`; a quoted `'2024-01-15'` is a string, and `date = '2024-01-15'`
is refused before any row is read, with bean-query's message: `operator
"equal(date, str)" not supported`. So are `year = '2024'` and `number < '5'`,
and a comparison of two values of any other type, even the same one:
booleans (`(number > 0) = TRUE`; use the condition itself, or `NOT`),
`NULL` (use `IS NULL`), amounts, positions, inventories, sets and metadata
maps (`operator "equal(amount, amount)" not supported`).

A function's result has its type before any row is read too, the one
bean-query's function registry gives it for its arguments: `year(date) =
'2024'` is `equal(int, str)`, `quarter(date) = 1` is `equal(str, int)` (a
quarter is `2024-Q1`), `units(position) = units(position)` is
`equal(amount, amount)` and `has_account('Assets:Cash') = TRUE` is
`equal(bool, bool)` (use `has_account('Assets:Cash')` itself). An entry's
metadata map is named `metadata` there (`entry.meta = entry.meta` is
`equal(metadata, metadata)`), the `meta` column `dict`.

An arithmetic expression has its type before any row is read too, the one
bean-query's operators give it: `+`, `-`, `*` and `%` of two integers give
an integer, any other mix of integers and decimals (and `/` of any two
numbers) a decimal, `'a' + 'b'` is the string `ab`, `date + 1` and `date -
1` a date, `date - date` an integer, a date and an `interval()` a date. So
`number * 2 = 'x'` is refused as `number = 'x'` is, `equal(decimal, str)`.
Arithmetic on any other pair of types is refused the same way, with
bean-query's message: `TRUE + 1` is `operator "add(bool, int)" not
supported` (a boolean is no number to `+`, though `-TRUE` is `-1`), `number
+ NULL` is `add(decimal, NULL)`, `units(position) * 2` is `mul(amount,
int)`, and `-'x'` is `operator "neg(str)" not supported`. One rledger
extension: a whole-valued decimal counts days too, `date + 30.0`.

`x BETWEEN a AND b` takes the same types: three numbers, three dates or
three strings. `date BETWEEN '2024-01-01' AND '2024-12-31'` is refused with
`operator "date BETWEEN str AND str" not supported`; write the dates bare.

A metadata value (`meta('k')`, `entry_meta('k')`, `any_meta('k')`,
`entry.meta['k']`) has no type until it is read, so it is converted to the
other side's type first, as bean-query converts it: `entry_meta('check') =
'1234'` matches `check: 1234` as well as `check: "1234"`, and
`meta('n') < 100` is NULL (not an error) on a posting whose `n` is not a
number. The same holds in `BETWEEN`, where bean-query refuses a metadata
value instead (`object BETWEEN int AND int`): rledger reads `entry_meta('n')
BETWEEN 1 AND 10` as `entry_meta('n') >= 1 AND entry_meta('n') <= 10`. Two
metadata values are not compared with each other (`meta('a') = meta('b')`):
convert one first, `str(meta('a')) = meta('b')`. `IN` is not checked: a
value of another type is simply not a member. Arithmetic converts a metadata
value the same way: `entry_meta('n') + 1` adds the number, NULL where `n` is
not one, and `entry_meta('n') + 'x'` joins its text. bean-query does not
convert one for `-`, so `-meta('n')` is refused (`neg(object)`): write `0 -
meta('n')` or `neg(decimal(meta('n')))`.

### String Matching

```sql
/* Exact match */
WHERE account = "Assets:Bank:Checking"

/* Regex match (case-insensitive by default) */
WHERE account ~ "Assets:Bank"
WHERE narration ~ "coffee"
WHERE payee ~ "Amazon"
```

### Regular Expressions

Patterns are Python regular expressions, read as bean-query's Python `re`
reads them: `x ~ p` is `re.search(p, x, re.IGNORECASE)`, so it matches
anywhere in `x`, ignoring case (anchor it with `^` or `$`), and `x !~ p` is its
negation. `has_account(p)` and `JOURNAL 'p'` match accounts the same way.
`grep` and `grepn` search case-sensitively, `subst` is `re.sub` (groups are
`\1` or `\g<name>` in the replacement; `$1` is literal text), and
`findfirst` matches from the start of each element, case-sensitively, trying
them in sorted order.

A construct Python has and rledger's regex engine cannot express is an error
naming it, never a different match: lookahead and lookbehind,
backreferences, conditional and atomic groups, possessive quantifiers,
`\N{...}`, and the `(?x)` flag. `subst`
also refuses a pattern that can match the empty string, which `re.sub`
replaces differently. Two divergences remain, on non-ASCII or multi-line
text only: case folding is Unicode simple case folding (Python also matches
`i` with the dotless `ı`), and `$` matches only at the very end, where
Python's also matches before a final newline.

`\b` and `\B` match where Python's do wherever that can be decided exactly.
Python and rledger's regex engine disagree on whether some 13,000
non-ASCII characters are word characters (combining accents written
separately, vowel signs, emoji joiners, superscripts, and characters newer
than an older Python's Unicode), so a pattern with `\b` or `\B` refuses a
text holding one of them, naming it (`the text contains U+0301 ...`), rather
than answering differently. On any other text the answer is Python's, in
every Python from 3.9 to 3.14. `(?a)\b` is the ASCII word boundary, which
both agree on everywhere: it never refuses. `(?a)` also makes `\d`, `\s` and
`\w` ASCII, and folds only ASCII letters when ignoring case. `\B` alone on an
empty text is refused too, since Python 3.14 matches it there and earlier
Pythons do not.
In a query, `AND` and `OR` stop at a left operand that decides them, as
bean-query's do, so `flag = '*' AND narration ~ '\bx'` only matches the
narrations of the rows it keeps.

### Logical Operators

```sql
WHERE account ~ "Assets" AND date >= 2024-01-01
WHERE account ~ "Income" OR account ~ "Expenses"
WHERE NOT account ~ "Equity"
```

#### Long lists of alternatives

An expression may nest only so deep: each operator on the way down counts
one level and each bracket 12, up to 720, and brackets may nest 60 deep.
Past that the query is refused with `expression nesting too deep`, at the
place it passes the limit. A long chain of `OR`s (or `AND`s) counts every
operator, so a generated filter of more than about 360
`account = '...' OR ...` comparisons reaches it. bean-query runs such a
chain; rledger refuses it. Say the alternatives as one `IN` list, whose
elements cost nothing against the limit, or as one regular expression:

```sql
/* Instead of account = 'Assets:A' OR account = 'Assets:B' OR ... */
WHERE account IN ('Assets:A', 'Assets:B', 'Assets:C')

/* Instead of account ~ 'Food' OR account ~ 'Travel' OR ... */
WHERE account ~ 'Food|Travel|Books'
```

### NULL Checks

```sql
WHERE payee IS NOT NULL
WHERE payee IS NULL
```

### IN Operator

`IN` does scalar membership against a literal list, and set membership against a `StringSet` column.

```sql
/* Scalar in a literal set */
WHERE account IN ("Assets:Bank", "Assets:Cash")
WHERE currency IN ("USD", "EUR")

/* Scalar in a column-valued set */
WHERE "vacation" IN tags
WHERE "Assets:Investments:Cash-USD" IN other_accounts

/* Negated form */
WHERE "draft" NOT IN tags
WHERE account NOT IN ("Equity:Opening", "Equity:Closing")
```

#### Set columns

`tags`, `links`, `accounts`, and `other_accounts` are `StringSet`-typed. Equality (`=`) and regex (`~`) don't apply to sets; the only operators that work are `IN` and `NOT IN`. To filter a transaction by which other accounts appear on its postings, put the account literal on the left:

```sql
/* All dividend postings whose other side(s) include Cash-USD */
SELECT date, narration, account, position
WHERE account ~ '^Income:Investment:Dividend'
  AND 'Assets:Investments:Cash-USD' IN other_accounts
```

`other_accounts` is the set of the accounts of every *other* posting in the same transaction: only the current posting is left out, so its own account still appears when another posting in the transaction also uses it, as in bean-query. That is what makes the "find rows where this posting was paired with X" query work.

## GROUP BY Clause

```sql
SELECT account, sum(position)
GROUP BY account

/* Multiple columns */
SELECT year(date), month(date), sum(position)
GROUP BY year(date), month(date)

/* By position (1-indexed) */
SELECT year(date), sum(position)
GROUP BY 1
```

A name in `GROUP BY` names a SELECT alias only if it is that alias as written, after an unquoted name is folded to lower case, as in bean-query: `SELECT account AS Acct … GROUP BY ACCT` groups by it, `SELECT account AS "Acct" … GROUP BY Acct` is an error (`acct` is no column). Group by its position (`GROUP BY 1`) instead.

Every column of a grouped query that is not an aggregate must be one of its groups, as in bean-query: a `GROUP BY` item names it by position, by its column name, or by being the same expression (parentheses and the case of a function name aside). Otherwise the query is an error, naming each column missing: `SELECT account, sum(position) GROUP BY year` fails with `all non-aggregates must be covered by GROUP-BY clause in aggregate query: the following targets are missing: "account"`, as a year's total has no one account. The same holds for an `ORDER BY` expression that is no SELECT column, which the message names `"None"`: `SELECT account, sum(position) GROUP BY account ORDER BY date` is an error. Add the column to `GROUP BY` (`GROUP BY year, account`), or aggregate it (`first(date)`, `max(date)`). A function of a group is not one itself: `SELECT account, length(account), count(*) GROUP BY account` needs `GROUP BY account, 2`. Without `GROUP BY`, a query with an aggregate groups by every non-aggregate column (`SELECT account, sum(position)` is `… GROUP BY account`), so only an `ORDER BY` can miss.

A SELECT column that holds an aggregate may not also read a column outside it, as in bean-query: `SELECT account, number + sum(number) GROUP BY account` fails with `mixed aggregates and non-aggregates are not allowed`, since `number` has no one value per group (rledger used to read the group's first row). The column counts even under a function (`length(account) + count(*)`); a constant (`sum(number) + 1`) and a column inside the aggregate (`sum(number + 1)`) do not.

### HAVING

`HAVING` filters the groups, and must be an aggregate expression, as in bean-query: `… GROUP BY account HAVING account = 'Assets:Cash'` fails with `the HAVING clause must be an aggregate expression`. Filter on a group with `WHERE`, or beside an aggregate: `HAVING count(*) > 0 AND account = 'Assets:Cash'`. A name in `HAVING` outside its aggregates is the group's value of the SELECT column of that name or alias, so an alias of an aggregate makes the clause an aggregate one (`SELECT account, count(*) AS n … HAVING n > 1`, which bean-query refuses as an unknown column). A column that is no SELECT column is an error there (`HAVING reads "number" outside an aggregate, and it is not a SELECT column: it has no one value per group`), and so is one under a function unless the SELECT column is that column itself. bean-query runs `HAVING sum(number) > number`, but reads `number` off the last posting it scanned, the same posting for every group, so its answer depends on the ledger's order; rledger refuses it (compatibility Q-29).

## ORDER BY Clause

```sql
ORDER BY date
ORDER BY date DESC
ORDER BY account ASC

/* Multiple columns */
ORDER BY year(date), month(date)

/* By expression */
ORDER BY sum(position) DESC

/* By position (1-indexed) */
ORDER BY 2 DESC
```

A position that is no SELECT column, `0` included, is an error, as in bean-query: `SELECT account ORDER BY 5` fails with `invalid ORDER-BY column index 5`.

Amounts sort by currency, then number, so each currency's values stay
together: `-5.00 EUR`, `5.00 EUR`, `-5 USD`, `5 USD`. Positions sort by units
currency (`USD`, `EUR`, `JPY`, `CAD`, `GBP`, `AUD`, `NZD`, `CHF` first, as in
beancount, then the rest alphabetically), then cost, then units; an inventory
by its positions sorted, compared in turn. NULL sorts first in ascending order.

## LIMIT Clause

```sql
LIMIT 10
LIMIT 100
```

## PIVOT BY Clause

Pivot results to create columns from row values:

```sql
/* Expenses by category and year, pivoted by year */
SELECT root(account, 2), year(date), sum(cost(position))
WHERE account ~ "Expenses"
GROUP BY 1, 2
PIVOT BY 1, 2
```

PIVOT BY takes exactly two SELECT output columns: the first names the rows, the second's values become the new columns, and the second must also be a GROUP BY column. Name each by its column name, which must match the header exactly (`"Acct"` for `AS "Acct"`), or by its 1-based position. rledger also accepts an expression that is one of the SELECT targets (`PIVOT BY account, year(date)`), which bean-query rejects as a syntax error; an expression that is not a target is an error.

The new columns are the second column's values sorted by value, NULL first, as
bean-query sorts them. The rows follow the query's `ORDER BY`, applied before
the pivot, and are sorted by the first column's values when there is none.
`LIMIT` counts the pivoted rows. Each new column is headed by its value as
bean-query heads it, Python's `str()` of the value: `10 HOOL {10 USD, 2024-01-02}`,
`2024-01-02`, `True` / `False`, and `None` for NULL.

## Aggregate Functions

| Function | Description |
|----------|-------------|
| `sum(position)` | Sum positions |
| `count(*)` | Count rows; `count()` too, a rustledger spelling bean-query refuses |
| `first(x)` | First value |
| `last(x)` | Last value |
| `min(x)` | Minimum value: the first value `ORDER BY x` would give (NULLs skipped) |
| `max(x)` | Maximum value: the first value `ORDER BY x DESC` would give (NULLs skipped) |
| `avg(x)` | Average value |

### Examples

```sql
SELECT account, sum(position) GROUP BY account
SELECT count(*) WHERE account ~ "Expenses"
SELECT min(date), max(date)
```

`*` is an argument of `count` only, as in bean-query: `sum(*)` is an error.

`min` and `max` work on numbers, strings, dates, booleans (`false < true`),
amounts, positions and inventories, in `ORDER BY`'s order. Amounts compare by
currency, then number, so across currencies the result follows the currency
order, not size: `max(units(position))` over `5 EUR` and `3 USD` is `3 USD`.
bean-query answers `5 EUR` there; see section 15 of the
[compatibility notes](compatibility.md).

`sum(position)` over the postings of one `AVERAGE` account (booking `AVERAGE`
through its `open` or the ledger's `booking_method` option; with `GROUP BY
account`, or a `WHERE` that keeps one account) shows the account's holding the
way booking realizes it: the selected postings are replayed through the
booking engine, as `BALANCES` does, and each pool (commodity, cost currency
and side) is then shown as one lot at its weighted-average cost. A long and a
short stay apart, so `3 X {102 USD}` beside `-2 X {101 USD}` is shown as both,
never netted into one lot. Every other sum adds positions, as bean-query does.

When the selected postings cannot be realized on their own, because a `WHERE`
keeps a sale but not enough of the purchases it sold from, the result is the
plain sum of those postings: the sale appears as a negative lot at the cost
it was booked at, beside the purchases that were kept. `balance` does the same
for those rows, and so does `BALANCES` for an account partly selected by its
`FROM` or `WHERE`. Python beancount has no `AVERAGE`
booking, so there is no bean-query answer to compare with.

## Window Functions

Window functions are a rustledger extension: bean-query has no `OVER` clause
and rejects these queries as a syntax error. A window function gives a value
on every posting row, computed over the rows of its window:

```sql
SELECT date, account, number,
       row_number() OVER (PARTITION BY account ORDER BY date),
       min(number) OVER (PARTITION BY account ORDER BY date),
       max(number) OVER (PARTITION BY account)
```

| Function | Description |
|----------|-------------|
| `row_number()` | Position of the row in its partition, from 1 |
| `rank()` | Rank by the window's `ORDER BY`; tied rows share a rank and leave a gap |
| `dense_rank()` | As `rank()`, without the gaps |
| `min(x)` | Minimum of `x` over the window frame |
| `max(x)` | Maximum of `x` over the window frame |

`OVER` takes an optional `PARTITION BY` list, which splits the rows into
independent groups, and an optional `ORDER BY` list, which orders the rows
within each group. Each window function uses its own `OVER` clause. Window
functions cannot be combined with `GROUP BY` or aggregates, and explicit
frames (`ROWS BETWEEN ...`) are not supported.

`min` and `max` use SQL's default frame. Without an `ORDER BY` the frame is
the whole partition, so each row gets the partition's minimum or maximum.
With an `ORDER BY`, the frame runs from the first row of the partition through
the current row and the rows that tie with it on the `ORDER BY` values, so
the result is a running minimum or maximum. Values compare as in the
aggregate `min` and `max`: NULLs are skipped, a frame with nothing else is
NULL, and amounts, positions and inventories compare in `ORDER BY`'s order
(an amount by currency, then number).

## Scalar Functions

A function given a `NULL` argument returns `NULL`, as in bean-query, so one
row with no payee reads as a blank rather than failing the query:
`substr(payee, 0, 2)` and `meta(payee)` are `NULL` where `payee` is, as are
`-cost_number` and `cost_number BETWEEN 1 AND 2` where there is no cost, and
`getitem(x, NULL, default)` is the default for a non-`NULL` `x` (a `NULL` `x`
gives `NULL`). `empty(NULL)` and `convert(NULL, 'USD')` are `NULL` too: a missing
inventory is not known to be empty, and a missing amount is not zero (an
*empty* inventory is still empty, and converts to an empty inventory, as in
bean-query: `convert` of an inventory is always an inventory, even one holding
a single position in the target currency). An aggregate
over no rows is `NULL`, so `convert(sum(position), 'USD')` with no matching row
is `NULL`, as `value(sum(position))` is. The
exceptions: `coalesce` exists to look at `NULL`; `joinstr` of several values
skips the `NULL` ones; and, deliberately unlike bean-query, `convert` refuses a
`NULL` target currency and `value` any `NULL` second argument, a currency or a
date (it usually means an aggregate found no rows), and a `NULL` date in
`convert` or `getprice` means the latest price.

A call whose arguments' types match none of the function's signatures is
refused before any row is read, as bean-query refuses it, naming the types:
`number(1)` is `no function matches "number(int)" name and argument types`,
even with `WHERE FALSE`. So are `date(2024, 1.5, 1)`, `maxwidth(payee, 6.5)`,
`splitcomp(account, ':', 1.5)` and `grepn(regex, str, 1.5)` (a decimal where
an integer is taken), `getprice('HOOL', 'USD', '2024-01-01')` (a date given
as a string), `findfirst(regex, narration)` (a string, where it searches a
set: use `narration ~ regex`), `value()` and `only()` of an amount or
`only()` of a position, and `avg(TRUE)`. rustledger takes a few types
bean-query does not ([compatibility](compatibility.md) Q-38 to Q-43):
`currency()` and `number()` of a position or an inventory, `getitem()` and
`get()` of an inventory by currency, `joinstr()` of one value of any type or
of several, an integer in `safediv()`, `possign()` and `date_bin()`, and
`count()`. A `NULL` argument or a metadata value (`meta('k')`) is read by
its value on each row, where bean-query refuses `length(nonetype)` and
`sum(object)`: `length(NULL)` is `NULL`, `sum(entry_meta('n'))` sums the
numbers, and a metadata value of a type the function does not take is
refused when its row is read, in the same words.

`convert`, `value` and `getprice` read only the ledger's `price` directives,
like bean-query's: a posting's `@` or `@@` price, or its cost, is not a price
until `plugin "beancount.plugins.implicit_prices"` turns it into one. Without
the plugin, `100 EUR @ 1.10 USD` alone leaves `convert(position, 'USD')` at
`100 EUR`; with it, the result is `110.00 USD`.

Which price they use: the pair's own, in either direction (`getprice('EUR',
'USD')` finds a `price USD 0.90 EUR` too, as its reciprocal), as of the date
argument, or the latest one without it. `convert` of a position or inventory
that has no such price goes through the position's cost currency, `number ×
rate1 × rate2`, as bean-query does. Where all of that finds nothing,
bean-query gives up (`getprice` is `NULL`, `convert` leaves the amount
unconverted) and rustledger goes further, chaining through one other currency:
with `price GBP 4.80 SAR` and `price USD 3.75 SAR` only, `getprice('GBP',
'USD')` is `1.28` and `100.00 GBP` converts to `128.00 USD`. Of several such
paths it takes the one whose older price is the more recent. That chaining is
a rustledger extension, `Q-25` in the
[compatibility report](compatibility.md); everywhere else the answer is
bean-query's, to the digit.

`str(x)` renders any value as text. A position or inventory reads as Python
prints it, as in bean-query: `10 USD`, `2 HOOL {100 USD, 2024-01-05}`,
`(10 USD, 3 EUR)`, and `()` for an empty one. A set reads as its elements,
sorted and joined with `,` (`t1,t2`), the same string as `joinstr()` and the
CSV cell; metadata or an `entry` reads as its cell does (`{key: value}`).
bean-query prints the Python repr of each (`frozenset({'t1'})`). `other_accounts` is a list, as in
bean-query, and reads as it does there: `['Income:Bonus', 'Income:Job']`. So is
`open.currencies`, in the order the `open` directive declares them:
`['USD', 'EUR', 'CAD']`.

`repr(x)` is Python's `repr()` of the value, as in bean-query:
`Decimal('10')`, `'Assets:Cash'`, `datetime.date(2024, 1, 2)`, `1`, `True`,
`frozenset({'t1'})`, `['Income:Bonus', 'Income:Job']` for `other_accounts`
(a list, there and here, through an alias or a subquery too) and `relativedelta(months=+1)` for an interval; an amount, a position or an
inventory reads as `str()` gives it (`10 USD`), as beancount's classes print.
`NULL` stays `NULL`. Two differences: a set lists its elements sorted, where
Python's order changes from run to run, and a metadata map or an `entry`
reads as `str()` gives it, where bean-query dumps the Python object
(compatibility.md Q-32).

### Date Functions

| Function | Description | Example |
|----------|-------------|---------|
| `year(date)` | Extract year | `2024` |
| `month(date)` | Extract month | `3` |
| `day(date)` | Extract day | `15` |
| `quarter(date)` | Extract quarter | `1` |
| `weekday(date)` | Day-of-week name (`Mon`..`Sun`) | `Fri` |
| `today()` | Current date | `2024-03-15` |
| `parse_date(str[, format])` | Date read from text; without a `format`, ISO, `MM/DD/YYYY` or a month name, a two-digit year being the one within 50 years of today | `2024-03-15` |
| `yearmonth(date)` | First of that month, as a date | `2024-03-01` |

### Amount Functions

| Function | Description |
|----------|-------------|
| `cost(position)` | Convert to cost basis |
| `units(position)` | Get units (number + currency) |
| `currency(position)` | Get currency; of an inventory, its first held position's, `NULL` when it holds nothing |
| `commodity(amount)` | Get the currency of an **amount** |
| `number(amount)` | Extract number from amount; of a position, its units' number; of an inventory, the total when it holds one currency, `NULL` when it holds several or nothing |
| `neg(x)` | Negate a number, amount, position or inventory; a position keeps its cost |
| `abs(x)` | Absolute value of a number, position or inventory; a position keeps its cost |
| `possign(x, account)` | Flip the sign for a credit-normal account (Income, Liabilities, Equity, including `name_*` renames), unchanged otherwise; takes a number, amount, position or inventory |
| `filter_currency(x, currency)` | The positions of a position or inventory held in `currency`, else `NULL`; a position gives itself or `NULL` |

Negating or taking the absolute value of an inventory keeps each lot's
cost; a lot's exact <span v-pre>`{{T}}`</span> total is rebuilt as units x per-unit, as after
an `Inventory::merge`.

`commodity()` and `currency()` overlap but are not interchangeable.
`commodity()` takes an amount, which is how `bean-query` spells it, so
`commodity(units(position))` and `commodity(cost(position))` let you ask for
the units currency and the cost currency separately — on `2 HOOL {10.00 USD}`
they return `HOOL` and `USD`. `currency(position)` takes a position and always
answers about its units; it is a rustledger extension that `bean-query`
rejects. Prefer `commodity()` in queries you want to run under both.

`cost(position)` over the `position` column is what the posting's units cost,
signed like its units, and matches its `weight`. A lot of 3 X bought at a total
cost of 500 USD costs 500, though its per-unit cost is 500/3 rounded, and the
sale that empties it costs -500, so an emptied account's `sum(cost(position))`
is exactly zero. bean-query multiplies the rounded per-unit cost back out and
gives 500.0000000000000000000000001. `BALANCES AT COST` values a held lot at
its total the same way, and `JOURNAL ... AT COST` shows each row's exact cost
and a running balance of them. `SELECT ... FROM #postings` gives the same
`cost(position)` and `weight(position)` as the default FROM, and so does a
subquery that passes the posting column through, as in
`FROM (SELECT account, position)`, renamed, nested, or from its `SELECT *`.
A column the subquery computes (`units(position) AS position`), or one from a
DISTINCT or grouped subquery, is a value and has no posting to read: its
`weight` skips any price (`units × per-unit` for a lot held at cost, else its
units), and its `cost` is `units × per-unit`, rounded as the per-unit cost is.

`cost()` of an inventory, such as `cost(sum(position))`, is an inventory of
what each lot cost, per currency, as in bean-query: an account holding
30 USD and 207 EUR of cost gives `207 EUR, 30 USD`. `sum(position)` keeps each
lot's exact total, so `cost(sum(position))` equals `sum(cost(position))` over
the same rows. `number()` of it gives the number when there is one currency
and NULL when there are several.

### String Functions

| Function | Description |
|----------|-------------|
| `length(str)` | String length |
| `repr(x)` | Python's `repr()` of any value: `Decimal('10')`, `'Assets:Cash'` |
| `upper(str)` | Convert to uppercase |
| `lower(str)` | Convert to lowercase |
| `root(account, n)` | First n account segments |
| `leaf(account)` | Last account segment |
| `parent(account)` | All but last segment |
| `findfirst(regex, set)` | First element, in sorted order, that the regex matches from its start, else `NULL` |
| `grep(regex, str)` | The part of `str` the regex matches, else `NULL` |
| `grepn(regex, str, n)` | Group `n` of the regex's match in `str`, else `NULL` |
| `subst(regex, replacement, str)` | `str` with every match replaced, as Python's `re.sub` |
| `splitcomp(str, delim, n)` | Part `n` of `str` split at `delim`, from 0; a negative `n` counts from the end (`-1` is the last part); `NULL` when there is no such part |
| `has_account(regex)` | True if **any** posting on the entry has a matching account |

`has_account()` asks about the whole entry, not the current posting, so it is
true on every row of a transaction that touches a matching account. It also
works as an entry filter: `BALANCES FROM has_account('Assets')`.

A posting column in a `FROM` filter (`account`, `number`, `position`, ...) is
a row filter instead, as in beanquery: `FROM account ~ 'Bank'` keeps the bank
postings only, the same as `WHERE account ~ 'Bank'`, applied after `OPEN ON`,
`CLOSE` and `CLEAR`. `BALANCES`' `WHERE` filters the postings before they are
summed, as bean-query's does, so `BALANCES WHERE x` is `BALANCES FROM x`, and
both are `SELECT account, sum(position) WHERE x GROUP BY account`:
`BALANCES WHERE year = 2024` sums each account's 2024 postings, a sale in 2024
of a lot bought earlier showing as a negative lot. An account every one of
whose postings is selected shows its booked total. Because the `WHERE` reads
postings, `balance` and `account_balance` are refused there: to filter
accounts by their total, use `SELECT account, sum(position) ... GROUP BY
account HAVING ...`. `PRINT` prints whole entries, so it rejects a posting
column in its `FROM`; use `PRINT FROM has_account('Bank')`.

### Metadata Functions

Beancount metadata can live on a **transaction** (the line under the header,
before any postings) or on a **posting** (indented one level deeper than the
posting itself). BQL exposes three lookup functions because the distinction
matters at query time:

| Function | Looks at | Use when |
|----------|----------|----------|
| `meta(key)` | Posting metadata only | The key is set per-posting (e.g. a `lot-id` on one leg of a transfer) |
| `entry_meta(key)` | Transaction metadata only | The key is set on the transaction header (e.g. a `budget-category` shared by every posting) |
| `any_meta(key)` | Posting first, then transaction | You don't know or don't care which level it's set on |

All three return `NULL` when the key is absent at the relevant level — so a
`WHERE meta('foo') = 'bar'` filter quietly drops every row when `foo` was
actually set on the transaction.

`getitem(map, key)` reads one key of any metadata map, such as `entry.meta`,
and is `NULL` when the key is absent. With a third argument,
`getitem(map, key, default)` returns `default` instead, as bean-query does:
`getitem(entry.meta, 'concept', narration)`. The default replaces only a
missing key, not a key written with no value. Of an inventory,
`getitem(balance, 'USD')` is its units in that currency (`10 USD`), where
bean-query, whose inventory is keyed by currency and cost, gives `NULL`
(compatibility Q-39). `get()` is another name for `getitem()`.

Commodity metadata is separate, because it lives on a `commodity` directive
rather than on any transaction or posting:

| Function | Returns |
|----------|---------|
| `commodity_meta(currency)` | The whole metadata map of that currency's `commodity` directive |
| `commodity_meta(currency, key)` | One key from it |
| `currency_meta(...)` | Alias for `commodity_meta`, same two forms |

Both return `NULL` for a currency with no `commodity` directive, and for a
key that directive does not set. A currency declared more than once resolves
to the **last** declaration.

```beancount
2024-01-15 * "Grocery Store"
  budget-category: "food"          ; on the transaction
  Expenses:Food:Groceries  85.00 USD
    receipt-id: "R-12345"          ; on this posting only
  Assets:Bank:Checking
```

```sql
/* Doesn't match: budget-category is on the transaction, not the posting. */
SELECT account WHERE meta('budget-category') = 'food'

/* Matches every posting in the transaction. */
SELECT account WHERE entry_meta('budget-category') = 'food'

/* Matches whichever level happens to carry the key. */
SELECT account WHERE any_meta('budget-category') = 'food'

/* Matches only the Expenses posting, since receipt-id is per-posting. */
SELECT account WHERE meta('receipt-id') = 'R-12345'
```

This mirrors Python `bean-query`'s `meta` / `entry_meta` / `any_meta`
exactly, so queries are portable between the two engines.

To ask whether a key is set at all, test the map for the key with `IN`. Like
bean-query, `IN` on a metadata map looks at its keys, on the posting's `meta`,
on `entry.meta`, and on the `meta` columns of the system tables:

```sql
/* Postings that carry a receipt-id, whatever its value. */
SELECT account WHERE 'receipt-id' IN meta

/* Transactions with no budget-category on the header. */
SELECT DISTINCT narration WHERE 'budget-category' NOT IN entry.meta
```

`IN` on the `entry` column is the one divergence from bean-query: the
column is a structured object here, so `'narration' IN entry` asks whether
the entry HAS a `narration` field, where bean-query searches its field
values. Metadata maps are what `IN` is written against.

### Examples

```sql
/* Expense by category */
SELECT root(account, 2) AS category, sum(cost(position))
WHERE account ~ "Expenses"
GROUP BY category

/* Monthly totals */
SELECT year(date) AS y, month(date) AS m, sum(cost(position))
GROUP BY y, m
ORDER BY y, m
```

## Position and Amount

BQL distinguishes between:

- **Position**: Amount with cost basis (e.g., `10 AAPL {150.00 USD}`)
- **Amount**: Simple number with currency (e.g., `1500.00 USD`)

### Converting Positions

```sql
/* Get cost in operating currency */
SELECT sum(cost(position))

/* Get units (number + currency) */
SELECT sum(units(position))

/* Get currency */
SELECT currency(position)
```

## Date Literals

Dates without quotes:

```sql
WHERE date = 2024-01-15
WHERE date >= 2024-01-01 AND date < 2024-04-01
```

## Date Arithmetic

A date takes a whole number of days on either side of `+`, and gives a date back:

```sql
WHERE date >= 2026-07-01 AND date < 2026-07-01 + 365
SELECT 2026-07-01 - 30 AS a_month_earlier
```

Subtracting one date from another gives the number of days between them:

```sql
SELECT max(date) - min(date) AS days_covered
```

The count has to be whole. `2026-07-01 + 0.5` is an error rather than a guess,
because a date has day resolution; a whole-valued decimal such as `30.0` is
fine. `date_add(date, days)` spells the same shift as a function.

`interval('2 months')` names the unit, as in bean-query: a whole number,
optionally signed, then whitespace, then `day`, `week`, `month`, `year`,
`decade`, `century` or `millennium`, with an optional `s` (`'1 day'`, `'-1
year'`, `'+12 months'`, `'3 weeks'`). The match is exact and case-sensitive,
and any other string is `NULL`, not an error: `'1 Day'`, `'2 centuries'`
(the plural is only an added `s`). Adding months or years clamps to the
month's end, as Python's `relativedelta` does: `2024-01-31 + interval('1
month')` is `2024-02-29`.

bean-query 0.2.0 answers `NULL` for `week`, `decade`, `century` and
`millennium`: its `interval()` has branches for them that its pattern never
reaches. rledger reads them as those branches mean them, a week as seven days
and the others as 10, 100 and 1000 years (compatibility.md Q-35).

```sql
SELECT date + interval('1 month') AS next_month
WHERE date >= 2026-07-01 - interval('1 year')
SELECT date_bin(interval('7 days'), date, 2026-01-05) AS week, sum(position)
GROUP BY week
```

rledger also takes two forms of its own (compatibility.md Q-33):
`interval('week')`, one unit (`day`, `week`, `month`, `quarter`, `year`, plural
or one letter, any case), and `interval(3, 'week')`, a count and such a unit.
bean-query answers the first `NULL` and refuses the second.

An interval is a Python `relativedelta`, as in bean-query: years, months and
days, held apart. Months past eleven fold into years (`interval('13 months')`
is 1 year and 1 month), a week is seven days and a quarter three months, and
nothing else folds, so `1 month` and `30 days` are different intervals, and
so are `1 year -1 month` and `11 months`; `GROUP BY` and `DISTINCT` keep them
apart, as bean-query does. An interval prints its non-zero fields, largest
first, `1 day`, `-2 months` or `1 year 1 month 1 day`, in a cell and in
`str()`, where bean-query prints `relativedelta(years=+1, months=+1,
days=+1)`; `repr()` gives that form (Q-34). The fields are the ones the
`relativedelta` holds, so a quarter prints as its months, a week as its days
and twelve months or more as years: `interval(3, 'quarter')` is `9 months`,
`interval('2 weeks')` is `14 days`, `interval('13 months')` is `1 year 1
month`. In JSON it is `{"years": 1, "months": 1, "days": 1}`.

Two intervals add and subtract field by field: `interval('1 day') +
interval('2 days')` is `3 days`, `interval('1 year') + interval('1 month')`
is `1 year 1 month`, and `interval('1 month') + interval('1 day')` is
`1 month 1 day`. Applied to a date, the years and months go first, the day
clamped to the month's end, then the days: `2024-01-31 + (interval('1 month')
+ interval('1 day'))` is `2024-03-01`, and subtracting goes back the months
first too. bean-query types the difference of two intervals `date` and then
fails to print it; rledger types it the same and prints the interval
(compatibility.md Q-37). As in bean-query, intervals cannot be compared,
negated or multiplied (`operator "less(relativedelta, relativedelta)" not
supported`); `ORDER BY` an interval, which bean-query cannot sort, orders
them roughly by length, a month as 30 days.

### date_bin

`date_bin(stride, source, origin)` is the first day of the bin of `stride`
that `source` falls in, the bins laid out from `origin`. The stride is an
`interval()`, a string read as `interval()` reads one (`'7 days'`, `'1
month'`, and rledger's `'month'` or `'2 quarters'`), or a number of days.

- A stride of days or weeks bins by whole strides from the origin, before it
  as after it: `date_bin('3 days', 2023-12-30, 2024-01-01)` is `2023-12-29`.
- A stride of months, quarters or years steps from the origin, a stride at a
  time, as bean-query does, so the bins keep the origin's day (and, for
  years, its month): `date_bin('1 month', 2024-01-02, 2023-12-15)` is
  `2023-12-15`, `date_bin('1 year', 2025-02-01, 2023-03-15)` is
  `2024-03-15`. Each step clamps to the month's end and is not restored, so
  from an origin on the 31st the bins drift: 2024-01-31, 2024-02-29,
  2024-03-29, and on.
- A source on a bin's first day is in that bin:
  `date_bin('1 month', 2024-02-01, 2024-01-01)` is `2024-02-01`, where
  bean-query answers `2024-01-01` (compatibility.md Q-36).
- A stride of months and days together (`interval('1 month') +
  interval('1 day')`) steps from the origin a stride at a time, as a month
  stride does: `date_bin(interval('1 month') + interval('1 day'),
  2024-03-15, 2024-01-01)` is `2024-03-03`. One whose step stops advancing
  (`1 month -29 days` takes 2024-01-31 to itself) is an error, where
  bean-query's loop never ends (Q-36). Such a stride is stepped at most
  100,000 times from the origin; a bin further away is an error (`stride ...
  takes more than 100000 steps`), where bean-query has no limit. 100,000
  strides of `1 month 1 day` are more than 8,000 years.
- A negative stride (one whose first step does not move past the origin) is
  `NULL`, as in bean-query; a zero stride is an error.

## Tags and Links

### Filtering by Tag

```sql
WHERE "vacation" IN tags
WHERE "project" IN tags
```

### Filtering by Link

```sql
WHERE "trip-2024" IN links
```

## PRINT

`PRINT` writes entries back as ledger text, each in `rledger format`'s
canonical form, with postings aligned within the entry:

```sql
PRINT FROM has_account('Assets:Bank') OPEN ON 2024-01-01
```

It prints the entries the `FROM` clause leaves. `OPEN ON` gives the `open`
directives still active at the date, the last price of each currency pair,
the opening-balance summaries, and every entry from the date on. `CLOSE ON`
cuts off at the date, and `CLOSE` and `CLEAR` add their conversion and
transfer entries. The filter reads each entry, whatever its type, the way the
`#entries` table does: `narration` is NULL on an `open`, as are `tags` and
`links` on any entry but a transaction, note or document, and
`has_account(regex)` matches the accounts the entry names.

## Subqueries

A subquery can be used as the source of a `FROM` clause:

```sql
SELECT account, total
FROM (SELECT account, sum(position) AS total GROUP BY account)
```

## Examples

### Account Balances

```sql
SELECT account, sum(position)
GROUP BY account
ORDER BY account
```

### Monthly Expenses

```sql
SELECT year(date), month(date), sum(cost(position))
WHERE account ~ "Expenses"
GROUP BY 1, 2
ORDER BY 1, 2
```

### Top Spending Categories

```sql
SELECT root(account, 2), sum(cost(position))
WHERE account ~ "Expenses"
GROUP BY 1
ORDER BY 2 DESC
LIMIT 10
```

### Transactions with Payee

```sql
SELECT date, payee, narration, account, position
WHERE payee ~ "Amazon"
ORDER BY date DESC
```

### Net Worth

```sql
SELECT sum(cost(position))
WHERE account ~ "Assets" OR account ~ "Liabilities"
```

### Year-over-Year

```sql
/* Run separate queries for each year */
SELECT root(account, 2), sum(cost(position)) AS "2023"
WHERE account ~ "Expenses" AND year(date) = 2023
GROUP BY 1
ORDER BY 1

SELECT root(account, 2), sum(cost(position)) AS "2024"
WHERE account ~ "Expenses" AND year(date) = 2024
GROUP BY 1
ORDER BY 1
```

## Output Formats

```bash
# Text (default)
rledger query ledger.beancount "SELECT ..."

# CSV
rledger query -f csv ledger.beancount "SELECT ..."

# JSON
rledger query -f json ledger.beancount "SELECT ..."
```

The JSON output's shape (positional rows, and how amounts, positions and
inventories are written) is described in the
[Integration Guide](../guides/integration.md#json-output). An inventory cell
lists the same positions text and CSV print for it, with their costs.

In CSV, a row whose one field is empty (an empty string, `NULL`, an empty
set) is written `""`, as Python's `csv` writes it for bean-query, so a CSV
reader does not skip it as a blank line.

## Tips

### Use Regex for Account Matching

```sql
/* Match all bank accounts */
WHERE account ~ "Assets:Bank"

/* Match any asset */
WHERE account ~ "^Assets:"
```

### Group by Account Hierarchy

```sql
/* Top-level categories */
SELECT root(account, 1), sum(position) GROUP BY 1

/* Two levels deep */
SELECT root(account, 2), sum(position) GROUP BY 1
```

### Date Range Filtering

```sql
/* This year */
WHERE year(date) = year(today())

/* This month */
WHERE year(date) = year(today()) AND month(date) = month(today())

/* Specific date range */
WHERE date >= 2024-01-01 AND date < 2024-02-01
```

## See Also

- [query command](../commands/query.md) - Running queries
- [Common Queries](../guides/common-queries.md) - Useful query examples
