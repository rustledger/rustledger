# Beancount Compatibility Report

This document describes the compatibility between rustledger and Python beancount, based on testing 792 real-world beancount files from multiple sources.

## Summary

| Metric | Value |
|--------|-------|
| Files tested | 792 |
| Check exit match | **100%** |
| BQL query data match | **100%** |
| Full-AST match | **100%** |

## Test Sources

Files were collected from:

- beancount v2/v3 official repositories
- beancount-parser-lima test suite
- fava web interface fixtures
- beangulp importer framework
- ledger2beancount converter tests
- beancount-import test data
- Community plugin repositories

## Compatibility Status

With 100% check compatibility on 792 files, rustledger matches Python beancount's validation behavior on the tested corpus. The test suite includes files from:

- Official beancount v2/v3 repositories
- Parser conformance tests
- Real-world example ledgers
- Edge cases and error scenarios

Files with expected Python-only errors (plugin configuration, deprecated options) were excluded from the test set as they test Python-specific features.

## Known Differences

### 1. Multi-Currency Transactions

Both engines refuse a transaction whose postings in different currencies do
not balance (`Assets:A 1 USD` against `Assets:B -1 EUR`, no price): each
currency must balance on its own unless a price or cost converts it. The
only difference is the report. beancount gives one error listing every
residual (`Transaction does not balance: (1 USD, -1 EUR)`), and rustledger
gives one `E3001` per unbalanced currency, on the same line.

### 2. Python Plugin Loading

Rustledger does not execute Python plugins. Files using `plugin "some_python_plugin"` will:

- Parse successfully
- Report error E8001 "Plugin not found" for unknown plugins
- This matches Python beancount's behavior of failing on missing plugins

Rustledger has 33 native plugins. These 30 match Python beancount behavior:

- `auto_accounts`, `auto_tag`, `box_accrual`, `gain_loss`
- `long_short`, `check_average_cost`, `check_closing`, `check_commodity`
- `check_drained`, `close_tree`, `coherent_cost`, `commodity_attr`
- `currency_accounts`, `effective_date`, `forecast`, `generate_base_ccy_prices`
- `implicit_prices`, `leafonly`, `noduplicates`, `nounused`
- `onecommodity`, `pedantic`, `rename_accounts`, `rx_txn_plugin`
- `sellgains`, `split_expenses`, `unique_prices`, `unrealized`
- `valuation`, `zerosum`

`check_option_expiry` and `check_option_assignment` match `beancount_options.check_option_expiry` and `beancount_options.check_option_assignment` from [beancount-options](https://github.com/rustledger/beancount-options), the Python package that holds the counterparts of rustledger's option plugins. `check_option_assignment` differs on amounts past the supported decimal range (native reports the assignment as not checked) and on a config string (a warning natively, an error in beancount). Until beancount-options mirrors the fix for issue #2746 ([rustledger/beancount-options#6](https://github.com/rustledger/beancount-options/issues/6)), it also differs on an assignment entry that trades a second option of the same root and right: natively that trade's cash is not read as a commission, so the exact figure is required.

`long_short` deliberately diverges from its Python counterpart (`beancount_reds_plugins.capital_gains_classifier.long_short` 0.4.0, and `beancount_ln_plugins.ln.long_short`): closing a written option or any short position is always short-term whatever its holding period (US IRC 1234(b), and 1233(a) for short sales), where the Python plugin books it by holding period like a sale of a long lot, and a cover's gain carries the posting's sign. `rledger report capgains` already applied the short rule; the plugin now matches it (issue #2733).

A native plugin is named by exactly one of: its bare name (`zerosum`),
beancount's module path for it (`beancount.plugins.zerosum`), or the exact
module path of the third-party plugin it replaces
(`beancount_reds_plugins.zerosum.zerosum`; the list is
`rustledger_plugin::THIRD_PARTY_MODULES`). Any other module path is not
native, so a misspelled one (`beancount.plugin.unrealized`) is not found, as
beancount does not find it either.

Additionally, `document_discovery` auto-discovers documents from `option "documents"` directories.

**Workaround**: Use rustledger's native plugins where available, or remove unsupported plugin directives.

### 3. Push/Pop Meta and Tag Validation

Both engines report the same four mistakes: a `poptag` or `popmeta` of
something never pushed (`P0020`, `P0022`), and a `pushtag` or `pushmeta`
never popped (`P0021`, `P0023`). The difference is where an unpopped push is
reported: beancount reports it at the end of the file (`<load>:0`),
rustledger on the `pushtag` or `pushmeta` line. See the `grammar-*` rows of
[Upstream Check Coverage](upstream-checks.md).

Which pushes and pops take effect is the same in both, around syntax errors
too: one on a line beancount's grammar rejects changes nothing, and one its
error recovery reads in the middle of a broken line (`  poptag #trip` in a
transaction's body, `option "a" "b"pushtag #t`) takes effect. rustledger
reads both from its model of beancount's grammar (the error oracle).

### 4. Deprecated and Unknown Options

Both engines report an unknown option name (`E7001`, beancount's `Invalid
option`), an option that may not be set (`E7005`), and each of beancount's
three deprecated options (`E7004`: `inferred_tolerance_multiplier`,
`allow_pipe_separator`, `allow_deprecated_none_for_tags_and_links`), with an
invalid value for a known option reported as `E7002` or `E7008`. rustledger
reports them when it loads the file, on the option's line, where beancount's
parser reports them.

### 5. BQL Display Precision

Python's bean-query uses a "display context" that infers typical decimal precision for each currency based on the amounts seen in a file. When most amounts are integers, Python truncates decimal display:

```
# File contains: 111.11 USD
Python bean-query shows: 111 USD
Rustledger shows:        111.11 USD
```

This is a display-only difference - actual values are identical. Rustledger preserves the original precision, which is technically more accurate.

The per-currency precision the display context infers also differs in one
input: an amount in a `custom` directive (Fava's `custom "budget" ... 400.00
USD`) does not inform it here, where beancount's parser counts it. The scale
a budget line is written with is a choice about the declaration, not about
the amounts the ledger holds, and a budget report's figures are pro-rated
(see `DisplayContext::from_directives`).

### 6. Balance Tolerance Grammar

Beancount's tolerance grammar is `NUMBER ~ NUMBER CURRENCY`: one currency,
trailing, and it rejects any currency written before the `~`. Rustledger
follows it exactly (#2802): every form beancount refuses is diagnosed here
too.

| form | beancount 3.2.3 | rustledger |
|---|---|---|
| `1.00 ~ 0.01 USD` | ok | ok |
| `0.25 + 0.75 ~ 0.01 USD` | ok | ok |
| `1.00 ~ 0.005 + 0.005 USD` | ok | ok |
| `1.00 USD ~ 0.01 USD` | syntax error | **diagnosed (kept)** |
| `0.25 + 0.75 USD ~ 0.01 USD` | syntax error | **diagnosed (kept)** |
| `1.00 USD ~ 0.01 EUR` | syntax error | **diagnosed** |
| `1.00 ~ 0.001 0.02 USD` | syntax error | **diagnosed** |
| `1.00 ~ 0.01 ~ 0.02 USD` | syntax error | **diagnosed** |
| `1.00 USD ~ 0.01` | syntax error | **diagnosed (kept)** |
| `1.00 USD ~` | syntax error | **diagnosed** |

**Once laxer, now aligned.** `1.00 USD ~ 0.01 USD` and `1.00 USD ~ 0.01` used
to be accepted on purpose, because each has one reading. Nothing about
correctness needs that leniency, and a file that loads here and not in
beancount breaks for anyone who takes it back, so they are now syntax errors
here as well. The error does not drop the directive: the assertion still
loads with its one reading, so the file fails with one error rather than a
cascade (rows marked *kept*).

**Diagnosed for a reason.** The mismatched forms keep their specific
messages. A tolerance denominated in a currency the amount does not use
asserts something the model has no field for, a second juxtaposed number has
no reading at all, and a second `~` is reported as a second tolerance, not as
juxtaposed numbers. All of these used to be accepted, read in part, and the
remainder discarded without a word, and `rledger format` then wrote that loss
back to the file.

Pinned by `balance_tolerance_accepts_one_reading_and_diagnoses_none`, whose
table records what beancount does for each row (issues #2193, #2802).

### 7. Cross-File Booking Order

Directives sharing a date and type keep the order they were parsed in. Within
one file that matches Python's `(date, type_priority, lineno)`. Across
`include`s it does not, and the difference shows up in reported gains.

Python compares `lineno` values taken from different files, so a directive on
line 1 of a file included second sorts ahead of one on line 5 of a file
included first. Rustledger keeps include order: everything from the first
included file, in its own order, then the second.

Two same-date lots therefore enter the inventory in different orders, and a
FIFO sale whose lot-date comparison ties falls through to that order:

```beancount
; first.beancount, included FIRST, buy on line 5
2024-06-01 * "buy-at-10"
  Assets:S      1 HOOL {10.00 USD}
  Assets:Cash            -10.00 USD

; second.beancount, included SECOND, buy on line 1
2024-06-01 * "buy-at-20"
  Assets:S      1 HOOL {20.00 USD}
  Assets:Cash            -20.00 USD
```

Selling one unit at 30.00:

| | lot consumed | `Income:Gains` |
|---|---|---|
| beancount 3.2.3 | 20.00 | -10.00 USD |
| rustledger | 10.00 | -20.00 USD |

Swapping the two `include` lines pins each rule down: beancount is invariant
and reports -10.00 either way; rustledger tracks include order and reports
-20.00 in one arrangement, -10.00 in the other. Neither errors nor warns.

This one is deliberate. Ordering two directives by comparing a line number from
one file against a line number from a different file is not a fact about the
ledger -- adding a comment to one file silently changes which lot a sale in
another file consumes. Include order at least reflects how the author assembled
the ledger. Beancount's rule is not purely line-number driven either:
directives sharing a line number across files fall back to include order
through its own stable sort.

Ledgers that need a specific lot should name it (`{10.00 USD, 2024-06-01}`, or
a label) rather than relying on either tiebreak.

Fixture: `tests/fixtures/cross-file-order/`. Pinned by
`cross_file_same_date_directives_keep_include_order` (issue #2149).

### 8. Same-Date Directive Ordering in `#entries`

beancount sorts entries by `(date, type_priority, lineno)`, and its priorities
put Transaction, Pad, Note, Price, Event, Query, Commodity and Custom in ONE
bucket, tie-broken by line number. We do too, except for `pad`, which keeps a
priority of its own between `balance` and that bucket. `event` and `custom`
joined the transaction priority in issue #2576, and `commodity`, `note`,
`query` and `price` in issue #2629: before, a same-date `commodity` came out
ahead of the date's balances, and a `note`, `query` or `price` after every
transaction of its date, whatever line it was written on.

Visible when a `pad` shares its date with a `note`, `price` or `close`:

```text
bean-query   balance pad transaction note price close
rustledger   balance pad note price close transaction
```

Cosmetic: notes, prices and closes carry no postings, so no balance moves. The
balance-affecting case -- a pad sharing its date with an unrelated transaction
-- agrees, and a synthesized padding transaction sits at the end of its date
group in both tools rather than displacing entries ahead of it.

This is the same type-grouping-versus-`lineno` difference as issue #2149,
which also covers the cross-file half described in section 7. Pad placement
specifically is pinned by `merge_padding_into_sorted` and its tests (issue #2188).

### 9. Shorthand Command Column Names

`BALANCES` and `JOURNAL` name their columns differently:

| query | bean-query | rustledger |
|---|---|---|
| `BALANCES` | `account, SUM((position))` | `account, balance` |
| `JOURNAL` | `date, flag, MAXWIDTH(payee, 48), MAXWIDTH(narration, 80), ...` | `date, flag, payee, narration, ...` |
| `JOURNAL ... AT COST` | `..., cost(position), cost(balance)` | `..., position, balance` |

The rows agree in every case; only the labels differ.

bean-query's names are not chosen. `transform_journal` builds the query by
parsing a SQL string template whose targets carry no `AS` aliases, so the names
fall through to the generic "render the expression as its name" path --
`MAXWIDTH(payee, 48)` is a display-truncation call leaking into a column name,
and `SUM((position))` carries the doubled parens of its desugared expression.
Ours are what the template meant.

Keeping ours on purpose: matching would mean printing an implementation detail
of bean-query's query compiler as a user-facing column name. Recorded in
`KNOWN_HEADER_DIVERGENCES` in `scripts/compat-bql-test.py`, scoped to headers
so a data regression on the same query is still caught (issue #2221).

Contrast `PIVOT BY`, whose column names bean-query sets in its evaluator and
exposes through its API -- those are part of the result's structure and we do
match them (issue #2217).

### 10. Multi-Currency Inventory Rendering

`SELECT account, SUM(position) GROUP BY account` over a multi-currency result:

```text
bean-query   Assets:CORP," 100 CORP { 1 USD},        "
             Assets:Cash,"                  ,-100 USD"

rustledger   Assets:CORP,100 CORP { 1 USD}
             Assets:Cash,-100 USD
```

bean-query renders one field holding a slot per currency seen anywhere in the
result, empty slots padded so currencies line up vertically. That is its
`InventoryRenderer` doing table layout -- its API returns a plain `Inventory`
(`(100 CORP {1 USD})`), with no slots and no padding, which is what we emit.

The values agree. Reproducing the slots would mean carrying a column-alignment
artifact into a machine-readable format, where the padding has nothing to align
(issue #2222).

### 11. PIVOT BY, ORDER BY and LIMIT

`ORDER BY` and `LIMIT` apply to the PIVOTED rows here; bean-query applies them
to the rows going IN to the pivot, and its pivot then re-sorts by the key.

```text
... GROUP BY account, year ORDER BY account DESC PIVOT BY account, year LIMIT 2

bean-query   Equity:O                  <- one row; DESC not visible
rustledger   Equity:O, Assets:B        <- two rows, in the requested order
```

Two consequences of bean-query's order: an explicit `ORDER BY` never reaches
the output, and `LIMIT` can change the result's SHAPE — limiting the rows going
in can leave a pivot value unrepresented, so a column disappears. `LIMIT 2` on
the query above with no `ORDER BY` drops the 2025 column entirely.

These are one decision, not two. bean-query's `ORDER BY` loss is an artifact
rather than a policy: `EvalPivot.__call__` sorts rows by the key column
immediately before `itertools.groupby`, which only groups ADJACENT equal keys,
so the sort is a precondition of grouping and discards the requested order as a
side effect. Nothing upstream tests `PIVOT BY` with either clause. Its `LIMIT`
behavior is coherent under its own model — pivot as a display reshape over a
finished query — but that model is what discards `ORDER BY`. Once the requested
order is honored on the pivoted rows, `LIMIT` has to count those same rows:
ordering one row set and limiting a different one would be incoherent.

So matching bean-query here is a package deal that includes silently ignoring
an explicit clause. Pinned by
`crates/rustledger-query/tests/pivot_pipeline_order_test.rs` (issue #2219).

The other axes match bean-query (issue #2440). The COLUMNS are the spread
values sorted by value, whatever the `ORDER BY`, as bean-query's
`sorted(keys)` and DuckDB's `PIVOT` lay them out; they used to follow the
order values first appeared in the sorted rows, so with no `ORDER BY` on the
spread column the layout was ledger order and one new transaction could
reorder it. With no `ORDER BY`, the ROWS are the row keys sorted, as
bean-query's are. One deliberate difference: a NULL spread value is a column
of its own, sorted first as `ORDER BY` sorts NULL, where bean-query fails with
`TypeError: '<' not supported between instances of 'str' and 'NoneType'`.
Pinned by `crates/rustledger-query/tests/pivot_axis_order.rs`.

### 12. SUM Over a Boolean

`sum(number > 0)` counts the rows where the comparison is true. Python sums
booleans as integers, so bean-query computes the same number -- but prints it
as `TRUE`:

```
$ bean-query -f csv f.bean "SELECT sum(number > 0) FROM #postings"
TRUE

$ rledger query -f csv f.bean "SELECT sum(number > 0) FROM #postings"
2
```

The values agree; only the rendering differs. bean-query types the result
column from its argument, so the integer it computed is formatted through the
boolean formatter. Through its API the number is visible:

```python
conn.execute("SELECT sum(number > 0) FROM #postings").fetchall()
# [(2,)]
```

We print the value. Reproducing `TRUE` would mean reproducing a display bug,
and `2` is what a user asking "how many postings are positive" means.

`count(number > 0)` answers a different question -- it counts non-NULL
comparisons, so on the same data it is 4, in both tools.

Pinned by `crates/rustledger-query/tests/sum_over_booleans_test.rs` (issue
#2214).

### 13. Comparisons Against a Missing Value

A comparison with a NULL operand is NULL, in both tools. On a posting whose
transaction has no payee, `payee != ''`, `payee ~ 'x'` and `payee IN ('a')` are
each NULL rather than a boolean, so `count(payee != '')` is 0 and not the row
count.

This is agreement, not divergence, and is listed here because it is easy to
assume the opposite: `WHERE payee != ''` still filters those rows out, since
NULL is falsy. Only projecting or counting a comparison shows the difference.

`NOT (NULL)` is `TRUE` -- Python's rule, which beanquery follows, rather than
SQL three-valued logic. An empty collection is not NULL: `'food' IN tags` on an
untagged posting is `FALSE`, again in both tools.

Pinned by `crates/rustledger-query/tests/null_comparison_test.rs` (issue
#2213).

### 14. Adding to One Side of a Long-and-Short Holding

When an account holds a commodity both long and short, a posting whose cost
names a lot of its own sign adds a new lot on that side, dated the transaction
date:

```beancount
2020-01-01 * "a short at 101, a long at 102"
  Assets:Stock  -2 X {101 USD}
  Assets:Stock   5 X {102 USD}
  Assets:Cash  -308 USD

2020-01-05 * "buy 3 more at 102"
  Assets:Stock   3 X {102 USD}
  Assets:Cash  -306 USD
```

| | holdings after the buy |
|---|---|
| rustledger | `-2 X {101, 2020-01-01}`, `5 X {102, 2020-01-01}`, `3 X {102, 2020-01-05}` |
| Python beancount | `-2 X {101, 2020-01-01}`, `8 X {102, 2020-01-01}` |

Python's lot matching ignores sign. The account holds a short, so it treats
the buy as a reduction, matches the long 102 lot, and "reduces" that lot by a
positive amount, which grows it: the three units take the 2020-01-01
acquisition date. It also rejects the same posting, with `Not enough lots to
reduce`, when the quantity is larger than that lot. rustledger keeps the
purchase's own date, and accepts it whatever its size. Units and cost basis
agree.

Both reject a cost that matches no lot on either side (`-5 X {101 USD}` while
holding only `10 X {100 USD}`), so a mistyped cost still fails, and so does a
posting that names only a lot date or label.

Under AVERAGE booking, which Python beancount does not implement, the cost on
a reduction (a sale or a cover) is a claim about the pool it reduces, so a
cost that pool accepts as its average reduces the pool even when a lot on the
posting's own side costs the same (ADR 0007, issue #2958).

Pinned by `crates/rustledger-loader/tests/mixed_sign_holdings_test.rs` and the
core test `a_cost_matching_only_its_own_side_is_an_augmentation` (issue
#2384).

### 15. ORDER BY on Positions

`ORDER BY` sorts amounts by currency, then number, exactly as bean-query does
(beancount's `amount.sortkey`). Positions sort by beancount's
`Position.sortkey`: units currency rank, then cost number, cost currency and
units number. The rank puts a fixed list first, in order (`USD`, `EUR`, `JPY`,
`CAD`, `GBP`, `AUD`, `NZD`, `CHF`), so an operating currency sorts before the
commodities held against it. It differs in how it ranks every OTHER currency:

| | `ORDER BY position` on `2 GLD {130 USD}`, `2 VHT {40 USD}`, `1 GLD {10 USD}` |
|---|---|
| rustledger | `1 GLD {10}`, `2 GLD {130}`, `2 VHT {40}` |
| bean-query | `1 GLD {10}`, `2 VHT {40}`, `2 GLD {130}` |

beancount ranks an unlisted currency by the LENGTH of its name, although its
comment says "all the rest in alphabetical order". So all unlisted currencies
of one length tie, and their lots interleave by cost, the fault a currency key
exists to prevent; longer names also sort after shorter ones (`HOOL` before
`BRICKHOME`). rustledger ranks unlisted currencies alphabetically. Over the
repository's test ledgers, inventory `ORDER BY` agrees with bean-query on 143
of 148, and the five that differ are exactly this.

Inventories sort as beancount's `Inventory.__lt__` does, by their positions
sorted, compared in turn, with this position order. A position of zero units,
which rustledger keeps for a cost-less holding that nets to zero, holds nothing
and is left out, as beancount has none. Pinned by
`crates/rustledger-query/tests/order_by_amounts.rs` (issue #2445).

`MIN` and `MAX` over amounts, positions and inventories use this same order:
`MIN` returns the first value `ORDER BY` gives ascending, `MAX` the first it
gives descending. The order has ties between values that are not equal (two
lots that differ only in date or label, as in beancount's `Position.sortkey`);
those keep input order, and `MIN` and `MAX` both return the first of them.
bean-query's `MIN` does too; its `MAX` uses the tuple fallback described
below, which compares the lot dates and picks the later lot. `MIN` agrees with
bean-query, except over positions whose currencies the rank above orders
differently: `min(position)` over `2 X {20 USD}` and `1 Y {5 USD}` is
`2 X {20 USD}` here and `1 Y {5 USD}` in bean-query, as with `ORDER BY`. `MAX`
differs where values span currencies, deliberately:
bean-query's `MAX` keeps a value when `value > current`, and beancount's
`Amount` and `Position` define only `<`, so `>` falls back to plain tuple
comparison, number first.

| | over `Assets:A` holding `5 EUR` and `3 USD` |
|---|---|
| `SELECT units(position) AS u ORDER BY u` (both) | `5 EUR`, `3 USD` |
| rustledger `min(units(position)), max(units(position))` | `5 EUR`, `3 USD` |
| bean-query `min(units(position)), max(units(position))` | `5 EUR`, `5 EUR` |

bean-query's `MAX` names as largest the value its own `ORDER BY` sorts first.
Under beancount's comparisons `5 EUR < 3 USD` and `5 EUR > 3 USD` are both
true, so its `MAX` follows no order at all. Within one currency the two agree.
Across currencies neither rule measures size: rustledger's `MAX` of `-30 USD`
and `10 EUR` is `-30 USD`, the last value in currency order. Pinned by
`crates/rustledger-query/tests/min_max_amounts_test.rs` (issue #2447).

### 16. PRINT Output Layout

`PRINT` writes each entry the way `rledger format` writes it, so the layout
comes from rustledger's formatter, not beancount's printer. This table lists
layout differences only. The loader differences elsewhere on this page show
up in `PRINT` as well:

| | rustledger | bean-query |
|---|---|---|
| `open` | `2024-01-01 open Assets:Cash USD` | account padded to a fixed column, then `USD` |
| `price` | `2024-01-03 price X 110 USD` | number right-aligned at a fixed column |
| `balance` | `2024-01-04 balance Assets:Cash -300 USD` | number right-aligned at a fixed column |
| failing `balance` | the assertion only | adds `; Diff: <amount>` |
| postings | aligned within each entry | aligned within each entry |
| `render_commas` | no separators | separators |
| comments inside a transaction | kept | dropped |
| empty payee or narration | `""` kept | omitted |
| metadata | keys sorted | source order |
| newline in a string | `\n` escape | raw newline |

The fixed columns are beancount's printer layout. rustledger keeps one
canonical form for every directive it writes as text (`rledger format`,
`rledger add`, `rledger extract`, the component's `format.entry`), so
anything `PRINT` prints is already formatted. Metadata is sorted because
rustledger stores it unordered, so source order is not available. One
difference from `rledger format` remains: `rledger format` aligns postings
across a whole file, and `PRINT`, like bean-query, aligns each entry on its
own. `PRINT` writes no thousands separators, as plain `rledger format` writes
none; `rledger format --ledger` adds the ones a ledger's `render_commas`
declares.

Over the 742 files of the downloaded compatibility corpus, 342 of the 615
that both tools print (bean-query fails on 45 more, and rustledger declines
82 that did not parse or book, #1908) come out identical, or identical but
for spacing. The rest differ by the rows above, or by the loader differences
listed elsewhere on this page (decimal precision, booking, plugins), which
`SELECT` shows as well. Pinned by
`crates/rustledger-query/tests/print_entry_stream.rs` (issue #2426).

### 17. Cost Currencies Beancount Refuses to Categorize

Both engines report a posting whose cost and price currencies are both written
and differ (`2 HOOL {11.00 EUR} @ 14.50 USD`: `Cost and price currencies must
match`), a purchase and a sale alike, at parse time. What follows differs for
a sale: beancount books it, and rledger does not, whether it reduces a lot,
opens a short or sells under NONE. The price says what the units fetched in one
currency and the lot what they cost in another, so with no exchange rate the
sale has no computable gain, and booking it put a gain in two currencies
(#2571). rledger reports that it did not book the sale (`sale from ... not
booked`), since a later balance assertion then sees the unsold units.

Both engines give a cost spec written without a currency (`{}`) the currency
of beancount's `categorize_by_currency`, so `-1 HOOL {}` beside
`Assets:Cash 13.00 USD` matches no EUR lot (issue #2571). Two more cases
differ:

| Ledger | rustledger | Python beancount |
|---|---|---|
| A `{}` sale whose only other postings are auto-postings, from an account holding lots in two cost currencies | sells by the account's booking method (FIFO: the oldest lot) | `Failed to categorize posting` |
| A `{}` sale of X whose only other group is X itself (`10 X` moved in beside `-4 X {}`) | reads the cost currency from the account's lots, and sells | takes X as the cost currency, and `No position matches` |

In the unresolved `{}` sale nothing names a currency: the account's method
names the lot, as for any `{}` sale, and the auto-postings absorb whatever it
cost. Beside a posting that does name one, rustledger refuses the sale too.
And no lot of X is held at a cost in X, so the commodity's own postings say
nothing about which lot a sale takes (a purchase there keeps beancount's cost
in X). Each answer is well defined and is what rustledger booked before #2571,
so it is kept; whether to refuse them as beancount does is an open decision.

One more, older than #2571 and outside it: a cost spec with no currency on
a posting that does not reduce a lot (a purchase, a sale under NONE, or one
opening a short), where no step of beancount's rule resolves the currency,
still takes the currency rustledger infers from the other postings, where
beancount refuses (`Failed to categorize posting`). No gain lands in two
currencies there.

Pinned by `test_parse_reports_a_cost_and_price_currency_mismatch`
(`crates/rustledger-parser/tests/stray_char_matrix.rs`) and by
`crates/rustledger-booking/tests/cost_currency_2571.rs`
(`an_unresolved_empty_cost_sells_by_the_accounts_method`,
`the_commoditys_own_postings_do_not_name_its_cost_currency`).

### 18. Total Prices and Total Costs That Do Not Divide Evenly

rustledger weighs a total price (`@@`) at the total as written. Beancount
divides it into a per-unit price, rounded to 28 significant digits, and
multiplies that back when it checks the balance. When the total does not
divide evenly by the units, beancount is left with a tiny residual:

```beancount
2024-01-02 * "buy"
  Assets:Stock  3 HOOL @@ 1000 USD
  Assets:Bank  -1000 USD
```

The `@@` posting weighs `999.9999999999999999999999999 USD` in beancount, so
with whole-number amounts (a zero tolerance) bean-check reports `Transaction
does not balance: (-0.0000000000000000000000001 USD)`. rustledger weighs it
at `1000 USD` and the transaction balances, as written. With a non-zero
tolerance (`1000.00 USD`) both accept it.

This is deliberate: the residual comes only from rounding the division, and
refusing a transaction balanced to the cent would be wrong. A total that is
really off (`-999.99 USD` here) is still refused. The BQL `weight` column
uses the same written total (#2031). Pinned by
`crates/rustledger-loader/tests/total_price_face_value_test.rs` (issue #2831).

The same holds for a lot bought at a total or compound cost
(<span v-pre>`{{1525.49 USD}}`</span>, `{286.04 # 2.75 USD}`) and later sold whole: rustledger
weighs the sale at the lot's exact total, beancount at its per-unit cost
(rounded to 28 significant digits) times the units, and the balance is
checked exactly.
Two consequences:

- A sale balanced to the edge of its tolerance balances in both. Its exact
  residual is compared, never one inflated by the rounded per-unit cost (a
  whole sale of `19.25 VTI {94.94 # 3.83 USD}` beside another lot, residual
  exactly `-0.005` against a tolerance of `0.005`, was reported unbalanced
  here).
- An elided gain that falls exactly on a half-cent can differ by one cent.
  `17.125 ACME {286.04 # 2.75 USD}` sold whole at `80.23` against `1373.94`
  cash leaves exactly `3527.245`, which rounds half-even to `3527.24 USD`
  here; beancount's rounded per-unit cost makes it
  `3527.245000000000000000000001`, which it books as `3527.25 USD`. Only a
  gain the rounding residue pushes across a half-cent differs, and the
  semantic differential counts such a ledger as this deviation.

Pinned by `crates/rustledger-loader/tests/exact_lot_total_test.rs`.

### 19. Amount Alignment With Wide Characters

`rledger format` aligns amounts by display width: the number of cells an
account name takes in a monospaced editor. East Asian Wide and Fullwidth
characters take two cells, combining marks none, and ambiguous-width
characters one (as most terminals render them). Emoji take the width
`unicode-width` gives them (two cells for emoji-presentation characters).

bean-format 3.2.3 handles such accounts in one of two ways, neither of which
lines the amounts up:

- **It leaves the line as written.** Its alignment regex,
  `[\p{Lu}][\p{L}\p{Nd}\-]*(?::[\p{Lu}\p{Nd}][\p{L}\p{Nd}\-]*)+` followed by
  whitespace, needs each component after the root to start with an uppercase
  letter or a digit, and every character to be a letter, a digit or a hyphen.
  So a posting to `Expenses:생활` or `Expenses:食品` (a component starting with
  a letter that has no case) does not match, and neither does an account with
  an emoji (`Assets:CORP✨`) or a combining mark anywhere in it (`Expenses:Cafe`
  followed by U+0301 COMBINING ACUTE ACCENT, a decomposed `é`). bean-format
  keeps whatever spacing such a line has, while still aligning every
  matching line, in that transaction and elsewhere in the file, to its one
  file-wide column. (A precomposed `Expenses:Café`, with U+00E9, matches;
  `é` takes one cell, so both tools align it the same way.)
- **It pads by code points.** When the account does match but contains a
  wide character (`Expenses:X생활`, fullwidth `Expenses:Ｆｏｏｄ`), the line is
  padded with Python's `len()`, so the wide character puts the amount further
  right on screen. Emoji and combining marks never reach this case; they
  always leave the line as written:

```beancount
2021-01-02 * "x"
  Expenses:X생활   12345 KRW
  Assets:Bank   -12345 KRW
```

That is bean-format's output: `Expenses:X생활` and `Assets:Bank` get the
same padding, so the Korean amount starts two cells to the right. rustledger
writes both kinds of line with the amounts ending in the same column on
screen.

This is deliberate: lining amounts up on screen is what alignment is for.
Only files with wide or combining characters in an account name or posting
flag are affected; for ASCII-only text, rledger's amount alignment is
unchanged by this. (It still differs from bean-format's in other ways:
bean-format also aligns dated `balance` and `price` lines, which widen the
posting column, and leaves other spacing as written, such as the gaps inside
`2021-01-01   open  Assets:Bank   USD`.) Pinned by
`crates/rustledger-parser/tests/format_display_width.rs` (issue #2852).

### 20. AVERAGE Booking and Cost Merging

Beancount 3.2.3 parses both but implements neither. A reduction from an
account booked `AVERAGE` fails with `AVERAGE method is not supported`, and a
cost spec holding `*` fails with `Cost merging is not supported yet`.
rustledger implements both: an `AVERAGE` account sells from the pool of its
lots at their average cost, and `{*}` reduces that pool from an account
booked any other way (ADR 0007,
`docs/reference/adr/0007-average-booking-realization.md`).

| Ledger | rustledger | Python beancount |
|---|---|---|
| A sale from an `AVERAGE` account holding two lots | sells at the pool's average cost | `AVERAGE method is not supported` |
| `-1 HOOL {*}` from an account holding two lots | sells from the merged pool | `Cost merging is not supported yet` |

This is deliberate: both are documented beancount syntax with well-defined
semantics, and a ledger that uses them cannot load in beancount at all, so
nothing that loads there changes here. A second `*` (`{*, *}`) is refused
in both (`Duplicate merge-cost spec` there, `duplicate merge marker` here).
Pinned by the `booking-average` and
`grammar-cost-merge` cases in `crates/rustledger/tests/fixtures/upstream-checks/`
(see [Upstream Check Coverage](upstream-checks.md)).

### 21. Plugins Declared in Included Files

Beancount 3.2.3 runs the plugins the top-level file declares and ignores a
`plugin` line in an included file: such a file's `auto_accounts` or
`implicit_prices` does nothing when the file is included. rustledger runs an
included file's plugins too, so a sub-ledger that declares the plugins it
needs still works when it is included, and runs each distinct plugin (its
name and config) once, from the first file that declares it, so a plugin
declared in the main file and again in an include does not add its entries
twice.

| Ledger | rustledger | Python beancount |
|---|---|---|
| `included.beancount` declares `plugin "beancount.plugins.implicit_prices"` | prices are added | no prices |
| Both files declare `implicit_prices` | it runs once | it runs once (the main file's) |

This is deliberate: a file that is checked on its own and also included
should mean the same thing both ways. Pinned by the rustdoc and tests of
`rustledger_loader::plugins_in_run_order` (issue #3042). The semantic
differential (`scripts/compat-semantic-parity.py`) counts a ledger with a
plugin only an included file declares as this deviation.

### 22. Posting Order in a Multi-Currency Transaction

Beancount's booking regroups a transaction's postings by the currency each
weighs in (its cost currency, else its price currency, else its own),
groups in the order they first appear; rustledger keeps the postings in the
order they were written. Amounts, costs and balances are the same; only the
order `print`, `#postings` and the journal show differs.

```beancount
2018-03-26 *
  Expenses:Travel:Airfare   30.00 GBP
  Expenses:Travel:Airfare    9000 AVIOS
  Assets:Rewards            -9000 AVIOS
  Liabilities:Airline      -30.00 GBP
```

| | posting order after loading |
|---|---|
| beancount 3.2.3 | `30.00 GBP`, `-30.00 GBP`, `9000 AVIOS`, `-9000 AVIOS` |
| rustledger | as written |

This is deliberate: the written order is the author's, and regrouping it is
an artifact of how beancount's booking walks currency groups. The semantic
differential (`scripts/compat-semantic-parity.py`) counts a ledger whose
only difference is this regrouping as this deviation.

## Parse-Error Differences

rledger reports beancount 3.2.3's syntax errors on the same lines and in the
same number, as measured by `scripts/compat-parse-error-parity.py`. The
parser computes them from a reference model of beancount's parser: a
clean-room LALR grammar and lexer specification from
[pta-standards](https://github.com/rustledger/pta-standards)
(`formats/beancount/v3/grammar/`, MIT), replayed with bison's error recovery
(`crates/rustledger-parser/src/cst/oracle/`). Where rledger deliberately
reports differently, the difference is one named overlay in
`cst/oracle/beancount/overlays.rs`, documented below. The parity harness
normalizes the same differences.

### P1. A BOM at the Start of the File

A UTF-8 byte-order mark at byte 0 is stripped, and the file parses as if it
were not there. beancount reads it as the start of an invalid token and
reports `Invalid token` on line 1. Overlay `byte-0-bom`. A BOM anywhere else
is reported (`P0026`), a second one right after the first included: only the
first is stripped, and line 1 is then read as a line starting with a BOM is
anywhere else (`<BOM><BOM>; x` is an error there, not a comment), with the
same one `P0026` (`<BOM><BOM>*x` names the BOM, not the `x`).

### P2. An Error at the End of a Line

A syntax error found at the end of a line (`option "title"` with no value)
is reported on that line. beancount reports it on the next line, because
bison takes the line from its lexer, which has already read the `\n`. Overlay
`eol-error-on-failing-line` (issue #2993). An error at the end of the file is
on the statement's line on both.

### P4. A Tag Line After the First Posting

A line of tags or links after a transaction's first posting is reported on
that line. beancount's builder reports it on the transaction's first line.
Overlay `tags-after-first-posting` (issue #2575).

### P5. An Indented Comment After a Gap

A line of blanks and a `;` comment after a blank line, a column-0 comment, a
line beancount's lexer skips, or the top of the file (other such lines
between) is a comment. beancount reports `syntax error, unexpected INDENT`
there, since its grammar takes an indented line only inside an entry, and its
error recovery then stays quiet for a few tokens. After a directive that
takes no indented lines (`option`, `pushtag`, ...) both report it.
`rledger format` keeps such a comment's indent wherever it stands, as
bean-format does: moved to column 0 it would be an ordinary comment to
beancount too, and the error beancount reports there would be gone. Overlay
`indented-comment-after-gap`.

### P6. A BOM on an Orphan Indented Line

On an indented line that no entry continues, beancount reports the indent and
then each invalid token on the line. Where the line's invalid token holds a
BOM, rledger's BOM diagnostic (`P0026`) names it and stands for both, so the
line has one error where beancount has two. Overlay `bom-orphan-line`.

### P7. An Entry Before an Unreadable Line

beancount drops an entry whose next column-0 line starts with an invalid
token (its parser is still waiting for the entry's indented lines when the
token arrives), and with it the errors its builder would report (too many
strings, an invalid booking method). rledger keeps the entry and those
errors. Overlay `kept-entries`.

### P8. Cost Merging

rledger supports cost merging (`{*}`, see section 20 above). beancount's
builder refuses it (`Cost merging is not supported yet`). It is no syntax
error to either. Overlay `cost-merge`.

### P9. An Expression That Cannot Be Evaluated

An arithmetic expression that divides by zero or overflows is reported where
it is (`invalid arithmetic expression`). beancount's C parser crashes on some
of these and, on a division by zero, replaces the next token with a lexer
error, so its errors there depend on what follows. This is a beancount bug
rledger does not copy (Python compatibility policy: fixable locally). An
expression holding a number beyond 28 digits is reported at that number, as
P10 below. Overlay `divide-by-zero`.

### P10. Numbers Beyond 28 Digits

A number with more significant digits than rledger's decimal type holds
(about 28) is an error (`invalid number in amount (likely exceeds 28-digit
Decimal precision)`), where beancount's arbitrary-precision decimals accept
it. It is reported at the number wherever the number stands: an amount, an
`@` or `@@` price, a cost spec, a `price` or `balance` directive and its
tolerance, a metadata, `custom` or `pushmeta` value (the message names the
place: `in cost`, `in metadata value`, ...), alone or in an expression. Its
value is not loaded: a cost with such a number is unknown, a `price` or
`balance` directive whose amount holds it is dropped, a balance keeps no
tolerance, a metadata value has none. On a line beancount reports an error
on, or skips while recovering from one, its verdict on the line stands
instead. See "Decimal Precision" in the project's `AGENTS.md`. Overlay
`decimal-precision`.

### P11. A BOM in an Account

beancount's lexer reads a word holding a BOM, with a `:` in it, as an
account, so its parser reports nothing there; its `Invalid account name` for
it is a load-time error in rledger's terms. rledger reports the mid-file BOM
(`P0026`) instead, once per line however many BOMs or accounts the line
holds, and no other syntax error on that line. Overlay `bom-in-account`.

### P12. A Repeated Metadata Key With the Same Value

A metadata key written twice on a transaction or on one of its postings is
reported on every repeat (`duplicate metadata field on entry`, `duplicate
posting metadata field`), and the first value stands. beancount reports a
repeat too, except one whose value is the same as the key's first value when
that value is `TRUE` or `FALSE`, an empty or one-character string, an
account, a tag, or empty (`kk:`): `kk: "x"` twice is silent there, while
`kk: "ab"`, `kk: USD`, `kk: 1`, a date or an amount twice is reported. Since
beancount compares each repeat with the first value, `kk: "a"`, `kk: "b"`,
`kk: "a"` is one error there and two here. The exception follows from how
beancount represents those values, not from a rule, so rledger does not copy
it (Python compatibility policy: fixable locally; issue #2897). No overlay:
the repeat is a check of beancount's builder, which the error oracle leaves
to rledger. Any other directive takes a repeated key's last value with no
error, in both.

### P13. A Capital Letter at the End of the Input

beancount's lexer reads a lone capital letter (its `CAPITAL` token) only
before a space, a tab or a `\n`, so one that is the last byte of an input
with no final newline is an invalid token there: `…\n0861-02-13T` and
`…open Assets:C A` give `Invalid token: 'T'` and `'A'`. With a final newline
beancount accepts both. rledger's lexer has no such rule, and what it reports
depends on the rest of the file. In a file with other parse errors, rledger
reports the capital as beancount does, since its emulation of beancount's
error recovery runs there and reads beancount's tokens. In an otherwise clean
file it accepts it: rledger skips that emulation where its own parse finds
no error, and lexing every clean file again to catch this case would cost
every parse more than it is worth. No overlay: the parity harnesses count such
an input as it comes out (`scripts/compat-beancount-oracle-drift.py` counts
the clean ones as a known gap).

### P14. An Expression Nested Past beancount's Parser Stack

beancount's parser holds at most 10,000 states, and an arithmetic expression
is the one construct of its grammar that nests (every list in it keeps the
stack flat). An expression nested about 10,000 deep runs it out: at 9,986
`(` in a posting amount bean-check 3.2.3 accepts the file, at 9,987 it fails
the whole file with `MemoryError: Parser ran out of memory`, loading nothing
and naming no line. The depth at which this happens varies by a few with
where the expression stands, and a sign or a `(1+` counts toward it too.
rledger reads any depth (#3188), and reports the error where beancount's
parser would run out, from its emulation of that parser: one `P0012` ("the
input nests too deeply for beancount's parser") on the expression's line,
whatever else the file holds, with every other directive loaded and checked
as usual. Where the expression is also malformed (an unclosed `(`), rledger's
own error on that line stands for it. The emulation runs on a clean file
only if some line is at least 5,000 bytes long, which an expression that
deep needs. No overlay: the harnesses count beancount's side of such a file
as a crash, with no verdict to compare.

## BQL Query Compatibility

BQL (Beancount Query Language) compatibility was tested with 11 standard queries on 50 files:

| Query | Description |
|-------|-------------|
| `SELECT DISTINCT account ORDER BY account LIMIT 20` | List accounts |
| `SELECT COUNT(*) AS total` | Count postings |
| `SELECT currency, COUNT(*) GROUP BY currency` | Currency breakdown |
| `SELECT YEAR(date), COUNT(*) GROUP BY year` | Annual counts |
| `SELECT DISTINCT ROOT(account)` | Account roots |
| `SELECT DISTINCT LEAF(account)` | Account leaves |
| `SELECT account, SUM(position) GROUP BY account` | Balance summary |
| `SELECT MONTH(date), COUNT(*) GROUP BY month` | Monthly counts |
| `SELECT date, narration ORDER BY date LIMIT 10` | Transactions |
| `SELECT account, FIRST(date) GROUP BY account` | First dates |
| `SELECT MIN(date), MAX(date)` | Date range |

**Results: 100% data match**

The only remaining differences are display-only:

- Python's bean-query uses a "display context" that truncates decimals (e.g., shows `111 USD` for `111.11 USD`)
- Rustledger shows the actual precision (e.g., `111.11 USD`)

These do not affect the underlying values.

## Plugin Differences

### The `effective_date` Plugin

rustledger runs `beancount_reds_plugins.effective_date.effective_date` natively
(that module path, `effective_date`, or `beancount.plugins.effective_date`). It moves the same
postings to the same holding accounts as upstream on an ordinary config, and
deliberately differs in five places:

| | rustledger | upstream |
|---|---|---|
| prefix matching | whole account components: `Expenses:Car` matches `Expenses:Car:Gas`, not `Expenses:Cards:Fee` | raw `startswith`, so `Expenses:Car` matches `Expenses:Cards:Fee` |
| two matching prefixes | the most specific wins, whatever the config order | the last one in config order, so a general prefix listed after a specific one shadows it |
| holding-account name | only the leading prefix is replaced: `Income:Interest:Income` becomes `Assets:Hold:Income:Interest:Income` | `str.replace` replaces every occurrence: `Assets:Hold:Income:Interest:Assets:Hold:Income` |
| a marked posting it cannot move | an error naming the posting, and the whole transaction left as written | no prefix matches: the plugin fails (`KeyError: ''`) and changes nothing; a non-date value: the posting is skipped silently; no amount: the plugin fails (`-None`) |
| the link | `edate-<yymmdd>-<n>`, `n` counting the entries of that date moved before it, so the same ledger always gets the same links; a moved entry added earlier on the same date renumbers the later ones of that date | `edate-<yymmdd>-<three random letters>` |

The rule behind the fourth row: a posting marked `effective_date` is either
moved or reported, never left in place beside siblings that moved. An
`effective_date` equal to the transaction's own date is an error in both, and
the transaction is left as written. A config `literal_eval` rejects is an
error in both and changes nothing; a falsy one (`{}`, `None`) means the
default config in both. A dict entry missing `earlier` or `later`, a
non-string account, or a truthy value that is not a dict is an error here as
soon as the config is read; upstream fails only when a posting reaches it.
The config reader follows Python's literal grammar, checked against
`ast.literal_eval` on hundreds of thousands of generated configs, with one
gap: a `\N{NAME}` escape is rejected here.

As upstream does, the new entry at the effective date keeps the transaction's
payee, tags, links and metadata, adding `original_date` and the link, and the
moved posting keeps its metadata, `effective_date` included. Pinned by the
tests in `crates/rustledger-plugin/src/native/plugins/effective_date.rs`.

### The `currency_accounts` Plugin

Both add the same neutralizing postings, with the same amounts, to the same
`Equity:CurrencyAccounts:<CUR>` accounts, and strip the same prices. Only the
order of a transaction's postings differs: beancount moves each currency
group's postings together, each followed by its neutralizing posting
(`EUR`, `-EUR`, `USD`, `-USD`), while rustledger keeps the postings in the
order they were written and appends the neutralizing ones after them
(`EUR`, `USD`, `-EUR`, `-USD`), as `zerosum` does. No balance moves either
way. Pinned by the tests in
`crates/rustledger-plugin/src/native/plugins/currency_accounts.rs`; the
semantic differential counts a posting-order difference in a ledger that
runs this plugin as this deviation.

## Running Compatibility Tests

```bash
# Inside nix develop shell:

# Download the full test suite first
./scripts/fetch-compat-test-files.sh   # Populates tests/compatibility/files

# Run BQL comparison (bean-query vs rledger)
python scripts/compat-bql-test.py
```

## Directory Structure

```
tests/compatibility/                    # Compatibility test suite
├── README.md                    # Test documentation
├── sources.toml                 # Source documentation and licenses
├── exclusions.toml              # Files excluded from the metric
├── bql-queries.toml             # BQL queries run by compat-bql-test.py
└── files/                       # beancount files (mostly gitignored, downloaded)
```

## Scripts

- `scripts/fetch-compat-test-files.sh` - Downloads full test suite from GitHub
- `scripts/compat-bql-test.py` - BQL query comparison (bean-query vs rledger)

## Improving Compatibility

If you encounter a file that works with Python beancount but not rustledger:

1. Check if it uses Python plugins (expected to fail)
1. Check for multi-currency transactions without prices
1. File an issue at https://github.com/rustledger/rustledger/issues

______________________________________________________________________

*Generated: February 2026*
*Test environment: Beancount 3.2.0, beanquery 0.2.0, rustledger 0.15.0*
