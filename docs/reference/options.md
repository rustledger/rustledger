---
title: Options Reference
description: Beancount file options
---

# Options Reference

Options configure beancount behavior and are specified in your ledger file.

## Syntax

```beancount
option "name" "value"
```

## Common Options

### title

Display title for the ledger.

```beancount
option "title" "Personal Finances 2024"
```

### operating_currency

Primary currency for reports.

```beancount
option "operating_currency" "USD"
```

Multiple currencies:

```beancount
option "operating_currency" "USD"
option "operating_currency" "EUR"
```

### name_assets / name_liabilities / name_equity / name_income / name_expenses

Rename root account categories.

```beancount
option "name_assets" "Actifs"
option "name_liabilities" "Passifs"
option "name_equity" "Capitaux"
option "name_income" "Revenus"
option "name_expenses" "Dépenses"
```

## Booking Options

### booking_method

Default booking method for reducing positions.

```beancount
option "booking_method" "FIFO"
```

Values:
| Method | Description |
|--------|-------------|
| `STRICT` | Exact lot match required (default) |
| `STRICT_WITH_SIZE` | Like STRICT, but exact-size matches accept oldest lot |
| `FIFO` | First-in, first-out |
| `LIFO` | Last-in, first-out |
| `HIFO` | Highest-in, first-out (highest cost lots reduced first) |
| `AVERAGE` | Average cost |
| `NONE` | No booking |

The values are case-sensitive, as in beancount and as an `open` directive's booking method is (P0025): `"fifo"` is `E7002`, the option keeps its previous method, and `rledger query` and `rledger report` refuse to answer when that method is not the one the ledger asks for (see [rledger query](../commands/query.md#when-it-refuses-to-answer)).

### use_total_cost_lot_matching

> **Experimental.** This option comes from a beancount pull request that has not
> been merged, [beancount#1055](https://github.com/beancount/beancount/pull/1055).
> Until it is, `bean-check` and every other beancount tool reject a ledger that
> sets it as an unknown option, so a ledger that turns it on can no longer be
> checked by beancount. Its name, default and behavior follow #1055 and may
> change with it.

Match a total-cost reduction (<span v-pre>`{{...}}`</span>) to its lot at the precision the total is
written to, rather than by its exact per-unit value.

```beancount
option "use_total_cost_lot_matching" "TRUE"
```

A brokerage statement reports a lot's basis to the cent. Divide that total over
fractional units and you get a per-unit value no lot was bought at, so a sale
written with the statement's rounded total finds no lot, or finds two when two
lots round to it:

```beancount
2015-10-01 * "Dividend reinvestment"
  Assets:Account1      1.234 HOOL {{123.45 USD}}   ; 100.0405186… USD a share
  Assets:Other       -123.45 USD

2015-10-02 * "Sell one share"
  Assets:Account1         -1 HOOL {{100.04 USD}}   ; no lot is at 100.04
  Assets:Other        100.04 USD
```

Without the option this sale fails with "No matching lot" (`E4001`). With it:

- **Matching.** A lot matches when its per-unit cost times the units sold comes
  to within one unit in the last decimal place of the stated total, edge
  included: `|per-unit × units − T| ≤ 10^−(T's decimal places)`. The purchase's
  total and the sale's were each rounded to the statement's precision, by up to
  half a unit apiece, so together they can be a whole unit apart: two shares
  bought for <span v-pre>`{{200.00 USD}}`</span> can sell one as <span v-pre>`{{100.01 USD}}`</span>, but not as
  <span v-pre>`{{100.02 USD}}`</span>. `100.04` is read to the cent, `100` to the unit and `100.010` to
  the tenth of a cent; no precision is assumed. The product is computed
  exactly, not rounded to 28 significant digits first, so a lot a hair more
  than one unit away does not match.
- **The closest lot.** When several lots match, only those whose per-unit cost
  is closest to the total divided by the units are kept. A tie, two lots equally
  far on either side, goes to the booking method: `STRICT` reports an ambiguous
  match (`E4003`), `FIFO` takes the oldest lot, and so on.
- **Weight.** A sale that takes a single lot weighs the total as written
  (`-100.04 USD` above), not the lot's per-unit cost times the units.
- **Lot identity.** The sale keeps the lot's own per-unit cost, date and label,
  so it reduces that lot. The stated total is never part of a lot's identity.

It applies to a reduction written with a total and nothing per unit (<span v-pre>`{{T}}`</span>, or
`{# T}`) on an account booked `STRICT`, `STRICT_WITH_SIZE`, `FIFO`, `LIFO` or
`HIFO`. A per-unit cost (`{100.04 USD}`) still names its lot exactly, and
`AVERAGE`, `NONE` and `{*}` are unchanged. Like `booking_method`, it is read
from the top-level file only. It is off by default, and then booking is exactly
what it was without the option.

Plugins (`implicit_prices`, `sell_gains`, and any plugin that rewrites the sale)
see and return such a sale's booked cost under the option, and so do the
plugins the FFI component runs for a host (`load-file`'s and `session.from-file`'s
`plugins`). The component reports the option as `ledger-options.use-total-cost-lot-matching`
(contract `rustledger:ledger@5.x`). Its functions that take directives back from
the host accept such a sale when told the ledger sets it: `session.from-entries-with-options`
and that session's `dedup` read the field of the options they hold (a session
loaded from source or a file holds the ledger's own), and `builder.create`,
`create-batch`, `clamp`, `query-entries` and `format.format-entry`, `format-entries`
and `format-loaded` take a `use-total-cost-lot-matching` parameter. Pass the value
the load reported. Without it they check a booked cost as strictly as a ledger
without the option, and refuse or skip a sale booked this way.

### Account-name options

These options name an account as a **leaf under a root**, as beancount defines
them: the value is joined onto the equity root (`name_equity`, `Equity` by
default), so write the part after the root.

```beancount
option "account_previous_balances" "Opening-Balances"   ; -> Equity:Opening-Balances
option "account_previous_earnings" "Retained-Earnings"  ; -> Equity:Retained-Earnings
```

| Option | Used for | Default leaf |
|--------|----------|--------------|
| `account_previous_balances` | Contra account of opening balances (`FROM ... OPEN ON`) | `Opening-Balances` |
| `account_previous_earnings` | Income and expenses before the period (`OPEN ON`) | `Earnings:Previous` |
| `account_previous_conversions` | Conversion residual before the period (`OPEN ON`) | `Conversions:Previous` |
| `account_current_earnings` | The period's income and expenses (`CLEAR`) | `Earnings:Current` |
| `account_current_conversions` | The period's conversion residual (`CLOSE`, and a `report` date window) | `Conversions:Current` |
| `account_unrealized_gains` | Unrealized gains (under `name_income` in beancount) | (none) |

A ledger that renames its equity root gets the defaults under that root:
`option "name_equity" "Eigenkapital"` makes `Eigenkapital:Opening-Balances`.

rustledger used to document and require full names here
(`"Equity:Opening-Balances"`). Such a value resolves as beancount resolves it,
the root joined on (`Equity:Equity:Opening-Balances`), and raises
[E7010](errors.md#e7010-account-option-written-as-a-full-name) with the leaf to
write instead.

## Display Options

### render_commas

Use commas as thousand separators.

```beancount
option "render_commas" "TRUE"
```

Where separators appear depends on whether the consumer has a **grammar**. A
Beancount reader does — grouped numerals are part of the syntax, so every
conforming reader accepts them. A CSV or JSON consumer does not: a separator
forces the field to be quoted and is then rejected by ordinary decimal parsers.

| Surface | Separators? |
|---------|-------------|
| `report`, `query` — text | yes, when the option is set |
| `report`, `query` — `--format csv` / `json` | **never** — machine interchange with no grammar |
| `query --format beancount` | yes — ledger text, same as `format` (matches Beancount's `print`) |
| `format` (the file on disk) | when the file's ledger declares them, see below |
| Editor format-on-save (LSP) | same rule as `format` |

The CSV/JSON row is absolute: it outranks both the option and any per-commodity
declaration, because the reason there is the consumer's missing grammar rather
than the ledger's preference.

Why presentation is the ledger's to declare at all, and where that stops, is
recorded in [ADR-0008](adr/0008-presentation-is-ledger-declared.md).

### Separators in the ledger file itself

`rledger format` finds the ledger a file belongs to and honors its
declarations:

```console
$ rledger format postings.beancount
  Assets:Local    1,234,567.89 IQD
```

It looks for the nearest root journal at or above the file — `main.beancount`,
`ledger.beancount`, `journal.beancount`, `index.beancount` and their `.bean`
spellings, nearest first — but never above the file's project: the nearest
`.git`, `.hg` or `.jj` directory strictly below `$HOME`, or, with none, only
the file's own directory. That is the same rule the language server uses for a
file outside every workspace folder (inside one, the server searches up to
that folder), so a file formats the same on save as it does in a pre-commit
hook. A root above that bound is used only when you name it: `--ledger` here,
`journalFile` in the editor. This matters because `format` is otherwise a per-file text transform: it cannot see
an `option` or `commodity` directive that sits in the root while the postings
sit in an `include`d file.

Discovery is a guess, so it is checked: a discovered ledger governs a file only
if it actually `include`s it. A scratch file or vendor export sitting beside
your journal is left alone.

| Flag | Effect |
|------|--------|
| *(none)* | Use the nearest root journal, within the file's repository (or its own directory), that includes this file |
| `--ledger <ROOT>` | Use exactly this root, and apply it to every file listed |
| `--no-ledger` | Do not look for a ledger; format from the file's bytes alone |

`--ledger` names *where the declarations live*, not what style to use, and it
is obeyed without the containment check — you pointed at it. Use it when the
root is somewhere discovery will not look, or to be explicit in CI. Use
`--no-ledger` where output must depend only on the file's own content, whatever
surrounds a checkout.

A grouped file is *canonical* for a ledger that asked for grouping, so
`format --check` accepts it and formatting stays idempotent. A ledger that
declares nothing is unaffected by any of this, which bounds the blast radius of
discovery: only a ledger that asked for separators can get them.

**In an editor**, the language server applies the same rule without any flag
(see [Root journal](https://github.com/rustledger/rustledger/tree/main/crates/rustledger-lsp#root-journal)
in the LSP README):
format-on-save, range formatting, and the *Align Amounts* command all group
when the ledger asks. It resolves the root from its own configuration or
workspace rather than by walking up from the file, but the fallbacks match — a
buffer no journal includes is left alone, and so is anything formatted before
the ledger has finished loading (formatting still works rather than blocking on
it).

The server's search reads files to find a root that `include`s the open one,
so it is capped, by two settings:

| Setting | Default | Range |
|---------|---------|-------|
| `rootSearchMaxFiles` (`rustledger.rootSearchMaxFiles`) | 512 files | 1 to 100,000 |
| `rootSearchMaxBytes` (`rustledger.rootSearchMaxBytes`) | 64 MiB | 1 byte to 1 GiB |

They change how much the search reads, never how far up it looks: there is no
setting that widens it. `journalFile` (`rustledger.journalFile`) is the only way
to use a root above the bound.

### Per-commodity declarations

`render_commas` is the ledger-wide default; a commodity can override it:

```beancount
option "render_commas" "TRUE"

2020-01-01 commodity IQD          ; grouped: amounts run to 10 digits
2020-01-01 commodity USD
  render_commas: FALSE            ; not grouped: amounts are 2-4 digits
```

This is the same metadata mechanism as `precision:`, resolved by the same
tiers — amount-scan inference, then the global option, then commodity
metadata. Beancount ignores metadata keys it does not recognize, so a ledger
carrying this still round-trips through Beancount and Fava.

A commodity's declaration reaches every surface the global option does —
`report` and `query` text as well as `format`. It does **not** override the
surface rules in the table above: a commodity declaring `render_commas: TRUE`
is still written unseparated to CSV and JSON, because suppression there is
about the consumer's lack of a grammar, not about the ledger's preference.

Groups are three digits, which is all the parser accepts. Other conventions
(Indian lakh grouping, for instance) would need a grammar change first — the
formatter must never emit text its own parser rejects.

### inferred_tolerance_default

Default tolerance for a transaction's balance check, per currency. Repeat the option for several currencies.

```beancount
option "inferred_tolerance_default" "USD:0.01"
option "inferred_tolerance_default" "*:0.005"
```

A named currency's value is a minimum: a transaction mentioning `USD` balances within at least 0.01 USD, or more if its amounts' precision allows more. The `*` value is a fallback, as in beancount: it applies only to a currency the transaction gives no tolerance at all, for example one whose amounts are all integers. It does not loosen a currency whose tolerance is inferred from its amounts.

The value is `CURRENCY:NUMBER`, split at the last colon followed by a number, so `A:B:0.01` sets currency `A:B`. A sign is invalid, and so is text after the number ([E7002](errors.md#e7002-invalid-option-value)). `display_precision` reads its value the same way.

### inferred_tolerance_multiplier

Multiplier for inferred tolerances. This name is deprecated (warning `E7004`); use `tolerance_multiplier` instead.

```beancount
option "tolerance_multiplier" "1.1"
```

## Plugin Options

### plugin_processing_mode

Whether the load adds beancount's built-in plugins to the ones the file declares.

```beancount
option "plugin_processing_mode" "raw"
```

Values:

- `default`: Normal processing. Pads are padded, `balance` assertions are checked, `document` files are looked for, `option "documents"` directories are searched, and `check --auto` adds its plugins.
- `raw`: Only the plugins the file declares run, as in beancount. A `pad` pads nothing and is never reported unused (`E2003`) or padding a lot held at cost (`E2005`). A `balance` is not checked (`E2001`, `E2002`). A `document`'s file is not looked for (`E8001`). No documents are discovered, and `--auto` adds nothing. The rest of validation still runs: the accounts these directives name, a balance's currency, and duplicate balance assertions (`E2006`).

  Every surface follows `raw`: `check`, `query`, `report`, `lint`, the LSP, and the WASM and FFI validation and queries. None of them adds a pad's padding to its account, as `bean-query` adds none in `raw` mode. The one exception is the FFI's queries over entries the host hands in (`query-entries`, `session.from-entries-with-options`): the WIT options carry no mode, so they pad as the default mode does.

A raw ledger can still run one of these built-ins by declaring it, as in beancount: `plugin "beancount.ops.pad"`, `plugin "beancount.ops.balance"` or `plugin "beancount.ops.documents"` runs rledger's own padding, balance check or document discovery and check. See [beancount's own plugins](plugins.md#beancounts-own-plugins-beancountops) for what each does in either mode.

Like most options, it applies only in the top-level file; set in an included file, it is ignored (`E7009`).

Any other value is `E7002`, and the option keeps its previous mode.

## File Options

### documents

Root directory for documents.

```beancount
option "documents" "/home/user/finances/documents"
```

A relative root is relative to the ledger file. The roots are only searched
for dated files (`Account/Sub/YYYY-MM-DD.name.ext`) to turn into `document`
entries, for every account the ledger names, as in beancount; a `document`
directive's own relative path is always relative to the file it is written
in, never to a documents root. When such a path is missing but a file with
that path exists under a documents root, the E8001 error says so and names the
path to write:

```text
error[E8001]: Document file not found: ./stmt.pdf
  help: a file with that name is in documents/stmt.pdf; document paths are
        relative to the file they are written in, not to the documents
        folder, so write "documents/stmt.pdf"
```

The suggested path is relative to the file holding the directive (with `../`
when the root is outside its directory), or absolute when the two share no
directory below the filesystem root.

## All Options

| Option | Type | Default | Description |
|--------|------|---------|-------------|
| `title` | string | - | Ledger title |
| `operating_currency` | string | - | Primary currency (can specify multiple) |
| `booking_method` | string | STRICT | Lot booking method |
| `use_total_cost_lot_matching` | bool | FALSE | **Experimental** (beancount#1055, unknown to bean-check): match <span v-pre>`{{...}}`</span> reductions at the total's precision |
| `render_commas` | bool | FALSE | Thousand separators |
| `name_assets` | string | Assets | Assets root name |
| `name_liabilities` | string | Liabilities | Liabilities root name |
| `name_equity` | string | Equity | Equity root name |
| `name_income` | string | Income | Income root name |
| `name_expenses` | string | Expenses | Expenses root name |
| `account_previous_balances` | string | Equity:Opening-Balances | Opening balances account |
| `account_previous_earnings` | string | Equity:Earnings:Previous | Retained earnings account |
| `account_previous_conversions` | string | Equity:Conversions:Previous | Previous conversions account |
| `account_current_earnings` | string | Equity:Earnings:Current | Current earnings account |
| `account_current_conversions` | string | Equity:Conversions:Current | Current conversions account |
| `account_unrealized_gains` | string | - | Unrealized gains account |
| `account_rounding` | string | - | Rounding errors account (accepted; inert, as in beancount 3) |
| `conversion_currency` | string | - | Currency for conversions |
| `inferred_tolerance_default` | string | - | Balance tolerance |
| `inferred_tolerance_multiplier` | decimal | 0.5 | Tolerance multiplier (deprecated; renamed to `tolerance_multiplier`) |
| `tolerance_multiplier` | decimal | 0.5 | Tolerance multiplier |
| `infer_tolerance_from_cost` | bool | FALSE | Infer tolerance from cost and price (each contribution capped at 0.5, as in beancount) |
| `use_precise_interpolation` | bool | FALSE | Accepted; rustledger always interpolates precisely |
| `insert_pythonpath` | bool | FALSE | Accepted for compatibility; no effect in rledger |
| `display_precision` | string | - | Per-currency display precision (e.g. `USD:0.01`) |
| `allow_pipe_separator` | bool | FALSE | Allow pipe separator (deprecated) |
| `allow_deprecated_none_for_tags_and_links` | bool | FALSE | Accepted for compatibility; no effect in rledger (deprecated, `E7004`) |
| `documents` | string | - | Documents root directory |
| `plugin_processing_mode` | string | default | Plugin mode |
| `plugin` | string | - | Read-only (`E7005`); use the `plugin` directive |
| `filename` | string | - | Source filename (read-only, auto-set) |
| `long_string_maxlines` | any | 64 | Max lines for long strings (accepted; inert, as in beancount 3) |

A bool option reads `TRUE` / `FALSE` (any case) and `1` / `0`, plus the other words beancount accepts; an unrecognized word reads as false with warning [E7011](errors.md#e7011-unrecognized-boolean-option-value). `experiment_explicit_tolerances` and `use_legacy_fixed_tolerances` are not options (`E7001`), as in beancount 3.

## Example Configuration

```beancount
; ledger.beancount

option "title" "My Finances"
option "operating_currency" "USD"
option "booking_method" "FIFO"
option "render_commas" "TRUE"

option "account_previous_balances" "Opening-Balances"

option "documents" "/home/user/finances/receipts"

plugin "beancount.plugins.auto_accounts"
plugin "beancount.plugins.implicit_prices"

include "accounts.beancount"
include "2024/*.beancount"
```

## Viewing Options

List available options:

```bash
rledger doctor list-options
```

Print options from a file:

```bash
rledger doctor print-options ledger.beancount
```

## See Also

- [Configuration](../getting-started/configuration.md) - Config files
- [Plugins](plugins.md) - Available plugins
- [doctor command](../commands/doctor.md) - List/print options
