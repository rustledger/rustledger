---
title: rledger price
description: Fetch commodity prices
---

# rledger price

Fetch current and historical commodity prices from online sources.

## Usage

```bash
rledger price [OPTIONS] [SYMBOL]...
```

## Arguments

| Argument | Description |
|----------|-------------|
| `SYMBOL...` | One or more commodity symbols (e.g., AAPL, BTC, EUR) |

## Options

| Option | Description |
|--------|-------------|
| `-f, --file <FILE>` | Beancount file to discover commodities from. Unlike the other commands, where `-f` is `--format`, `price` has no `--format` (`-b` prints price directives) |
| `-c, --currency <CURRENCY>` | Quote currency for price quotes. A quote currency declared by a commodity's `price:` metadata, a config mapping or this flag labels the written price; with none of them, the request falls back to `USD` and the written price keeps the source's own currency |
| `-d, --date <DATE>` | Date for prices (YYYY-MM-DD, defaults to today). Historical dates need a source with historical support: `yahoo`, `coinbase` (from 2015-01-01), `ratesapi` and `ecb` (EU-reference history from 1999-01-04), `alphavantage` (stock tickers only), `quandl`, `tsp`, `eastmoneyfund`, or an external `--source-cmd` that honors `RLEDGER_DATE`. Latest-only sources (coincap, coinmarketcap, oanda) accept only today's date and refuse past or future dates instead of mislabeling the current quote (#1794, #1802). |
| `-b, --beancount` | Output as beancount price directives |
| `--source-meta` | With `-b`, also write a `source:` metadata line on each price directive recording which provider produced the quote (opt-in provenance — see note below). Requires `-b`. |
| `-s, --source <SOURCE>` | Use specific source (overrides mapping) |
| `--source-cmd <CMD>` | Use ad-hoc external command as source |
| `-m, --mapping <MAPPING>` | Symbol mapping (e.g., `VTI:VTI,BTC:BTC-USD`) |
| `--inactive` | Include commodities not currently held (matches `bean-price --inactive`). Requires `-f`. |
| `--undeclared` | Also discover ticker-shaped commodities lacking `price:`/`quote_currency:` metadata. Approximate analogue of `bean-price --undeclared` (see note below). Requires `-f`. |
| `--list-sources` | List configured sources and exit |
| `-n, --dry-run` | Print resolved fetch plan and exit; no network. Matches `bean-price --dry-run`. |
| `-C, --clobber` | Re-fetch prices even when the input file already has a `price` directive for that `(symbol, currency, date)`. Requires `-f`. Matches `bean-price --clobber`. |
| `--fail-on-fetch-error` | Exit with status 1 after the batch if any requested price ultimately failed; successful prices are still written. Can also be enabled in `[commands.price]` config. |
| `--no-cache` | Disable the price cache for this run |
| `--clear-cache` | Clear the price cache before fetching |
| `-v, --verbose` | Show verbose output |

Price source settings belong under `[price]`; command behavior settings such as `fail_on_fetch_error` belong under `[commands.price]`.

## Fetch failure exit status (`--fail-on-fetch-error`)

By default, failed fetches remain warnings and the command exits successfully. Pass `--fail-on-fetch-error` (or set `fail_on_fetch_error = true` under `[commands.price]` in config) to exit with status 1 if any requested symbol ends without a price after its full fallback chain. Existing-price skips do not count as failures. A price refused by `-b` currency validation does count. The command finishes the whole batch and writes successful quotes before deciding the status, so status 1 can come with partial price output on stdout. `--dry-run` and `--list-sources` ignore this setting.

Exit status:

| Status | Meaning |
|--------|---------|
| 0 | Every requested price was fetched or skipped. |
| 1 | At least one fetch failed and `--fail-on-fetch-error` (or the config setting) is on. |
| 2 | Any other error, whatever the flag: invalid `--date`, empty `--source-cmd`, missing file, bad config. |

Behavior change: these other errors previously exited 1. Scripts that tested for status 1 to catch them should now expect 2; status 1 is reserved for fetch failures under the flag.

`ag-rledger price` keeps its JSON envelope. A command error is `ok: false` with code `COMMAND_FAILED` and exit 1. A fetch failure under the flag is an answered result, `ok: true` with code `PRICE_FETCH_FAILED`, and also exits 1.

## Recording the price source (`--source-meta`)

By default — like `bean-price` — generated `price` directives are bare:

```beancount
2024-05-02 price AAPL 150.00 USD
```

The provider isn't repeated on every line because it's normally knowable from the commodity's `price:` declaration (e.g. `price: "USD:yahoo/AAPL"`), which is the single source of truth for where a commodity's prices come from. Keeping the line bare also matches `bean-price` and keeps the output easy to diff, dedup, and `--clobber`.

Pass `--source-meta` (with `-b`) when you want **per-price provenance** — useful when prices for the same commodity can come from different providers (an ad-hoc `--source`/`--source-cmd` run, manual entries, or mixed sources), or for audit ("which feed gave us this rate?"):

```console
$ rledger price -b --source-meta -s ecb EURUSD
2024-05-02 price EURUSD 1.0856 USD
  source: "ecb"
```

The `source:` value is plain metadata, so it round-trips through the ledger and is queryable in BQL via `meta("source")`.

## Discovering Symbols from a Ledger

`-f / --file` extracts the list of commodities to fetch from a beancount file, so you don't have to maintain a separate symbol list. The default matches `bean-price`'s strict semantics: only commodities you've explicitly tagged with `price:` or `quote_currency:` metadata are discovered, and only if you currently hold them. The matching logic is verified against upstream `beanprice/price.py::find_currencies_declared`.

### 1. `price:` metadata on `commodity` directives

Annotate a commodity with how to fetch its price. The format is `<quote-currency>:<source>/<ticker>`, optionally chained with `,` for fallback:

```beancount
2024-01-01 commodity AAPL
  price: "USD:yahoo/AAPL"

2024-01-01 commodity Vanguard_VTI
  price: "USD:yahoo/VTI,USD:google/NYSEARCA:VTI"

2024-01-01 commodity AUD
  price: "EUR:ecb/AUD-EUR"
```

The first source in the chain is tried first; subsequent ones act as fallbacks. **Each spec carries its own ticker** — so `EUR:ecbrates/GBP-EUR,EUR:ecb/GBP` queries `ecbrates` with ticker `GBP-EUR` and, on failure, queries `ecb` with ticker `GBP`. (Issue #963: prior to this fix, all sources reused the first spec's ticker, which broke chains where sources expect different ticker shapes for the same underlying.)

#### bean-price source specs

A `price:` value written for bean-price works as it is. bean-price's grammar is `<quote-currency>:<source>/[^]<ticker>`, with sources chained by `,` and quote currencies separated by spaces or `;`. rledger also reads its own form, which repeats the currency on each entry (`USD:yahoo/AAPL,USD:google/AAPL`).

In `price:` metadata, a leading `^` on the ticker inverts the quote on any source, as in bean-price. `price: "EUR:ratesapi/^EUR-GBP"` on `GBP` fetches the EUR-GBP rate (GBP per EUR) and writes its inverse, the GBP price in EUR.

- **Scope.** The `^` inverts only in `price:` metadata, the one place bean-price's grammar applies. A `[price.mapping]` ticker, `--mapping SYMBOL:TICKER` and `--source` send the ticker exactly as written, so Yahoo index tickers such as `^GSPC`, `^DJI` and `^VIX` work there.
- **Digits.** The inverse is computed exactly and rounded once, as bean-price's `ONE / price` is under Python's default decimal context. That means 28 significant digits, rounded half to even, and an exact quotient in its shortest form (`1 / 8` is `0.125`). Python writes `1E+2` for 100; rledger writes it out.
  - `rust_decimal` holds at most 28 decimal places, so an inverse near 10^-k keeps k - 1 fewer significant digits. bean-price's `ecbrates` writes fewer still, about six, because it leaves Python's decimal precision set to its rate legs' after each fetch. rledger keeps 28 digits on every source.
- **Refusals.** The inverse of a price of B in Q is a price of Q in B, so rledger writes it only when both of these hold:
  - the currency of the quote the source returns is the commodity;
  - the base of what the source fetches for the ticker is the declared currency. The source reads the base with the same code it builds the request with:
    - `ratesapi`, `ecb` and `coinmarketcap`: `EUR-GBP`, or a bare `EUR` quoted in the requested currency, is based in `EUR`.
    - `coinbase`: `BTC-USD` or `BTC` is based in `BTC`.
    - `oanda`: `EUR_CHF`, a CFD such as `NAS100_USD`, or a bare `EUR` is based in the part before the last `_`.
    - `alphavantage`: `fx:EUR:CHF` or `EUR/CHF` is based in `EUR`, `price:IBM:USD` or `IBM` in `IBM`, and `CRYPTO:BTC` in `BTC`.
    - `yahoo`: `EURCHF=X` is based in `EUR`, `JPY=X` in `USD`, and a crypto `BTC-USD` in `BTC`, in any case. Other Yahoo tickers (`AAPL`, `BRK-B`) name no pair and are judged by the quote alone.
    - `coincap`: every quote is in USD, so the ticker is the base (`BTC`).
    - `quandl`, `tsp`, `eastmoneyfund`, command sources and Yahoo non-pair tickers: the source cannot read a base, so only the quote is checked.

  So `EUR:oanda/^EUR_CHF` on `CHF` writes the CHF price in EUR, and `USD:oanda/^EUR_CHF` is refused, where bean-price writes the EUR-per-CHF inverse labeled USD. A refusal applies with or without `-b`. When an attempt was an inversion, a failed fetch ends with one note naming the `^` as bean-price's inversion. Inverting an equity ticker is refused when its base, the exchange-qualified symbol such as alphavantage's `VOD.LON`, differs from the declared currency, even when that currency names the same stock as a commodity such as `VOD`.
  - A second `^` (`^^X`) is refused, as bean-price's grammar refuses it.
  - A zero quote, or a quote at or above 2 * 10^28 whose inverse rounds to zero, fails that source, and the chain moves on to the next one. bean-price stops with a division-by-zero error instead.
- **Migrating index tickers.** A `price:` spec written for rledger before this change, such as `price: "USD:yahoo/^GSPC"`, used to send `^GSPC` to Yahoo. It now reads as bean-price does: the inverse of `GSPC`. Move such index tickers to `[price.mapping]` (`ticker = "^GSPC"`) or `--mapping SPX:^GSPC`, which keep the `^`.

Each source reads its ticker the way the matching beanprice module does. rledger's own ticker forms still work.

| Source | bean-price ticker | rledger's own ticker |
|--------|-------------------|----------------------|
| `ratesapi` | `USD-EUR` (USD in EUR) | `USD`, quoted in the requested currency |
| `ecb`, or `ecbrates` as bean-price names it | `GBP-EUR` | `GBP` |
| `coinmarketcap` | `BTC-CHF` (BTC in CHF) | `BTC` |
| `alphavantage` | `price:IBM:USD`, `fx:USD:CHF` | `IBM`, `USD/CHF`, `CRYPTO:BTC` |
| `quandl` | `WIKI:AAPL` (`Adj. Close`, else `Close`), `LBMA:GOLD:USD_(PM)` (the named column, `_` read as a space) | `WIKI/AAPL` |
| `coincap` | `BTC`, or an asset ID such as `bitcoin`. An upper-case symbol is looked up in CoinCap's asset list | the same |
| `tsp` | `LInco`, `L2050`, `CFund` | `C`, `CFUND`, `LINCOME` |
| `coinbase`, `oanda`, `yahoo`, `eastmoneyfund` | `BTC-USD`, `EUR_USD`, `AAPL`, `000001` | the same |

A ticker that names its own quote currency is fetched in that currency. With `rledger price -b`, a quote whose currency differs from the declared one is refused rather than relabeled. bean-price writes `GBP:ratesapi/USD-EUR` as a GBP price; rledger names the mismatch instead.

The quote currency in the metadata overrides the global `--currency` for that one symbol, so you can mix USD-quoted stocks and EUR-quoted bonds in the same run.

`price: ""` (empty string, or whitespace-only) is an explicit **opt-out from `-f / --file` discovery**: the commodity is never picked up from the ledger, even with `--undeclared`. Useful for currency codes that happen to collide with stock tickers (e.g. `BAM`, `UKW`) — see issue #962.

Note: the opt-out only affects file-based discovery. A symbol passed explicitly on the command line (e.g. `rledger price BAM`) is **not silently routed to `default_source`** — it goes through the same explicit-source-required check as any other CLI symbol (#966). To fetch a commodity that has a `price: ""` opt-out, you still need to give it an explicit source (`--source`, `--mapping`, a config block, or set `[price] use_default_source = true`).

### 2. `quote_currency:` metadata

If you don't use `price:` but want a per-commodity quote currency:

```beancount
2024-01-01 commodity GOVT_EU
  quote_currency: "EUR"
```

This sets the quote currency for `GOVT_EU` only, falling back to `--currency` for everything else. The presence of `quote_currency:` alone is enough to opt the commodity into discovery; the source comes from `[price.default_source]` or `--source`.

### 3. Active-only filtering

By default, only commodities you currently **hold** are fetched. A commodity is considered active if at least one open *balance-sheet* account (Assets or Liabilities, using the configured `name_assets` / `name_liabilities` options for non-English ledgers) ends with a non-zero balance in that currency. Equity, Income, and Expenses accounts are excluded from the check; including them would mark every commodity that ever moved through `Equity:Opening-Balances` as active even after the position was fully closed. Closed accounts (those with a `close` directive) are also excluded.

Pass `--inactive` to disable the filter and fetch prices for every declared commodity, regardless of current balance.

### 4. Discovering commodities without metadata (`--undeclared`)

If you have a ledger without `price:` annotations and want rustledger to guess based on commodity name, pass `--undeclared`. This re-enables a name heuristic: ticker-shaped names (uppercase letters, digits, dashes, dots; ≤ 10 chars) are picked up using the configured `[price.default_source]`.

> **Divergence note**: rledger walks **both** `commodity` directives and transactions (unioning the unit, at-cost, and price-annotation currencies seen in transactions), then applies a ticker-shape filter to the transaction-derived set. Bean-price walks transactions only and applies no name filter. The shape filter rejects lowercase or > 10-char names (e.g. `Vanguard`, `myaccount`), but it does **not** filter out 3-letter uppercase ISO currency codes — `EUR`, `USD`, `BAM` all pass the heuristic and will be picked up. The #962 protection isn't this filter; it's that the strict **default** (no `--undeclared`) requires `price:` metadata. Opting into `--undeclared` is opting into the known false-positive exposure for currency codes.

```bash
# Default: strict — only commodities with price:/quote_currency: metadata
# that you currently hold
rledger price -f main.beancount

# Include declared-but-unheld commodities
rledger price -f main.beancount --inactive

# Discover ticker-shaped commodities even without metadata
rledger price -f main.beancount --undeclared

# Legacy "fetch everything that looks fetchable" (pre-strict-default behavior)
rledger price -f main.beancount --inactive --undeclared
```

### Precedence for source/ticker resolution

Two CLI flags **bypass** the mapping system entirely and override everything below:

- `--source-cmd <CMD>`: every symbol is fetched by running `<CMD>` as an external program. Mapping/metadata/config are ignored for the source decision.
- `--source <NAME>`: every symbol is fetched from the named built-in or configured source. Mapping/metadata/config are ignored for the source decision (but `quote_currency:` metadata still drives the per-symbol quote currency — see below).

> **Multi-quote interaction**: when a commodity declares multiple quote currencies (e.g. `price: "USD:yahoo/AAPL CAD:google/AAPL"`), `--source` and `--source-cmd` apply to **every** declared `(base, quote)` pair — both USD and CAD would be fetched from the bypass source, ignoring the per-spec sources in the metadata. The dry-run output shows one row per quote so you can see both attempts. Drop the `--source` flag if you want the per-spec sources to take effect.

When neither bypass is in effect, the merged source mapping is built with this precedence (high to low):

1. CLI `--mapping <SYMBOL>:<TICKER>` (per-symbol override at runtime; the optional `:<SOURCE>` form is not yet parsed — pair with `--source` if you need to override both)
2. `price:` metadata on the commodity directive (each fallback entry preserves its own ticker — see issue #963)
3. Config-file `[price.mapping.X]` entries
4. **Synthesized `Simple(<symbol>)` default-source dispatch** — only for commodities discovered from the ledger that opted in via `quote_currency:` metadata, the `--undeclared` ticker-shape heuristic, or that lack their own metadata source spec. Without this synthesis, those commodities would hit the explicit-source-required guard below.
5. Otherwise: **error** (the strict default from issue #966 — see "Explicit source declaration required by default" below). Disable with `[price] use_default_source = true`.

### Quote currency resolution

The currency a price is quoted in is resolved separately, since a single source mapping can be queried in different currencies. From highest to lowest precedence:

1. `quote_currency:` metadata on the commodity directive (or the first quote currency listed in a chained `price:` value) — issue #952
2. `quote_currency = "..."` in the `[price.mapping.X]` config-file block
3. The global `--currency` flag (or its default, `USD`)

The same effective currency is then passed to `--source-cmd` external commands as `--currency <CCY>`. If the command's output omits a currency (e.g. emits a number-only line), the response adopts the requested currency rather than defaulting to USD — issue #979.

Note that `[price.mapping.X]` blocks reject unknown keys: a typo like `currency = "EUR"` (vs the supported `quote_currency`) will fail config load with a clear error rather than being silently dropped.

### Explicit source declaration required by default (issue #966)

Fetching a symbol that has none of:
- a CLI `--source <name>` flag,
- a `[price.mapping.X]` entry in your config,
- a `price:` metadata annotation on the commodity directive,
- a `quote_currency:` metadata annotation on the commodity directive (treated as opt-in to default-source dispatch with that quote currency),
- a match against `--undeclared` (ticker-shape heuristic on a `commodity` directive without metadata),

is an **error** rather than a silent dispatch to the configured `default_source`. This prevents the failure mode where currency codes (e.g. `BAM`, the Bosnian convertible mark) get sent to Yahoo and return a stock price for an unrelated ticker that happens to share the symbol.

The four metadata/discovery paths above all opt into default-source dispatch — the strict guard only fires on commodities the user has *not* indicated should be fetched.

To restore the previous behavior — where every unmapped symbol on the CLI also goes to `default_source` — set:

```toml
[price]
use_default_source = true
```

## Price Caching

Prices are cached to disk to reduce API calls. By default, cached prices expire after **30 minutes** (matching Python `bean-price` behavior).

- **Latest prices** (no `--date`) expire after the configured TTL
- **Settled historical prices** (a `--date` strictly before the day the
  quote was fetched) don't expire via TTL — a past close is immutable —
  but are pruned after 7 days of inactivity
- **Same-day prices** (`--date <today>`) are intraday quotes, not
  closes: they expire with the TTL like latest prices, so a re-run
  after the TTL refetches. Raise `cache_ttl` if you re-run same-day
  batches against rate-limited sources
- Cache file location: platform cache directory (e.g., `~/.cache/rledger/prices.json` on Linux)

### Configuration

```toml
[price]
cache_ttl = 1800  # 30 minutes (default)
# cache_ttl = 0   # disable caching
```

### Cache Control

```bash
# Skip cache for this run (always fetch fresh)
rledger price AAPL --no-cache

# Clear all cached prices, then fetch fresh
rledger price AAPL --clear-cache

# Clear cache without fetching
rledger price --clear-cache
```

## Price Sources

Rustledger supports 11 built-in price sources and external commands.

### Built-in Sources (No API Key)

| Source | Description |
|--------|-------------|
| `yahoo` (default) | Yahoo Finance — stocks, ETFs, crypto, forex |
| `coinbase` | Coinbase — cryptocurrency spot prices |
| `coincap` | CoinCap — cryptocurrency market data |
| `ecb` | European Central Bank: EUR exchange rates (also registered as `ecbrates`, bean-price's name for it) |
| `ratesapi` | Forex rates: ECB reference rates from Frankfurter (keyless), the provider bean-price's `ratesapi` uses. The ticker is bean-price's `EUR-USD`, or the base currency alone (`EUR` with `-c USD`) |
| `tsp` | US Thrift Savings Plan fund prices |
| `eastmoneyfund` | East Money Fund — Chinese fund prices |

### Built-in Sources (API Key Required)

| Source | Environment Variable |
|--------|---------------------|
| `oanda` | `OANDA_API_KEY` |
| `alphavantage` | `ALPHAVANTAGE_API_KEY` |
| `coinmarketcap` | `CMC_API_KEY` |
| `quandl` | `QUANDL_API_KEY` |

### Using a Specific Source

```bash
# Fetch from Coinbase instead of default (Yahoo)
rledger price BTC -s coinbase

# List all available sources
rledger price --list-sources
```

### External Command Source

Use any external script or program as a price source:

```bash
rledger price AAPL --source-cmd "my-price-fetcher"
```

The fetch context (ticker, currency, date) is passed to the command in **two parallel ways** so both rledger-purpose-built fetchers and arbitrary external tools (e.g. Python's `bean-price`) work:

#### Recommended: environment variables

The user's command runs verbatim. Three env vars are set for the child process:

| Variable | Value |
|---|---|
| `RLEDGER_TICKER` | the symbol being priced |
| `RLEDGER_CURRENCY` | the requested quote currency |
| `RLEDGER_DATE` | `YYYY-MM-DD` of the requested date, or **empty** if no date was requested |

This integrates cleanly with existing tools that have their own argument conventions. For example, invoking Python's `bean-price` directly:

```bash
rledger price PROP --currency AUD \
  --source-cmd 'bean-price -e $RLEDGER_CURRENCY:my.module/$RLEDGER_TICKER'
```

The shell expands `$RLEDGER_*` so `bean-price` sees its own argument convention. No rledger-specific glue required.

`RLEDGER_DATE` is set to the empty string (not unset) when no date is requested, so `${RLEDGER_DATE:-today}` shell idioms work.

> **Trust contract for dated fetches:** when the command's output carries
> no date of its own (a plain number, or JSON without a `date` field),
> rledger labels the price with the *requested* date, trusting that the
> command honored `RLEDGER_DATE`. A script that ignores `RLEDGER_DATE`
> and prints its latest quote will have that quote recorded under
> whatever `--date` was passed. If your fetcher can't honor the date,
> emit the dated beancount form
> (`<date> price <ticker> <amount> <currency>`)
> or a JSON `date` field so the true date wins.

#### Legacy: appended CLI arguments

For backward compatibility with rledger-purpose-built fetchers, the command additionally receives `<ticker> --date <YYYY-MM-DD> --currency <CURRENCY>` appended after its existing arguments. Tools that don't recognize these flags will fail — those should ignore them and read the env vars above instead, or wrap the command:

```bash
# Wrap to discard the appended args:
rledger price PROP \
  --source-cmd 'sh -c "bean-price -e $RLEDGER_CURRENCY:my.module/$RLEDGER_TICKER"'
```

The `sh -c "..."` form discards the trailing args because they become positional arguments to `sh` rather than being interpolated into the script.

#### Output formats

The command should print one of these on stdout:

- Simple format: `150.00 USD`
- Beancount format: `2024-01-15 price AAPL 150.00 USD`
- JSON format: `{"price": "150.00", "currency": "USD"}`

### Source Configuration

Configure sources, mappings, and fallback chains in config:

```toml
[price]
default_source = "yahoo"
timeout = 30          # seconds per request; 0 = no limit
cache_ttl = 1800

# Issue #966: by default, fetching a commodity that has no
# `--source` flag, no [price.mapping.X] entry, and no `price:`
# metadata is an error rather than a silent dispatch to
# `default_source`. This prevents currency codes (e.g. BAM) from
# being routed to a stock source and returning unrelated prices.
# Set this to true to opt back into the previous behavior.
# use_default_source = false

[price.mapping]
# Simple ticker mapping
BTC = "BTC-USD"

# Source-specific mapping
[price.mapping.ETH]
source = "coinbase"
ticker = "ETH"

# Per-commodity quote currency override (issue #952)
[price.mapping.AUD]
source = "ecb"
quote_currency = "EUR"  # quote AUD in EUR even when --currency is USD

# Fallback chain (bare source names — all use the parent ticker)
[price.mapping.VTI]
source = ["yahoo", "alphavantage"]

# Fallback chain with per-source tickers (issue #963).
# Use this when sources expect different ticker shapes for the same
# underlying instrument, e.g. a `GBP-EUR` pair ticker vs ecb-style `GBP`
# (`ecb` and `ratesapi` read both forms; see "bean-price source specs").
[price.mapping.GBP]
source = [
  { source = "ecbrates", ticker = "GBP-EUR" },
  { source = "ecb", ticker = "GBP" },
]
quote_currency = "EUR"

# Custom external command source
[price.sources.mybank]
type = "command"
command = ["python3", "/path/to/mybank-prices.py"]
```

## Examples

### Fetch Single Price

```bash
rledger price AAPL
```

### Historical Price

```bash
rledger price AAPL -d 2024-01-15
```

### Different Currency

```bash
rledger price EUR -c USD
```

### Cryptocurrency

```bash
rledger price BTC -s coinbase
# or with Yahoo mapping
rledger price BTC -m "BTC:BTC-USD"
```

### All Commodities from Ledger

```bash
rledger price -f ledger.beancount -b
```

### Debugging Discovery (Dry Run)

Print what would be fetched without making any network calls. Each line shows the resolved `(symbol, quote_currency, date, source(s)/ticker(s))`:

```bash
rledger price -f ledger.beancount -n
# AAPL /USD @ today yahoo(AAPL)
# GBP  /EUR @ today ecbrates(GBP-EUR), ecb(GBP)
# SAP  /EUR @ today yahoo(SAP.DE)
```

### Re-fetch Existing Prices (`--clobber`)

By default, `rledger price -f` skips fetching for `(symbol, currency, date)` tuples that already have a `price` directive in the file (matches `bean-price`). Pass `--clobber` to fetch them anyway — the new directives can then replace the old ones in your file:

```bash
rledger price -f ledger.beancount --clobber -b > prices.beancount
```

### Append to Price File

```bash
rledger price -f ledger.beancount -b >> prices.beancount
```

### Daily Price Update Script

```bash
#!/bin/bash
rledger price -f ledger.beancount -b >> prices.beancount
```

Run with cron:

```cron
0 18 * * 1-5 /path/to/update-prices.sh
```

## Differences from `bean-price`

Commodity discovery is exercised against `bean-price` directly via the differential harness in `crates/rustledger/tests/bean_price_compat.rs` (asserts the `(symbol, quote_currency)` set matches). Source-resolution / fallback-chain behavior is not yet covered by the harness — it relies on code inspection plus the unit tests in `price_cmd.rs`. Known intentional divergences:

| Area | rledger | bean-price | Reason |
|---|---|---|---|
| Default discovery | strict: only commodities with `price:`/`quote_currency:` metadata that you currently hold | same since #965 | matches upstream after #962 fix |
| `--undeclared` | walks `commodity` directives **and** transactions; applies a ticker-shape heuristic to the transaction-derived set (rejects lowercase/long names; 3-letter uppercase codes still pass) | walks transactions only, no shape filter | shape filter excludes typo-shaped names like `Vanguard`; does NOT exclude ISO currency codes (#962 is the strict-default protection, not this filter) |
| Verbose output | plain `Fetching prices for: [...]` and `{symbol}: cached (source: …)` lines on stderr | Python `logging`-style `INFO: Fetching …` lines with module prefixes | rledger writes for a human reader, not for log aggregation; doubling `-v` is not currently supported |
| `--no-cache` | disables the rledger disk cache (single TTL across all sources) | `--no-cache` plus per-source cache config | rledger's cache is global; per-source config is not currently exposed |

Suggesting alignment? File an issue against the audit umbrella in #967.

## See Also

- [Common Queries](../guides/common-queries.md) - Querying prices
