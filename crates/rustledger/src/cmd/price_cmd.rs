//! Price fetching command for rustledger.
//!
//! Fetches current prices for commodities from configurable online sources.

use crate::cmd::completions::ShellType;
use crate::cmd::messages::Messages;
use crate::cmd::price::discovery::{DiscoveredCommodity, discover_symbols_with_warnings};
use crate::cmd::price::sources::PriceSource;
use crate::cmd::price::{PriceRequest, PriceSourceRegistry};
use crate::cmd::report_cmd::{Diagnostic, Diagnostics};
use crate::config::{CommodityMapping, PriceConfig};
use anyhow::{Context, Result};
use clap::Parser;
use rustledger_core::NaiveDate;
use rustledger_loader::LoadOptions;
use std::collections::{HashMap, HashSet};
use std::io::{self, Write};
use std::path::PathBuf;
use std::time::Duration;

/// Fetch current prices for commodities.
#[derive(Parser, Debug)]
#[command(name = "price", about = "Fetch current prices for commodities")]
pub struct Args {
    /// Generate shell completions for the specified shell.
    #[arg(long, value_name = "SHELL", hide = true)]
    generate_completions: Option<ShellType>,

    /// Price command arguments.
    #[command(flatten)]
    pub price_args: PriceArgs,
}

/// Price-specific arguments.
#[derive(Parser, Debug)]
pub struct PriceArgs {
    /// Beancount file to read commodities from (optional).
    ///
    /// `-f` is `--file` here, where the other commands use it for
    /// `--format`: `price` has no `--format` (`-b` selects Beancount output).
    #[arg(short, long)]
    pub file: Option<PathBuf>,

    /// Specific commodity symbols to fetch (e.g., AAPL, MSFT).
    #[arg(value_name = "SYMBOL")]
    pub symbols: Vec<String>,

    /// Quote currency for price quotes. A quote currency a commodity's
    /// `price:` metadata, a config mapping or this flag declares labels the
    /// written price (#2731); with none of them, the request falls back to
    /// `USD` and the written price keeps the source's own word.
    #[arg(short = 'c', long)]
    pub currency: Option<String>,

    /// Date for prices (YYYY-MM-DD, defaults to today).
    #[arg(short, long)]
    pub date: Option<String>,

    /// Output as beancount price directives.
    #[arg(short = 'b', long)]
    pub beancount: bool,

    /// With `--beancount`, also record which source produced each quote as a
    /// `source:` metadata line on the generated price directive (opt-in
    /// provenance). Off by default to keep the bare, dedup-friendly bean-price
    /// line shape; the source is normally knowable from the commodity's
    /// `price:` declaration.
    #[arg(long, requires = "beancount")]
    pub source_meta: bool,

    /// Show verbose output.
    #[arg(short, long)]
    pub verbose: bool,

    /// Symbol mapping (e.g., VTI:VTI,BTC:BTC-USD).
    /// Maps commodity names to ticker symbols.
    #[arg(short = 'm', long, value_delimiter = ',')]
    pub mapping: Vec<String>,

    /// Use specific source (overrides mapping).
    #[arg(short = 's', long)]
    pub source: Option<String>,

    /// Use ad-hoc external command as source.
    /// The command receives the ticker as the first argument.
    #[arg(long, value_name = "CMD")]
    pub source_cmd: Option<String>,

    /// List configured sources and exit.
    #[arg(long)]
    pub list_sources: bool,

    /// Disable the price cache for this run.
    #[arg(long)]
    pub no_cache: bool,

    /// Clear the price cache before fetching.
    #[arg(long)]
    pub clear_cache: bool,

    /// Include commodities that aren't currently held (zero balance across
    /// all open balance-sheet accounts). Matches `bean-price --inactive`.
    /// Only meaningful with `-f`; ignored otherwise.
    #[arg(long, requires = "file")]
    pub inactive: bool,

    /// Also discover commodities that lack `price:`/`quote_currency:`
    /// metadata if their name looks like a ticker symbol (uppercase ASCII,
    /// digits, dashes, dots; ≤ 10 chars). Off by default — the strict
    /// default avoids spurious downloads for currency codes like `BAM`
    /// that happen to collide with stock tickers (issue #962). Note: not
    /// a 1:1 match for `bean-price --undeclared`, which walks transactions
    /// instead of `commodity` directives.
    /// Only meaningful with `-f`; ignored otherwise.
    #[arg(long, requires = "file")]
    pub undeclared: bool,

    /// Deprecated alias for `--inactive --undeclared`. Will be removed in
    /// a future release; prefer the granular flags. Hidden from help.
    #[arg(long, requires = "file", hide = true)]
    pub all_commodities: bool,

    /// Print the list of symbols and resolved (source, ticker, currency)
    /// tuples that would be fetched, then exit. No network calls.
    /// Matches `bean-price --dry-run`.
    #[arg(short = 'n', long)]
    pub dry_run: bool,

    /// Overwrite prices already present in the input file rather than
    /// skipping them. Matches `bean-price --clobber`. Only meaningful
    /// with `-f`; ignored otherwise.
    #[arg(short = 'C', long, requires = "file")]
    pub clobber: bool,

    /// Exit with status 1 if any requested price fetch ultimately fails.
    #[arg(long)]
    pub fail_on_fetch_error: bool,
}

/// An error that prevents the price command from running exits with status 2.
pub const ERROR_EXIT_CODE: u8 = 2;

/// Run the price command, writing fetched prices to stdout.
///
/// Thin wrapper over [`run_with_writer`] for the synchronous `rledger`
/// binary; `ag-rledger` calls `run_with_writer` with a buffer so the
/// emitted `price` directives can be captured into an envelope.
pub fn run(args: &PriceArgs, price_config: &PriceConfig) -> Result<u8> {
    let mut stdout = io::stdout().lock();
    run_with_writer(args, price_config, &mut stdout, None, &mut io::stderr())
}

/// The codes `price`'s warnings carry when the caller collects them as
/// records (`ag-rledger`'s `warnings`; see [`run_with_writer`]). `rledger`
/// prints the same warnings as lines, without the code.
pub mod warning_codes {
    /// A price could not be fetched; the message names the symbol and why.
    pub const PRICE_FETCH_FAILED: &str = "PRICE_FETCH_FAILED";
    /// A commodity's `price:` metadata could not be read, so it is skipped.
    pub const PRICE_METADATA_MALFORMED: &str = "PRICE_METADATA_MALFORMED";
    /// Nothing to fetch: no symbols were given and the ledger opts none in.
    pub const NO_SYMBOLS: &str = "NO_SYMBOLS";
    /// Why the ledger offered nothing to fetch, and the flag that would.
    pub const NO_SYMBOLS_HINT: &str = "NO_SYMBOLS_HINT";
    /// A deprecated flag was used.
    pub const FLAG_DEPRECATED: &str = "FLAG_DEPRECATED";
}

/// Dedup key for a `(symbol, quote-currency, date)` price identity:
/// both symbol and currency are uppercased so `rledger price aapl` and
/// `-c usd` match the ledger's grammar-uppercase commodities on every
/// comparison site — the self-referential skips are case-insensitive
/// for the same reason (rounds 3-4 deep review of #1803). The CACHE
/// key (`cache_key` in cache.rs) normalizes its currency segment the
/// same way but keeps the ticker raw — provider tickers can be
/// case-significant; see the paired comment there.
fn dedup_key(symbol: &str, currency: &str, date: NaiveDate) -> (String, String, NaiveDate) {
    (symbol.to_uppercase(), currency.to_uppercase(), date)
}

/// A hint for a `--file` that cannot be loaded and is named like an output
/// format: `rledger price -f json`, written by someone who expects `-f` to
/// be `--format` as in every other command. Empty otherwise.
///
/// `-f` stays `--file` on `price` (it has no `--format` to collide with,
/// and the docs have long taught `price -f ledger.beancount`), so the
/// mistake can only ever fail loudly here; this says why.
fn format_value_hint(file: &std::path::Path) -> &'static str {
    let named_like_a_format = file.to_str().is_some_and(|name| {
        ["text", "json", "csv", "beancount"]
            .iter()
            .any(|f| name.eq_ignore_ascii_case(f))
    });
    if named_like_a_format && !file.exists() {
        " (for `rledger price`, -f is --file, the ledger to read; there is no \
         --format, and -b/--beancount prints price directives)"
    } else {
        ""
    }
}

/// Run the price command, writing fetched prices / plans / source listings
/// to `out`.
///
/// The stdout-bound output (the `price` directives, `--dry-run` plan, and
/// `--list-sources` listing) goes to `out`. Progress goes to `err_out`,
/// which `rledger` points at stderr. Warnings (a failed fetch, malformed
/// `price:` metadata, nothing to fetch) go to `warnings` when one is given,
/// as records with a code from [`warning_codes`], and otherwise to `err_out`
/// as the lines `rledger` prints. `ag-rledger` passes both: on the process's
/// stderr, a symbol that failed to fetch left an `ok` envelope with that
/// price silently missing (#2546), and as prose in the envelope it had to be
/// parsed back out (#2566).
pub fn run_with_writer<W: Write>(
    args: &PriceArgs,
    price_config: &PriceConfig,
    out: &mut W,
    warnings: Option<&mut dyn Diagnostics>,
    err_out: &mut dyn Write,
) -> Result<u8> {
    use crate::cmd::price::cache::{PriceCache, cache_key};

    let err_out = &mut Messages::new(err_out, warnings);

    // Create the registry with config
    let registry = PriceSourceRegistry::new(price_config);

    // Handle --clear-cache (works even with --no-cache or cache_ttl=0)
    let cache_ttl = price_config.effective_cache_ttl();
    if args.clear_cache {
        let mut c = PriceCache::load(cache_ttl);
        c.clear();
        if args.verbose {
            let _ = writeln!(err_out, "Price cache cleared");
        }
    }

    // Initialize cache (if enabled)
    let cache_enabled = cache_ttl > 0 && !args.no_cache;
    let mut cache = if cache_enabled {
        Some(PriceCache::load(cache_ttl))
    } else {
        None
    };
    let mut fetch_failures = 0;

    // Handle --list-sources
    if args.list_sources {
        return list_sources(&registry, out).map(|()| 0);
    }

    // Build symbol mapping from CLI args
    let mut cli_mapping: HashMap<String, CommodityMapping> = HashMap::new();
    for mapping in &args.mapping {
        if let Some((from, to)) = mapping.split_once(':') {
            cli_mapping.insert(from.to_string(), CommodityMapping::Simple(to.to_string()));
        }
    }

    // Discover symbols from the ledger (if -f given) plus any CLI symbols.
    // The discovery layer handles `price:` / `quote_currency:` metadata and
    // the active-commodity filter, matching `bean-price` semantics
    // (issues #948, #962).
    if args.all_commodities {
        err_out.warn(
            warning_codes::FLAG_DEPRECATED,
            "`--all-commodities` is deprecated; use `--inactive --undeclared` instead. \
             It will be removed in a future release.",
        );
    }
    let effective_inactive = args.inactive || args.all_commodities;
    let effective_undeclared = args.undeclared || args.all_commodities;

    // Parse `--date` early so it can be threaded into discovery. Without
    // this, `--date 2020-01-01 -f file` would still use today's balances
    // for the active-commodity filter — wrong for historical fetches and
    // diverges from `bean-price`, which walks the file as-of `--date`.
    let date: Option<NaiveDate> = if let Some(ref d) = args.date {
        Some(
            d.parse::<NaiveDate>()
                .with_context(|| format!("Invalid date: {d}"))?,
        )
    } else {
        None
    };

    // Tuple keys for `--clobber`: every existing `price` directive in the file
    // identifies a (symbol, quote_currency, date) we should skip fetching for
    // unless `--clobber` is set. Built alongside discovery to avoid loading
    // the ledger twice.
    let (discovered, existing_prices): (
        HashMap<String, DiscoveredCommodity>,
        HashSet<(String, String, NaiveDate)>,
    ) = if let Some(ref file) = args.file {
        // A missing ledger is the error every command gives it, which
        // `rledger` exits 2 for (#3240), not a failed load.
        crate::cmd::InputNotFound::check(file).with_context(|| {
            format!(
                "failed to load {} for symbol discovery{}",
                file.display(),
                format_value_hint(file)
            )
        })?;
        // Load with booking so interpolated postings (units missing in source,
        // filled in by the booking engine) get explicit amounts. Without this,
        // the active-commodity check at `discovery::active_commodities` would
        // miss the held side of any auto-balanced posting and could mark
        // currently-held commodities as inactive.
        let opts = LoadOptions {
            // Skip plugins / validation here: discovery only cares about
            // booked postings, and plugin/validation failures shouldn't
            // block fetching prices on an otherwise-loadable file.
            run_plugins: false,
            validate: false,
            ..LoadOptions::default()
        };
        let ledger = rustledger_loader::load(file, &opts).with_context(|| {
            format!(
                "failed to load {} for symbol discovery{}",
                file.display(),
                format_value_hint(file)
            )
        })?;
        let discovered = discover_symbols_with_warnings(
            &ledger.directives,
            &ledger.options,
            effective_inactive,
            effective_undeclared,
            date,
            &price_config.mapping,
            err_out,
        );
        let mut existing = HashSet::new();
        for spanned in &ledger.directives {
            if let rustledger_core::Directive::Price(p) = &spanned.value {
                existing.insert(dedup_key(
                    p.currency.as_str(),
                    p.amount.currency.as_str(),
                    p.date,
                ));
            }
        }
        (discovered, existing)
    } else {
        (HashMap::new(), HashSet::new())
    };

    // Stable order: alphabetical by symbol so output is deterministic across
    // runs (the underlying discovery uses a HashMap). Symbols come from
    // both file-based discovery and explicit CLI args; we union them, but
    // remember which set each symbol belongs to so the explicit-fetch
    // path (#966) only fires for CLI-only symbols (file-discovered
    // commodities have already passed through metadata- or `--undeclared`-
    // based opt-in checks).
    let mut symbols_to_fetch: Vec<String> = discovered.keys().cloned().collect();
    for s in &args.symbols {
        if !discovered.contains_key(s) {
            symbols_to_fetch.push(s.clone());
        }
    }
    symbols_to_fetch.sort();
    // Dedup repeated CLI args (e.g. `rledger price AAPL AAPL`) so we
    // don't fetch the same symbol twice.
    symbols_to_fetch.dedup();

    if symbols_to_fetch.is_empty() {
        // Not prefixed `warning:` on the terminal, as before; still a
        // warning to an agent, whose `ok` envelope is otherwise empty.
        let unprefixed = |err_out: &mut Messages<'_>, code: &str, text: &str| {
            err_out.emit_as(
                Diagnostic {
                    code: Some(code.to_string()),
                    ..Diagnostic::message(text)
                },
                text,
            );
        };
        unprefixed(
            err_out,
            warning_codes::NO_SYMBOLS,
            "No symbols to fetch. Provide symbols as arguments or use -f with a beancount file.",
        );
        if args.file.is_some() {
            if !effective_undeclared {
                unprefixed(
                    err_out,
                    warning_codes::NO_SYMBOLS_HINT,
                    "Hint: only commodities with `price:` or `quote_currency:` metadata are \
                     fetched by default. Pass --undeclared to also include ticker-shaped names.",
                );
            }
            if !effective_inactive {
                unprefixed(
                    err_out,
                    warning_codes::NO_SYMBOLS_HINT,
                    "Hint: only commodities currently held are fetched by default. \
                     Pass --inactive to include those with zero balance.",
                );
            }
        }
        return Ok(0);
    }

    if args.verbose {
        let _ = writeln!(err_out, "Fetching prices for: {symbols_to_fetch:?}");
    }

    let combined_mapping = build_combined_mapping(&price_config.mapping, &discovered, &cli_mapping);

    if args.dry_run {
        return dump_fetch_plan(
            out,
            args,
            &symbols_to_fetch,
            &discovered,
            &price_config.mapping,
            &combined_mapping,
            &existing_prices,
            price_config.effective_default_source(),
            price_config.effective_use_default_source(),
            date,
        )
        .map(|()| 0);
    }

    // Handle --source-cmd (ad-hoc external command)
    // This is placed after symbol discovery so -f flag works with --source-cmd
    if let Some(cmd) = &args.source_cmd {
        run_with_external_command(
            args,
            cmd,
            &symbols_to_fetch,
            date,
            price_config,
            &discovered,
            &existing_prices,
            out,
            err_out,
            &mut fetch_failures,
        )?;
        return Ok(u8::from(args.fail_on_fetch_error && fetch_failures > 0));
    }

    // Fetch prices
    let source_name_for_cache = args
        .source
        .as_deref()
        .unwrap_or(price_config.effective_default_source());

    for symbol in &symbols_to_fetch {
        // Expand to one fetch per declared quote currency. A commodity with
        // `price: "USD:yahoo/AAPL CAD:google/AAPL"` produces two fetches
        // (matches bean-price's one-job-per-(base, quote) behavior). Single-
        // quote and CLI-only symbols collapse to one entry via the legacy
        // resolve_quote_currency path. The third field is whether anything
        // declared the quote (see `resolve_quote_currency`): a declared quote
        // labels the written price (#2731), an undeclared one does not.
        let per_quote_jobs: Vec<(String, Option<CommodityMapping>, bool)> = discovered
            .get(symbol)
            .filter(|info| !info.quote_specs.is_empty())
            .map_or_else(
                || {
                    let (qc, declared) = resolve_quote_currency(
                        symbol,
                        &discovered,
                        &price_config.mapping,
                        args.currency.as_deref(),
                    );
                    vec![(qc, None, declared)]
                },
                |info| {
                    info.quote_specs
                        .iter()
                        .map(|qs| (qs.quote_currency.clone(), qs.mapping.clone(), true))
                        .collect()
                },
            );

        for (effective_currency, per_spec_mapping, quote_declared) in per_quote_jobs {
            // A commodity is never priced in itself. Skip self-referential
            // (base == quote) jobs — these arise when `--undeclared` picks up
            // the operating/quote currency (e.g. USD held as cash, or seen as a
            // cost currency) as a base candidate, whose resolved quote is then
            // itself. bean-price never fetches a currency against itself; left
            // unfiltered this emits a nonsensical `price USD … USD` directive.
            // Case-insensitive: the dispatch's identity arm matches
            // case-insensitively too, so a `-c usd` run would otherwise
            // slip past this skip and emit the self-pair anyway (round-2
            // deep review of #1803).
            if effective_currency.eq_ignore_ascii_case(symbol) {
                continue;
            }
            // --clobber: pre-fetch skip when an explicit `price` directive for
            // (symbol, effective_currency, requested_date) already exists. Avoids
            // round-tripping through the source for the common case where the
            // user re-runs `rledger price -f` and wants idempotent output.
            if !args.clobber {
                let fetch_date = date.unwrap_or_else(|| jiff::ZonedDateTime::now().date());
                if existing_prices.contains(&dedup_key(symbol, &effective_currency, fetch_date)) {
                    if args.verbose {
                        let _ = writeln!(
                            err_out,
                            "{symbol}: skipped (existing price for {fetch_date} {effective_currency}; pass --clobber to refetch)"
                        );
                    }
                    continue;
                }
            }

            // Check cache first
            let key = cache_key(source_name_for_cache, symbol, &effective_currency, date);
            if let Some(ref c) = cache
                && let Some(cached) = c.get(&key)
            {
                // Same post-fetch dedup we apply to fresh fetches: the cached
                // response carries the source's actual date, which can differ
                // from `date` (e.g. ECB on weekends). Without this, a "latest"
                // price cached on Friday would re-emit the Friday `price`
                // directive on Saturday and Sunday runs. The currency is the
                // one the directive would carry — the declared quote when one
                // was declared (#2731), the source's own word otherwise — as
                // the pre-fetch dedup above already keys on the request's.
                let label_currency = if quote_declared {
                    effective_currency.as_str()
                } else {
                    cached.currency.as_str()
                };
                if !args.clobber
                    && existing_prices.contains(&dedup_key(symbol, label_currency, cached.date))
                {
                    if args.verbose {
                        let _ = writeln!(
                            err_out,
                            "{symbol}: skipped from cache (cached date {} {} matches existing directive)",
                            cached.date, label_currency
                        );
                    }
                    continue;
                }
                if args.verbose {
                    let _ = writeln!(err_out, "{symbol}: cached (source: {})", cached.source);
                }
                emit_price(
                    out,
                    err_out,
                    args,
                    symbol,
                    &cached,
                    quote_declared.then_some(effective_currency.as_str()),
                    &mut fetch_failures,
                )?;
                continue;
            }

            // Per-quote source mapping (multi-currency `price:` metadata) overrides
            // the merged combined_mapping for this single fetch. Borrow the merged
            // mapping in the common (single-quote) case; only allocate a one-shot
            // override map when a per-spec mapping is present. The Cow keeps the
            // hot-path zero-alloc on large ledgers.
            // A per-spec mapping is read from `price:` metadata, bean-price's
            // source-spec grammar, where a leading `^` inverts (#2866).
            let from_spec = per_spec_mapping.is_some();
            let fetch_mapping: std::borrow::Cow<'_, HashMap<String, CommodityMapping>> =
                if let Some(m) = per_spec_mapping {
                    let mut m1 = combined_mapping.clone();
                    m1.insert(symbol.clone(), m);
                    std::borrow::Cow::Owned(m1)
                } else {
                    std::borrow::Cow::Borrowed(&combined_mapping)
                };

            // Fetch from network. `--source` and every mapping not read
            // from `price:` metadata keep their tickers verbatim (Yahoo's
            // `^GSPC`).
            let result = if let Some(source_name) = &args.source {
                fetch_with_source(&registry, source_name, symbol, &effective_currency, date)
            } else if from_spec {
                registry.fetch_price_for_spec(
                    symbol,
                    &effective_currency,
                    date,
                    fetch_mapping.as_ref(),
                )
            } else {
                registry.fetch_price(symbol, &effective_currency, date, fetch_mapping.as_ref())
            };

            match result {
                Ok(response) => {
                    // Never cache a response dated AFTER its key date: a
                    // dated key holding a later-dated quote is incoherent,
                    // and the settled-cache rule (key day < fetch day →
                    // immortal) would freeze a midnight-race live quote as
                    // day D's price of record (round-4 deep review of
                    // #1803). The response itself is still emitted.
                    let cacheable = date.is_none_or(|d| response.date <= d);
                    if let Some(ref mut c) = cache
                        && cacheable
                    {
                        // Use the actual source that responded (may differ from
                        // default due to fallback chains)
                        let actual_key =
                            cache_key(&response.source, symbol, &effective_currency, date);
                        c.insert(&actual_key, &response);
                        // Also store under the default source key for fast lookup.
                        // Trade-off: if a user later changes their `price:`
                        // source for (symbol, currency) — e.g. yahoo→google —
                        // a settled historical-date lookup (no TTL) under the
                        // global default key will return the OLD source's
                        // payload until the user runs `--clear-cache`. Latest
                        // and today-dated lookups are protected by the TTL
                        // (see `PriceCache::get`). Documented limitation;
                        // honors the perf goal of not re-attempting
                        // failed-fallback sources on every run.
                        if actual_key != key {
                            c.insert(&key, &response);
                        }
                    }
                    // Post-fetch --clobber re-check: the source's *returned* date
                    // may differ from the requested date (ECB returns the last
                    // published business day on weekends; JSON/beancount source-cmd
                    // output can carry its own date). The pre-fetch skip uses the
                    // requested date, so duplicates can still slip through. Re-check
                    // here against the actual response date. The currency is the
                    // one the directive would carry — the declared quote when one
                    // was declared (#2731), the source's own word otherwise — so
                    // it matches the existing directives' own labels.
                    let label_currency = if quote_declared {
                        effective_currency.as_str()
                    } else {
                        response.currency.as_str()
                    };
                    if !args.clobber
                        && existing_prices.contains(&dedup_key(
                            symbol,
                            label_currency,
                            response.date,
                        ))
                    {
                        if args.verbose {
                            let _ = writeln!(
                                err_out,
                                "{symbol}: skipped after fetch (response dated {} {} matches existing directive)",
                                response.date, label_currency
                            );
                        }
                        continue;
                    }
                    emit_price(
                        out,
                        err_out,
                        args,
                        symbol,
                        &response,
                        quote_declared.then_some(effective_currency.as_str()),
                        &mut fetch_failures,
                    )?;
                }
                Err(e) => fetch_failed(err_out, args.verbose, symbol, &e, &mut fetch_failures),
            }
        }
    }

    // Save cache to disk
    if let Some(ref mut c) = cache {
        c.save();
    }

    Ok(u8::from(args.fail_on_fetch_error && fetch_failures > 0))
}

/// Build the merged commodity-to-source mapping used during fetch.
///
/// Precedence (high to low):
/// 1. CLI `--mapping <SYMBOL>:<TICKER>` (always wins).
/// 2. Discovered `price:` metadata on a commodity directive.
/// 3. Config-file `[price.mapping.X]` entries (preserved when discovery
///    found the same commodity but only via `quote_currency:` /
///    `--undeclared` — i.e. `info.mapping = None`).
/// 4. Synthesized `Simple(symbol)` for file-discovered commodities that
///    opt in via `quote_currency:` only or matched `--undeclared` and
///    have no config entry. Without this, `resolve_mapping` would fire
///    the #966 explicit-source-required error and break those flows.
///
/// CLI-only symbols (in `args.symbols` but not in `discovered`) are
/// intentionally NOT auto-mapped — they hit `resolve_mapping`'s error
/// path unless the user passed `--source`, `--mapping`, or set
/// `[price] use_default_source = true`. That's the #966 fix.
fn build_combined_mapping(
    config_mapping: &HashMap<String, CommodityMapping>,
    discovered: &HashMap<String, DiscoveredCommodity>,
    cli_mapping: &HashMap<String, CommodityMapping>,
) -> HashMap<String, CommodityMapping> {
    let mut combined = config_mapping.clone();
    for (symbol, info) in discovered {
        if let Some(m) = &info.mapping {
            // Discovered metadata explicitly named a source — overrides
            // any config entry for the same symbol.
            combined.insert(symbol.clone(), m.clone());
        } else {
            // No source spec from metadata. Synthesize a default-source
            // mapping ONLY if the config doesn't already cover this
            // symbol — otherwise we'd silently overwrite a deliberate
            // `[price.mapping.X]` block with a Simple default-source
            // dispatch.
            combined
                .entry(symbol.clone())
                .or_insert_with(|| CommodityMapping::Simple(symbol.clone()));
        }
    }
    for (k, v) in cli_mapping {
        combined.insert(k.clone(), v.clone());
    }
    combined
}

/// Resolve the effective quote currency for a single symbol, and whether
/// anything declared it.
///
/// Precedence (high to low), per issue #952:
/// 1. `quote_currency:` metadata on the commodity directive (or the first
///    `price:` entry's quote currency), captured by `discovery` at load time
/// 2. `quote_currency = "..."` in the `[price.mapping.X]` config-file block
/// 3. The global `--currency` flag
///
/// The `bool` is `true` when one of those declared the quote — a claim about
/// the unit the number is in, which labels the written price (#2731). With
/// none of them the request falls back to `USD` (`false`): a request default,
/// not a claim, so the written price keeps the source's own word, as it did
/// before #2731.
fn resolve_quote_currency(
    symbol: &str,
    discovered: &HashMap<String, DiscoveredCommodity>,
    mapping: &HashMap<String, CommodityMapping>,
    default_currency: Option<&str>,
) -> (String, bool) {
    if let Some(c) = discovered
        .get(symbol)
        .and_then(|d| d.quote_currency.as_deref())
    {
        return (c.to_string(), true);
    }
    if let Some(CommodityMapping::Detailed(d)) = mapping.get(symbol)
        && let Some(c) = &d.quote_currency
    {
        return (c.clone(), true);
    }
    match default_currency {
        Some(c) => (c.to_string(), true),
        None => ("USD".to_string(), false),
    }
}

/// Fetch a price using a specific source.
fn fetch_with_source(
    registry: &PriceSourceRegistry,
    source_name: &str,
    ticker: &str,
    currency: &str,
    date: Option<NaiveDate>,
) -> Result<crate::cmd::price::PriceResponse> {
    let source = registry
        .get(source_name)
        .with_context(|| format!("Unknown source: {source_name}"))?;

    let request = PriceRequest {
        ticker: ticker.to_string(),
        currency: currency.to_string(),
        date,
    };

    source.fetch_price(&request)
}

/// Print the resolved fetch plan for `--dry-run`. One line per symbol:
///   `<symbol> /<currency> @ <date> <source>(<ticker>)[, <source>(<ticker>)...]`
/// Symbols whose `(symbol, currency, date)` is already in `existing_prices`
/// are annotated `skip: existing` (matching the real run's `--clobber` gate)
/// unless `--clobber` is set.
#[allow(clippy::too_many_arguments)]
fn dump_fetch_plan(
    handle: &mut impl Write,
    args: &PriceArgs,
    symbols: &[String],
    discovered: &HashMap<String, DiscoveredCommodity>,
    config_mapping: &HashMap<String, CommodityMapping>,
    combined_mapping: &HashMap<String, CommodityMapping>,
    existing_prices: &HashSet<(String, String, NaiveDate)>,
    default_source: &str,
    use_default_source: bool,
    date: Option<NaiveDate>,
) -> Result<()> {
    let date_str = date.map_or_else(|| "today".to_string(), |d| d.to_string());
    let fetch_date = date.unwrap_or_else(|| jiff::ZonedDateTime::now().date());

    for symbol in symbols {
        // Expand to one row per quote currency, matching the network
        // and source-cmd paths. Each row dumps the attempts that quote spec
        // would produce. The plan shows the request's quote currency (what
        // the fetch asks for); the written label is `emit_price`'s business
        // (#2731), so the declared flag does not appear here.
        let per_quote_jobs: Vec<(String, Option<CommodityMapping>)> = discovered
            .get(symbol)
            .filter(|info| !info.quote_specs.is_empty())
            .map_or_else(
                || {
                    let (qc, _declared) = resolve_quote_currency(
                        symbol,
                        discovered,
                        config_mapping,
                        args.currency.as_deref(),
                    );
                    vec![(qc, None)]
                },
                |info| {
                    info.quote_specs
                        .iter()
                        .map(|qs| (qs.quote_currency.clone(), qs.mapping.clone()))
                        .collect()
                },
            );

        for (currency, per_spec_mapping) in per_quote_jobs {
            // Skip self-referential (base == quote) jobs so `--dry-run` matches
            // the fetch path: a commodity is never priced in itself. See the
            // identical guard in the fetch loop above — case-insensitive like
            // it, or dry-run would plan fetches the real run skips (round-3
            // deep review of #1803).
            if currency.eq_ignore_ascii_case(symbol) {
                continue;
            }
            // Apply the per-spec mapping override so describe_attempts shows
            // the source/ticker that *this* quote will actually use, not
            // whatever happened to win first-spec precedence in
            // combined_mapping. Borrow when no override (common case);
            // only allocate when we have to install a per-spec mapping.
            let attempts_mapping: std::borrow::Cow<'_, HashMap<String, CommodityMapping>> =
                if let Some(m) = per_spec_mapping {
                    let mut m1 = combined_mapping.clone();
                    m1.insert(symbol.clone(), m);
                    std::borrow::Cow::Owned(m1)
                } else {
                    std::borrow::Cow::Borrowed(combined_mapping)
                };

            // --source and --source-cmd bypass the mapping entirely.
            let mut attempts: Vec<(String, String)> = if args.source_cmd.is_some() {
                vec![("source-cmd".to_string(), symbol.clone())]
            } else if let Some(s) = &args.source {
                vec![(s.clone(), symbol.clone())]
            } else {
                describe_attempts(symbol, attempts_mapping.as_ref(), default_source)
            };
            // Mirror the runtime fallback: with `use_default_source = true`, a
            // CLI-only symbol that isn't in any mapping still goes to
            // `default_source` rather than erroring. Without this, dry-run
            // disagrees with the actual fetch plan for users who opted back
            // into default-source dispatch.
            if attempts.is_empty()
                && use_default_source
                && args.source_cmd.is_none()
                && args.source.is_none()
            {
                attempts.push((default_source.to_string(), symbol.clone()));
            }

            let attempts_str = if attempts.is_empty() {
                "<unmapped>".to_string()
            } else {
                attempts
                    .iter()
                    .map(|(s, t)| format!("{s}({t})"))
                    .collect::<Vec<_>>()
                    .join(", ")
            };

            let skipped = !args.clobber
                && existing_prices.contains(&dedup_key(symbol, &currency, fetch_date));
            let suffix = if skipped {
                "  [skip: existing price]"
            } else {
                ""
            };

            writeln!(
                handle,
                "{symbol} /{currency} @ {date_str} {attempts_str}{suffix}"
            )?;
        }
    }
    Ok(())
}

/// Walk a `CommodityMapping` into the ordered list of (source, ticker) pairs
/// the registry would attempt. Used by `dump_fetch_plan`. `Simple` mappings
/// resolve their source name to the configured default (e.g. `yahoo`) so the
/// dump shows what will actually run, not the placeholder string `default`.
fn describe_attempts(
    symbol: &str,
    combined_mapping: &HashMap<String, CommodityMapping>,
    default_source: &str,
) -> Vec<(String, String)> {
    use crate::config::SourceRef;
    let Some(m) = combined_mapping.get(symbol) else {
        return Vec::new();
    };
    match m {
        CommodityMapping::Simple(ticker) => {
            vec![(default_source.to_string(), ticker.clone())]
        }
        CommodityMapping::Detailed(d) => {
            let parent_ticker = d.ticker.as_deref().unwrap_or(symbol);
            match &d.source {
                SourceRef::Single(s) => vec![(s.clone(), parent_ticker.to_string())],
                SourceRef::Fallback(entries) => entries
                    .iter()
                    .map(|e| match e {
                        crate::config::FallbackEntry::Name(s) => {
                            (s.clone(), parent_ticker.to_string())
                        }
                        crate::config::FallbackEntry::Detailed(fd) => (
                            fd.source.clone(),
                            fd.ticker
                                .clone()
                                .unwrap_or_else(|| parent_ticker.to_string()),
                        ),
                    })
                    .collect(),
            }
        }
    }
}

/// Units whose spellings differ only as a major differs from its subunit,
/// where a price source picks one spelling and the `price:` label another
/// (#2731). Yahoo labels a London pence quote `GBp` on its historical
/// endpoint and `GBP` on its latest — both endpoints return pence numbers —
/// and pence/cents quotes elsewhere get the same treatment (`ZAc`, `ILA`).
/// The map names a family, not a conversion: its members differ in scale and
/// the number is written unchanged whatever the family says, since the
/// declared quote currency is the caller's claim about the number's unit, as
/// in bean-price. A user who declares `GBP` on a pence feed gets a pounds
/// label on pence numbers, exactly as bean-price writes it.
const UNIT_FAMILIES: &[&[&str]] = &[&["GBP", "GBp", "GBX"], &["ZAR", "ZAc"], &["ILS", "ILA"]];

/// Whether `a` and `b` name units of one [`UNIT_FAMILIES`] family.
fn same_unit_family(a: &str, b: &str) -> bool {
    UNIT_FAMILIES
        .iter()
        .any(|family| family.contains(&a) && family.contains(&b))
}

/// The declaration, not the source, named a currency that is no commodity
/// (#2731): name it as the problem, with what the source said for contrast,
/// or the message points the user at the wrong thing.
fn invalid_declared_err(declared: &str, src: &str) -> anyhow::Error {
    anyhow::anyhow!(
        "the declared quote currency {declared:?} is not a valid beancount commodity \
         (commodities are upper-case, like `USD` or `EUR`); the source returned {src:?}; \
         no price directive was written"
    )
}

/// The currency the written price is labeled with (#2731).
///
/// The quote currency the pair declared (`price: "GBX:yahoo/BNZL.L"`, or
/// `--currency`) labels the price, as bean-price writes it, whatever the
/// source calls the unit. Yahoo's `GBp` and `GBP` both label pence numbers,
/// on the two endpoints of the same ticker, and the declared `GBX` is right
/// for both; the source's word is a sanity check, not the label:
///
/// - a source currency that matches the declared one exactly, or is in its
///   [`UNIT_FAMILIES`] family, is accepted and the declared one labels the
///   price, the number unchanged (no scale is applied);
/// - a currency that is not a beancount commodity and names no family member
///   is the #2715 refusal, naming the source;
/// - a valid commodity from another family (`EUR` for a `GBX:` pair) is a
///   mismatch to refuse, not relabel: the source answered with something
///   other than the pair that was asked for.
///
/// The family check is deliberately NOT a validity check of its own: a
/// same-family spelling (`GBP`/`GBp` for `GBX`) is accepted even though it
/// is no commodity — the label is the declaration's, and
/// [`check_beancount_currency`] then judges that. Outside the family, an
/// invalid source word is the #2715 source refusal, an invalid declaration
/// is named as the declaration ([`invalid_declared_err`]), and two valid
/// commodities that are not one family are a mismatch to refuse.
fn price_label(response: &crate::cmd::price::PriceResponse, declared: &str) -> Result<String> {
    let src = response.currency.as_str();
    if src == declared || same_unit_family(src, declared) {
        return Ok(declared.to_string());
    }
    if !rustledger_parser::is_valid_currency(src) {
        anyhow::bail!(
            "price source `{}` returned the currency {src:?}, which is not a valid \
             beancount commodity (commodities are upper-case, like `USD` or `EUR`); \
             no price directive was written",
            response.source
        );
    }
    if !rustledger_parser::is_valid_currency(declared) {
        return Err(invalid_declared_err(declared, src));
    }
    anyhow::bail!(
        "price source `{}` returned a price in {src} for the {declared} pair; \
         refusing to label it {declared} (no price directive was written)",
        response.source
    );
}

/// Refuse a currency `rledger price -b` cannot write as a beancount
/// commodity, naming where it came from (#2715).
///
/// The label goes into ledger text verbatim, so one with a space, a quote, a
/// newline, a control character or lower case would write a line that does
/// not parse, or that parses as something else (`USD\n2024-01-01 open ...`).
/// It is checked against the parser's own commodity rule. The number needs no
/// check: it is a `Decimal`, whose `Display` is always a plain decimal the
/// grammar reads (no exponent, no grouping).
///
/// Only the beancount form is checked: the plain `SYMBOL: price CURRENCY`
/// form is display, not ledger text.
/// Judge the label a `-b` directive would carry. The message names whatever
/// produced the label: the source when nothing declared the quote (the
/// label is then the source's own word), the declaration when one did (the
/// label is then the declaration's, exact or family-relabeled), so a bad
/// `--currency GBp` is never reported as the source's fault.
fn check_beancount_currency(
    currency: &str,
    response: &crate::cmd::price::PriceResponse,
    declared: Option<&str>,
) -> Result<()> {
    if !rustledger_parser::is_valid_currency(currency) {
        if let Some(declared) = declared {
            return Err(invalid_declared_err(declared, &response.currency));
        }
        anyhow::bail!(
            "price source `{}` returned the currency {currency:?}, which is not a valid \
             beancount commodity (commodities are upper-case, like `USD` or `EUR`); \
             no price directive was written",
            response.source
        );
    }
    Ok(())
}

/// Write `response` as `rledger price` prints it, or report why it cannot
/// be written as a beancount `price` directive (see [`price_label`] and
/// [`check_beancount_currency`]) the way a failed fetch is reported.
///
/// `declared` is the quote currency the pair declared, when one was (see
/// [`resolve_quote_currency`]); `None` means nothing did, and the written
/// price keeps the source's own word, as it did before #2731.
fn emit_price(
    handle: &mut impl Write,
    err_out: &mut Messages<'_>,
    args: &PriceArgs,
    symbol: &str,
    response: &crate::cmd::price::PriceResponse,
    declared: Option<&str>,
    fetch_failures: &mut usize,
) -> Result<()> {
    // The label rule is the ledger text's: only `-b` output is labeled with
    // the declared quote. The plain form is display and keeps printing the
    // source's own word, unchecked, as #2715 documented (#2720's contract).
    let label = if args.beancount
        && let Some(declared) = declared
    {
        match price_label(response, declared) {
            Ok(label) => label,
            Err(e) => {
                fetch_failed(err_out, args.verbose, symbol, &e, fetch_failures);
                return Ok(());
            }
        }
    } else {
        response.currency.clone()
    };
    if args.beancount
        && let Err(e) = check_beancount_currency(&label, response, declared)
    {
        fetch_failed(err_out, args.verbose, symbol, &e, fetch_failures);
        return Ok(());
    }
    write_price(
        handle,
        symbol,
        response,
        &label,
        args.beancount,
        args.source_meta,
    )
}

/// Write a price response to the output, labeled with `label`: the declared
/// quote currency [`price_label`] resolved in the beancount form, the
/// source's own word in the plain display form.
fn write_price(
    handle: &mut impl Write,
    symbol: &str,
    response: &crate::cmd::price::PriceResponse,
    label: &str,
    beancount: bool,
    source_meta: bool,
) -> Result<()> {
    if beancount {
        let date_str = response.date.to_string();
        // The emitted commodity must be valid beancount: uppercase the
        // symbol like dedup_key does, or `rledger price aapl -b` writes
        // a lowercase commodity the grammar rejects (round-5 deep
        // review of #1803). The plain (non-beancount) format below
        // keeps the user's casing — it is display, not ledger syntax.
        writeln!(
            handle,
            "{date_str} price {} {} {}",
            symbol.to_uppercase(),
            response.price,
            label
        )?;
        // Opt-in provenance (see PriceArgs::source_meta): record the fetching
        // source as beancount metadata on the directive. Off by default so the
        // bare bean-price line shape is preserved.
        if source_meta {
            // Escaped: a `--source-cmd` source is named after its program,
            // whose file name may hold a quote or a backslash.
            writeln!(
                handle,
                "  source: \"{}\"",
                rustledger_core::format::escape_string(&response.source)
            )?;
        }
    } else {
        // Display, not ledger text: the label is the price source's word
        // here, so it is escaped like any untrusted text on a terminal
        // (#2538).
        writeln!(
            handle,
            "{symbol}: {} {}",
            response.price,
            rustledger_plugin::escape_untrusted_line(label)
        )?;
    }
    Ok(())
}

/// Report a price that could not be fetched: `Error fetching ...` with
/// `--verbose`, else a `; Failed to fetch ...` comment line, as `rledger`
/// has always printed it; a coded record for a caller collecting warnings.
/// Each form carries the whole cause chain (`{e:#}`), so a timeout or the
/// provider's error body shows, not only the outermost context.
fn fetch_failed(
    err_out: &mut Messages<'_>,
    verbose: bool,
    symbol: &str,
    e: &dyn std::fmt::Display,
    fetch_failures: &mut usize,
) {
    *fetch_failures += 1;
    let diagnostic = Diagnostic {
        code: Some(warning_codes::PRICE_FETCH_FAILED.to_string()),
        ..Diagnostic::message(format!("Failed to fetch {symbol}: {e:#}"))
    };
    if verbose {
        err_out.emit_as(diagnostic, format_args!("Error fetching {symbol}: {e:#}"));
    } else {
        err_out.emit_as(
            diagnostic,
            format_args!("; Failed to fetch {symbol}: {e:#}"),
        );
    }
}

/// Run with an ad-hoc external command.
// Nine: the eighth and ninth are the two output sinks (`handle` for prices,
// `err_out` for fetch errors), which a struct would only rename.
#[allow(clippy::too_many_arguments)]
fn run_with_external_command<W: Write>(
    args: &PriceArgs,
    cmd: &str,
    symbols: &[String],
    date: Option<NaiveDate>,
    price_config: &PriceConfig,
    discovered: &HashMap<String, DiscoveredCommodity>,
    existing_prices: &HashSet<(String, String, NaiveDate)>,
    handle: &mut W,
    err_out: &mut Messages<'_>,
    fetch_failures: &mut usize,
) -> Result<()> {
    use crate::cmd::price::external::ExternalCommandSource;

    // Parse the command string into parts
    let command_parts: Vec<String> =
        shell_words::split(cmd).with_context(|| format!("Failed to parse command: {cmd}"))?;

    if command_parts.is_empty() {
        anyhow::bail!("Empty command provided");
    }

    // Use config timeout instead of hardcoded value
    let timeout = Duration::from_secs(price_config.effective_timeout());
    let source = ExternalCommandSource::new(command_parts, timeout, HashMap::new());

    for symbol in symbols {
        // Expand to one fetch per quote currency, matching the network
        // path. Multi-currency `price:` metadata produces one request
        // per (base, quote) pair; single-quote and CLI-only symbols collapse
        // to one entry via resolve_quote_currency. The second field is
        // whether anything declared the quote (see `resolve_quote_currency`).
        let per_quote_currencies: Vec<(String, bool)> = discovered
            .get(symbol)
            .filter(|info| !info.quote_specs.is_empty())
            .map_or_else(
                || {
                    vec![resolve_quote_currency(
                        symbol,
                        discovered,
                        &price_config.mapping,
                        args.currency.as_deref(),
                    )]
                },
                |info| {
                    info.quote_specs
                        .iter()
                        .map(|qs| (qs.quote_currency.clone(), true))
                        .collect()
                },
            );

        for (effective_currency, quote_declared) in per_quote_currencies {
            // Skip self-referential (base == quote) jobs, same as the network
            // fetch and --dry-run paths: a commodity is never priced in itself
            // (guards against `--undeclared` picking up the operating/quote
            // currency as a base, which would emit a nonsensical `price USD …
            // USD` directive). Case-insensitive, matching the network path
            // and the dispatch's identity arm (round-2 review of #1803).
            if effective_currency.eq_ignore_ascii_case(symbol) {
                continue;
            }
            // --clobber: skip when an existing price for this (symbol, currency, date)
            // is already in the file. Same rule as the network fetch path.
            if !args.clobber {
                let fetch_date = date.unwrap_or_else(|| jiff::ZonedDateTime::now().date());
                if existing_prices.contains(&dedup_key(symbol, &effective_currency, fetch_date)) {
                    if args.verbose {
                        let _ = writeln!(
                            err_out,
                            "{symbol}: skipped (existing price for {fetch_date} {effective_currency}; pass --clobber to refetch)"
                        );
                    }
                    continue;
                }
            }

            let request = PriceRequest {
                ticker: symbol.clone(),
                currency: effective_currency.clone(),
                date,
            };

            match source.fetch_price(&request) {
                Ok(response) => {
                    // Post-fetch --clobber re-check: source-cmd output (JSON or
                    // beancount form) can carry its own date that differs from
                    // the requested date. Skip writing if the actual response
                    // duplicates an existing directive. The currency is the
                    // one the directive would carry — the declared quote when
                    // one was declared (#2731), the source's own word
                    // otherwise.
                    let label_currency = if quote_declared {
                        effective_currency.as_str()
                    } else {
                        response.currency.as_str()
                    };
                    if !args.clobber
                        && existing_prices.contains(&dedup_key(
                            symbol,
                            label_currency,
                            response.date,
                        ))
                    {
                        if args.verbose {
                            let _ = writeln!(
                                err_out,
                                "{symbol}: skipped after fetch (response dated {} {} matches existing directive)",
                                response.date, label_currency
                            );
                        }
                        continue;
                    }
                    emit_price(
                        handle,
                        err_out,
                        args,
                        symbol,
                        &response,
                        quote_declared.then_some(effective_currency.as_str()),
                        fetch_failures,
                    )?;
                }
                Err(e) => fetch_failed(err_out, args.verbose, symbol, &e, fetch_failures),
            }
        }
    }

    Ok(())
}

/// List all configured sources.
fn list_sources<W: Write>(registry: &PriceSourceRegistry, out: &mut W) -> Result<()> {
    writeln!(out, "Available price sources:")?;
    writeln!(out)?;

    let sources = registry.list_sources();
    let default_source = registry.default_source_name();

    for name in sources {
        if let Some(source) = registry.get(name) {
            let default_marker = if name == default_source {
                " (default)"
            } else {
                ""
            };
            let api_key_note = if source.requires_api_key() {
                if let Some(env_var) = source.api_key_env_var() {
                    if std::env::var(env_var).is_ok() {
                        " [API key set]"
                    } else {
                        " [API key required]"
                    }
                } else {
                    " [API key required]"
                }
            } else {
                ""
            };
            writeln!(out, "  {name}{default_marker}{api_key_note}")?;
            writeln!(out, "    {}", source.description())?;
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::SourceRef;

    #[test]
    fn test_price_args_parsing() {
        let args = Args::parse_from(["price", "AAPL", "MSFT"]);
        assert_eq!(args.price_args.symbols, vec!["AAPL", "MSFT"]);
        // No `--currency`, no default: the quote is undeclared (#2731).
        assert_eq!(args.price_args.currency, None);
        assert!(!args.price_args.beancount);
    }

    #[test]
    fn test_price_args_with_options() {
        let args = Args::parse_from([
            "price",
            "-c",
            "EUR",
            "-b",
            "-m",
            "BTC:BTC-USD,ETH:ETH-USD",
            "BTC",
            "ETH",
        ]);
        assert_eq!(args.price_args.symbols, vec!["BTC", "ETH"]);
        assert_eq!(args.price_args.currency.as_deref(), Some("EUR"));
        assert!(args.price_args.beancount);
        assert_eq!(args.price_args.mapping.len(), 2);
    }

    #[test]
    fn test_price_args_with_source() {
        let args = Args::parse_from(["price", "-s", "coinbase", "BTC"]);
        assert_eq!(args.price_args.source, Some("coinbase".to_string()));
        assert_eq!(args.price_args.symbols, vec!["BTC"]);
    }

    #[test]
    fn test_price_args_with_source_cmd() {
        let args = Args::parse_from(["price", "--source-cmd", "echo 150.00 USD", "AAPL"]);
        assert_eq!(
            args.price_args.source_cmd,
            Some("echo 150.00 USD".to_string())
        );
    }

    #[test]
    fn test_price_args_list_sources() {
        let args = Args::parse_from(["price", "--list-sources"]);
        assert!(args.price_args.list_sources);
    }

    #[test]
    fn test_price_args_no_cache() {
        let args = Args::parse_from(["price", "--no-cache", "AAPL"]);
        assert!(args.price_args.no_cache);
        assert!(!args.price_args.clear_cache);
    }

    #[test]
    fn test_price_args_clear_cache() {
        let args = Args::parse_from(["price", "--clear-cache", "AAPL"]);
        assert!(args.price_args.clear_cache);
        assert!(!args.price_args.no_cache);
    }

    #[test]
    fn test_price_args_clear_and_no_cache_together() {
        let args = Args::parse_from(["price", "--clear-cache", "--no-cache", "AAPL"]);
        assert!(args.price_args.clear_cache);
        assert!(args.price_args.no_cache);
    }

    #[test]
    fn test_price_args_discovery_flags_default_off() {
        let args = Args::parse_from(["price", "AAPL"]);
        assert!(!args.price_args.inactive);
        assert!(!args.price_args.undeclared);
    }

    #[test]
    fn test_price_args_inactive_flag() {
        let args = Args::parse_from(["price", "--inactive", "-f", "ledger.beancount"]);
        assert!(args.price_args.inactive);
        assert!(!args.price_args.undeclared);
    }

    #[test]
    fn test_price_args_undeclared_flag() {
        let args = Args::parse_from(["price", "--undeclared", "-f", "ledger.beancount"]);
        assert!(args.price_args.undeclared);
        assert!(!args.price_args.inactive);
    }

    #[test]
    fn test_price_args_inactive_and_undeclared_combined() {
        // The legacy `--all-commodities` semantics — both relaxations on.
        let args = Args::parse_from([
            "price",
            "--inactive",
            "--undeclared",
            "-f",
            "ledger.beancount",
        ]);
        assert!(args.price_args.inactive);
        assert!(args.price_args.undeclared);
    }

    /// Issue #962 follow-up (Copilot review on PR #965): keep
    /// `--all-commodities` accepted as a deprecated, hidden alias for
    /// `--inactive --undeclared` so user scripts from 0.14.1 don't break.
    #[test]
    fn test_price_args_all_commodities_deprecated_alias_still_parses() {
        let args = Args::parse_from(["price", "--all-commodities", "-f", "ledger.beancount"]);
        assert!(args.price_args.all_commodities);
        // The deprecated flag doesn't auto-set the new flags at parse
        // time; the run function maps it to effective_inactive /
        // effective_undeclared so the user still sees a deprecation
        // warning printed exactly once at run time.
        assert!(!args.price_args.inactive);
        assert!(!args.price_args.undeclared);
    }

    #[test]
    fn test_resolve_quote_currency_prefers_discovered_metadata() {
        // Discovered metadata (from `quote_currency:` or `price:` on a commodity
        // directive) wins over the config-file mapping.
        let mut discovered = HashMap::new();
        discovered.insert(
            "AAPL".to_string(),
            DiscoveredCommodity {
                quote_currency: Some("EUR".to_string()),
                ..DiscoveredCommodity::default()
            },
        );
        let mut mapping = HashMap::new();
        mapping.insert(
            "AAPL".to_string(),
            CommodityMapping::Detailed(crate::config::DetailedMapping {
                source: crate::config::SourceRef::Single("yahoo".into()),
                ticker: None,
                quote_currency: Some("GBP".into()),
            }),
        );

        assert_eq!(
            resolve_quote_currency("AAPL", &discovered, &mapping, Some("USD")),
            ("EUR".to_string(), true)
        );
    }

    #[test]
    fn test_resolve_quote_currency_falls_back_to_config_mapping() {
        // Issue #952: the AUD config-file `quote_currency` should override
        // the global default when no discovery info is present.
        let discovered = HashMap::new();
        let mut mapping = HashMap::new();
        mapping.insert(
            "AUD".to_string(),
            CommodityMapping::Detailed(crate::config::DetailedMapping {
                source: crate::config::SourceRef::Single("ecb".into()),
                ticker: None,
                quote_currency: Some("EUR".into()),
            }),
        );

        assert_eq!(
            resolve_quote_currency("AUD", &discovered, &mapping, Some("USD")),
            ("EUR".to_string(), true)
        );
    }

    #[test]
    fn test_resolve_quote_currency_uses_default_when_unset() {
        // Nothing declared: the request falls back to USD, undeclared — the
        // written price keeps the source's word then (#2731).
        let discovered = HashMap::new();
        let mapping = HashMap::new();
        assert_eq!(
            resolve_quote_currency("AAPL", &discovered, &mapping, None),
            ("USD".to_string(), false)
        );
        // An explicit `--currency` is a declaration, even of USD.
        assert_eq!(
            resolve_quote_currency("AAPL", &discovered, &mapping, Some("USD")),
            ("USD".to_string(), true)
        );
    }

    #[test]
    fn test_resolve_quote_currency_simple_mapping_does_not_set_currency() {
        // `CommodityMapping::Simple("VTI")` carries no quote currency, so
        // the global default applies.
        let discovered = HashMap::new();
        let mut mapping = HashMap::new();
        mapping.insert("VTI".to_string(), CommodityMapping::Simple("VTI".into()));
        assert_eq!(
            resolve_quote_currency("VTI", &discovered, &mapping, Some("USD")),
            ("USD".to_string(), true)
        );
    }

    #[test]
    fn test_resolve_quote_currency_uses_raw_config_not_merged_mapping() {
        // Regression for Copilot review on PR #953: a CLI `--mapping
        // AUD:NEW-TICKER` overwrites the config-file `Detailed` entry with
        // `Simple` in the merged map. If we resolved currency against the
        // merged map, the config's `quote_currency` would be silently
        // dropped. The fix is to resolve against the raw config map; the
        // CLI override only affects ticker/source, not currency.
        //
        // This test simulates that exact precondition: `mapping` (the raw
        // config) has the Detailed entry the user wrote; the merged
        // combined_mapping (not passed to `resolve_quote_currency`) would
        // have it overwritten with Simple. resolve_quote_currency must
        // surface the config's "EUR".
        let discovered = HashMap::new();
        let mut mapping = HashMap::new();
        mapping.insert(
            "AUD".to_string(),
            CommodityMapping::Detailed(crate::config::DetailedMapping {
                source: crate::config::SourceRef::Single("ecb".into()),
                ticker: None,
                quote_currency: Some("EUR".into()),
            }),
        );
        // Note: we deliberately do NOT pass a merged map that has
        // CommodityMapping::Simple("AUD-EUR") for AUD here. `price_cmd::run`
        // is responsible for passing `&price_config.mapping`, not the merged
        // one. This unit test asserts the helper behaves correctly when
        // given the raw config map; the call-site comment in `run`
        // documents the contract.
        assert_eq!(
            resolve_quote_currency("AUD", &discovered, &mapping, Some("USD")),
            ("EUR".to_string(), true)
        );
    }

    #[test]
    fn test_resolve_quote_currency_detailed_without_quote_currency_uses_default() {
        // The common case: a config with `[price.mapping.X] source = "..."`
        // and no `quote_currency` should fall through to the global default,
        // not surface an empty string or panic.
        let discovered = HashMap::new();
        let mut mapping = HashMap::new();
        mapping.insert(
            "AAPL".to_string(),
            CommodityMapping::Detailed(crate::config::DetailedMapping {
                source: crate::config::SourceRef::Single("yahoo".into()),
                ticker: None,
                quote_currency: None,
            }),
        );
        assert_eq!(
            resolve_quote_currency("AAPL", &discovered, &mapping, Some("USD")),
            ("USD".to_string(), true)
        );
    }

    /// Regression for self-review on PR #971: when discovery returns an
    /// `info.mapping = None` for a symbol that ALSO has a config-level
    /// `[price.mapping.X]` entry, the synthesized `Simple` default-source
    /// mapping must NOT overwrite the user's deliberate config block.
    #[test]
    fn build_combined_mapping_preserves_config_for_quote_currency_only_commodity() {
        // Config: BTC dispatches to coinbase.
        let mut config_mapping = HashMap::new();
        config_mapping.insert(
            "BTC".to_string(),
            CommodityMapping::Detailed(crate::config::DetailedMapping {
                source: crate::config::SourceRef::Single("coinbase".to_string()),
                ticker: Some("BTC-USD".to_string()),
                quote_currency: None,
            }),
        );

        // Discovery: BTC has `quote_currency: "USD"` only, no `price:`.
        // -> `info.mapping = None`.
        let mut discovered = HashMap::new();
        discovered.insert(
            "BTC".to_string(),
            DiscoveredCommodity {
                mapping: None,
                quote_currency: Some("USD".to_string()),
                ..DiscoveredCommodity::default()
            },
        );

        let combined = build_combined_mapping(&config_mapping, &discovered, &HashMap::new());

        let entry = combined.get("BTC").expect("BTC must remain in mapping");
        match entry {
            CommodityMapping::Detailed(d) => {
                match &d.source {
                    crate::config::SourceRef::Single(s) => assert_eq!(
                        s, "coinbase",
                        "config-level coinbase mapping must survive discovery synthesis"
                    ),
                    crate::config::SourceRef::Fallback(_) => {
                        panic!("expected Single source, got Fallback")
                    }
                }
                assert_eq!(d.ticker.as_deref(), Some("BTC-USD"));
            }
            CommodityMapping::Simple(_) => {
                panic!("expected Detailed mapping; synthesis silently overwrote config");
            }
        }
    }

    /// `quote_currency:`-only / `--undeclared` symbols WITHOUT a config
    /// entry must be synthesized to `Simple(symbol)` so they dispatch
    /// through the default source rather than tripping the #966
    /// explicit-source-required guard.
    #[test]
    fn build_combined_mapping_synthesizes_simple_for_unmapped_discovered_symbol() {
        let config_mapping = HashMap::new();
        let mut discovered = HashMap::new();
        discovered.insert(
            "GOVT_EU".to_string(),
            DiscoveredCommodity {
                mapping: None,
                quote_currency: Some("EUR".to_string()),
                ..DiscoveredCommodity::default()
            },
        );

        let combined = build_combined_mapping(&config_mapping, &discovered, &HashMap::new());

        match combined.get("GOVT_EU") {
            Some(CommodityMapping::Simple(s)) => assert_eq!(s, "GOVT_EU"),
            other => panic!("expected synthesized Simple(\"GOVT_EU\"), got {other:?}"),
        }
    }

    /// Discovered metadata with a real source/ticker overrides any
    /// config entry for that symbol (existing precedence rule from
    /// #948/#951; pinned here so the synthesis refactor doesn't break it).
    #[test]
    fn build_combined_mapping_discovered_metadata_overrides_config() {
        let mut config_mapping = HashMap::new();
        config_mapping.insert(
            "AAPL".to_string(),
            CommodityMapping::Simple("AAPL-OLD".to_string()),
        );
        let mut discovered = HashMap::new();
        discovered.insert(
            "AAPL".to_string(),
            DiscoveredCommodity {
                mapping: Some(CommodityMapping::Detailed(crate::config::DetailedMapping {
                    source: crate::config::SourceRef::Single("yahoo".to_string()),
                    ticker: Some("AAPL".to_string()),
                    quote_currency: None,
                })),
                quote_currency: None,
                ..DiscoveredCommodity::default()
            },
        );

        let combined = build_combined_mapping(&config_mapping, &discovered, &HashMap::new());
        match combined.get("AAPL") {
            Some(CommodityMapping::Detailed(d)) => match &d.source {
                crate::config::SourceRef::Single(s) => assert_eq!(s, "yahoo"),
                crate::config::SourceRef::Fallback(_) => {
                    panic!("expected Single source, got Fallback")
                }
            },
            other => panic!("expected metadata to override config, got {other:?}"),
        }
    }

    /// CLI `--mapping` always wins, even over discovered metadata.
    #[test]
    fn build_combined_mapping_cli_mapping_wins_over_discovery() {
        let config_mapping = HashMap::new();
        let mut discovered = HashMap::new();
        discovered.insert(
            "AAPL".to_string(),
            DiscoveredCommodity {
                mapping: Some(CommodityMapping::Simple("AAPL-DISCOVERED".to_string())),
                quote_currency: None,
                ..DiscoveredCommodity::default()
            },
        );
        let mut cli_mapping = HashMap::new();
        cli_mapping.insert(
            "AAPL".to_string(),
            CommodityMapping::Simple("AAPL-CLI".to_string()),
        );

        let combined = build_combined_mapping(&config_mapping, &discovered, &cli_mapping);
        match combined.get("AAPL") {
            Some(CommodityMapping::Simple(s)) => assert_eq!(s, "AAPL-CLI"),
            other => panic!("CLI must win, got {other:?}"),
        }
    }

    // ========== --dry-run / describe_attempts ==========

    #[test]
    fn describe_attempts_simple_mapping_uses_configured_default() {
        // Simple mappings should resolve to the actual configured default source,
        // not the placeholder "default" — otherwise the dry-run dump is useless
        // for confirming what will run.
        let mut combined = HashMap::new();
        combined.insert(
            "AAPL".to_string(),
            CommodityMapping::Simple("AAPL".to_string()),
        );
        let attempts = describe_attempts("AAPL", &combined, "yahoo");
        assert_eq!(attempts, vec![("yahoo".to_string(), "AAPL".to_string())]);
    }

    #[test]
    fn describe_attempts_walks_fallback_chain_with_per_source_tickers() {
        // Regression for #963: each fallback entry's own ticker must show up,
        // not the parent's, so the dry-run accurately previews chained behavior.
        use crate::config::{DetailedMapping, FallbackDetail, FallbackEntry, SourceRef};
        let mut combined = HashMap::new();
        combined.insert(
            "GBP".to_string(),
            CommodityMapping::Detailed(DetailedMapping {
                source: SourceRef::Fallback(vec![
                    FallbackEntry::Detailed(FallbackDetail {
                        source: "ecbrates".to_string(),
                        ticker: Some("GBP-EUR".to_string()),
                    }),
                    FallbackEntry::Detailed(FallbackDetail {
                        source: "ecb".to_string(),
                        ticker: Some("GBP".to_string()),
                    }),
                ]),
                ticker: Some("GBP".to_string()),
                quote_currency: Some("EUR".to_string()),
            }),
        );
        let attempts = describe_attempts("GBP", &combined, "yahoo");
        assert_eq!(
            attempts,
            vec![
                ("ecbrates".to_string(), "GBP-EUR".to_string()),
                ("ecb".to_string(), "GBP".to_string()),
            ]
        );
    }

    #[test]
    fn describe_attempts_unmapped_returns_empty() {
        // Unmapped symbols (CLI-only, no metadata, no config, no --source) should
        // produce zero attempts so the dry-run prints `<unmapped>`.
        let attempts = describe_attempts("AAPL", &HashMap::new(), "yahoo");
        assert!(attempts.is_empty());
    }

    // Helper: build a minimal PriceArgs for dump_fetch_plan tests.
    // clap's defaults are applied via parse_from on a no-op invocation.
    fn dump_args(extra: &[&str]) -> PriceArgs {
        let mut argv = vec!["price"];
        argv.extend_from_slice(extra);
        Args::parse_from(argv).price_args
    }

    #[test]
    fn write_price_source_meta_is_opt_in() {
        let resp = crate::cmd::price::PriceResponse {
            price: "1.0856".parse().unwrap(),
            currency: "USD".to_string(),
            date: "2024-05-02".parse::<NaiveDate>().unwrap(),
            source: "ecb".to_string(),
        };

        // Default beancount output is bare (no source metadata).
        let mut out = Vec::new();
        write_price(&mut out, "EURUSD", &resp, "USD", true, false).unwrap();
        let s = String::from_utf8(out).unwrap();
        assert!(s.contains("2024-05-02 price EURUSD 1.0856 USD"));
        assert!(!s.contains("source:"));

        // --source-meta appends a `source:` metadata line.
        let mut out = Vec::new();
        write_price(&mut out, "EURUSD", &resp, "USD", true, true).unwrap();
        let s = String::from_utf8(out).unwrap();
        assert!(s.contains("2024-05-02 price EURUSD 1.0856 USD"));
        assert!(s.contains("  source: \"ecb\""));

        // Non-beancount output never emits metadata, even with source_meta.
        let mut out = Vec::new();
        write_price(&mut out, "EURUSD", &resp, "USD", false, true).unwrap();
        assert!(!String::from_utf8(out).unwrap().contains("source:"));
    }

    /// #2715: the source's name is written inside a string, escaped, so a
    /// quote in it (a `--source-cmd` program's file name) cannot end it.
    #[test]
    fn write_price_source_meta_escapes_the_source_name() {
        let resp = crate::cmd::price::PriceResponse {
            price: "1".parse().unwrap(),
            currency: "USD".to_string(),
            date: "2024-05-02".parse::<NaiveDate>().unwrap(),
            source: "my\"src\\x".to_string(),
        };
        let mut out = Vec::new();
        write_price(&mut out, "EURUSD", &resp, "USD", true, true).unwrap();
        let s = String::from_utf8(out).unwrap();
        assert!(s.contains("  source: \"my\\\"src\\\\x\"\n"), "{s}");
    }

    #[test]
    fn source_meta_requires_beancount() {
        // --source-meta without -b is rejected by clap (requires = "beancount").
        assert!(Args::try_parse_from(["price", "AAPL", "--source-meta"]).is_err());
        assert!(Args::try_parse_from(["price", "AAPL", "-b", "--source-meta"]).is_ok());
    }

    /// #2731: the declared quote currency labels the price whatever the source
    /// calls the unit; the source's word is a sanity check, never the label.
    #[test]
    fn price_label_is_the_declared_quote_currency() {
        let resp = |currency: &str| crate::cmd::price::PriceResponse {
            price: "2770.0".parse().unwrap(),
            currency: currency.to_string(),
            date: "2024-05-02".parse::<NaiveDate>().unwrap(),
            source: "yahoo".to_string(),
        };
        assert_eq!(price_label(&resp("USD"), "USD").unwrap(), "USD");
        // Yahoo's two spellings of a London pence quote, both declared GBX.
        assert_eq!(price_label(&resp("GBP"), "GBX").unwrap(), "GBX");
        assert_eq!(price_label(&resp("GBp"), "GBX").unwrap(), "GBX");
        assert_eq!(price_label(&resp("ZAc"), "ZAR").unwrap(), "ZAR");
        assert_eq!(price_label(&resp("ILA"), "ILS").unwrap(), "ILS");
        // A commodity from another family is a mismatch, not a relabel —
        // this is the CHANGELOG's breaking-change example (`--currency USD`
        // on a source answering `GBP`).
        let err = price_label(&resp("EUR"), "GBX").unwrap_err().to_string();
        assert!(
            err.contains("returned a price in EUR for the GBX pair"),
            "{err}"
        );
        let err = price_label(&resp("GBP"), "USD").unwrap_err().to_string();
        assert!(
            err.contains("returned a price in GBP for the USD pair"),
            "{err}"
        );
        // Garbage that names no family member is the #2715 refusal.
        let err = price_label(&resp("usd"), "USD").unwrap_err().to_string();
        assert!(
            err.contains("which is not a valid beancount commodity"),
            "{err}"
        );
    }

    /// A family is a spelling pair, not a conversion: its members differ in
    /// scale and nothing scales the number.
    #[test]
    fn unit_families_are_spelling_pairs_not_conversions() {
        assert!(same_unit_family("GBp", "GBX"));
        assert!(same_unit_family("GBP", "GBX"));
        assert!(same_unit_family("GBX", "GBP"));
        assert!(!same_unit_family("GBP", "USD"));
        assert!(!same_unit_family("gbx", "GBX"));
    }

    /// #2731: `write_price` writes the label it is given in both output
    /// forms — the declared quote the caller resolved for `-b`, the source's
    /// own word for the plain display form (`emit_price`).
    #[test]
    fn write_price_uses_the_resolved_label() {
        let resp = crate::cmd::price::PriceResponse {
            price: "2770.0".parse().unwrap(),
            currency: "GBP".to_string(),
            date: "2024-05-02".parse::<NaiveDate>().unwrap(),
            source: "yahoo".to_string(),
        };
        let mut out = Vec::new();
        write_price(&mut out, "BNZL", &resp, "GBX", true, false).unwrap();
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "2024-05-02 price BNZL 2770.0 GBX\n"
        );
        let mut out = Vec::new();
        write_price(&mut out, "BNZL", &resp, "GBP", false, false).unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), "BNZL: 2770.0 GBP\n");
    }

    /// Multi-quote `price:` metadata produces one dry-run row per declared
    /// quote currency, with each row showing the per-spec source (yahoo for
    /// USD, oanda for CAD). Pre-fix, only the first spec's USD row was
    /// emitted.
    #[test]
    fn dump_fetch_plan_emits_one_row_per_declared_quote() {
        use crate::config::DetailedMapping;
        let mut discovered = HashMap::new();
        discovered.insert(
            "AAPL".to_string(),
            DiscoveredCommodity {
                mapping: None,
                quote_currency: None,
                quote_specs: vec![
                    crate::cmd::price::discovery::QuoteSpec {
                        quote_currency: "USD".to_string(),
                        mapping: Some(CommodityMapping::Detailed(DetailedMapping {
                            source: SourceRef::Single("yahoo".to_string()),
                            ticker: Some("AAPL".to_string()),
                            quote_currency: Some("USD".to_string()),
                        })),
                    },
                    crate::cmd::price::discovery::QuoteSpec {
                        quote_currency: "CAD".to_string(),
                        mapping: Some(CommodityMapping::Detailed(DetailedMapping {
                            source: SourceRef::Single("oanda".to_string()),
                            ticker: Some("AAPL".to_string()),
                            quote_currency: Some("CAD".to_string()),
                        })),
                    },
                ],
            },
        );
        let combined = build_combined_mapping(&HashMap::new(), &discovered, &HashMap::new());

        let mut buf = Vec::new();
        let args = dump_args(&["-f", "x.beancount", "-n"]);
        dump_fetch_plan(
            &mut buf,
            &args,
            &["AAPL".to_string()],
            &discovered,
            &HashMap::new(),
            &combined,
            &HashSet::new(),
            "yahoo",
            false,
            None,
        )
        .unwrap();

        let out = String::from_utf8(buf).unwrap();
        let usd_line = out
            .lines()
            .find(|l| l.contains("/USD"))
            .expect("USD row must be present");
        let cad_line = out.lines().find(|l| l.contains("/CAD")).expect(
            "CAD row must be present (multi-quote regression: pre-fix this row was missing)",
        );
        assert!(
            usd_line.contains("yahoo(AAPL)"),
            "USD row must use the per-spec yahoo source: {usd_line}"
        );
        assert!(
            cad_line.contains("oanda(AAPL)"),
            "CAD row must use the per-spec oanda source (NOT the first-spec yahoo): {cad_line}"
        );
    }

    /// `--source X` overrides per-spec sources for ALL declared quotes
    /// (documented bypass behavior — see docs/commands/price.md). Multi-quote
    /// commodities still produce one row per quote currency.
    #[test]
    fn dump_fetch_plan_source_flag_overrides_per_spec_for_all_quotes() {
        use crate::config::DetailedMapping;
        let mut discovered = HashMap::new();
        discovered.insert(
            "AAPL".to_string(),
            DiscoveredCommodity {
                mapping: None,
                quote_currency: None,
                quote_specs: vec![
                    crate::cmd::price::discovery::QuoteSpec {
                        quote_currency: "USD".to_string(),
                        mapping: Some(CommodityMapping::Detailed(DetailedMapping {
                            source: SourceRef::Single("yahoo".to_string()),
                            ticker: Some("AAPL".to_string()),
                            quote_currency: Some("USD".to_string()),
                        })),
                    },
                    crate::cmd::price::discovery::QuoteSpec {
                        quote_currency: "CAD".to_string(),
                        mapping: Some(CommodityMapping::Detailed(DetailedMapping {
                            source: SourceRef::Single("oanda".to_string()),
                            ticker: Some("AAPL".to_string()),
                            quote_currency: Some("CAD".to_string()),
                        })),
                    },
                ],
            },
        );
        let combined = build_combined_mapping(&HashMap::new(), &discovered, &HashMap::new());

        let mut buf = Vec::new();
        let args = dump_args(&["-f", "x.beancount", "-n", "--source", "coinbase"]);
        dump_fetch_plan(
            &mut buf,
            &args,
            &["AAPL".to_string()],
            &discovered,
            &HashMap::new(),
            &combined,
            &HashSet::new(),
            "yahoo",
            false,
            None,
        )
        .unwrap();

        let out = String::from_utf8(buf).unwrap();
        let usd_line = out.lines().find(|l| l.contains("/USD")).unwrap();
        let cad_line = out.lines().find(|l| l.contains("/CAD")).unwrap();
        assert!(
            usd_line.contains("coinbase(AAPL)"),
            "--source coinbase must override the USD per-spec yahoo: {usd_line}"
        );
        assert!(
            cad_line.contains("coinbase(AAPL)"),
            "--source coinbase must also override the CAD per-spec oanda \
             (documented bypass behavior — applies to ALL quotes): {cad_line}"
        );
    }

    // ========== --clobber / -C parsing ==========

    #[test]
    fn test_price_args_clobber_flag() {
        // --clobber requires -f, so test with -f present.
        let args = Args::parse_from(["price", "-f", "ledger.beancount", "--clobber"]);
        assert!(args.price_args.clobber);

        // Short form -C also works.
        let args = Args::parse_from(["price", "-f", "ledger.beancount", "-C"]);
        assert!(args.price_args.clobber);

        // Default is false.
        let args = Args::parse_from(["price", "AAPL"]);
        assert!(!args.price_args.clobber);
    }

    #[test]
    fn test_price_args_clobber_requires_file() {
        // --clobber without -f should error (declared `requires = "file"`).
        let result = Args::try_parse_from(["price", "AAPL", "--clobber"]);
        assert!(result.is_err(), "--clobber without -f must be rejected");
    }

    // ========== --dry-run parsing ==========

    #[test]
    fn test_price_args_dry_run_flag() {
        let args = Args::parse_from(["price", "AAPL", "--dry-run"]);
        assert!(args.price_args.dry_run);

        // Short form -n.
        let args = Args::parse_from(["price", "AAPL", "-n"]);
        assert!(args.price_args.dry_run);

        // dry-run does not require -f (works with explicit symbols).
        let args = Args::try_parse_from(["price", "AAPL", "-n"]);
        assert!(args.is_ok());
    }
}
