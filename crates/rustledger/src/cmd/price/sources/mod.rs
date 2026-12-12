//! Price source implementations.
//!
//! This module contains all built-in price source implementations and the
//! `PriceSource` trait that defines the interface for all sources.

mod alphavantage;
mod coinbase;
mod coincap;
mod coinmarketcap;
mod eastmoneyfund;
mod ecb;
mod oanda;
mod quandl;
mod ratesapi;
mod tsp;
mod yahoo;

pub use alphavantage::AlphaVantageSource;
pub use coinbase::CoinbaseSource;
pub use coincap::CoinCapSource;
pub use coinmarketcap::CoinMarketCapSource;
pub use eastmoneyfund::EastMoneyFundSource;
pub use ecb::EcbSource;
pub use oanda::OandaSource;
pub use quandl::QuandlSource;
pub use ratesapi::RatesApiSource;
pub use tsp::TspSource;
pub use yahoo::YahooFinanceSource;

use super::{PriceRequest, PriceResponse};
use anyhow::{Context, Result};
use rust_decimal::Decimal;
use rustledger_core::NaiveDate;
use std::time::Duration;

/// A `(ticker, quote-currency)` pair — the date-free fetch target.
///
/// Sources take this instead of [`PriceRequest`] so an implementation
/// cannot even see a requested date, let alone label a quote with it
/// (#1794): all date handling lives in the provided
/// [`PriceSource::fetch_price`] dispatch.
#[derive(Debug, Clone)]
pub struct PricePair {
    /// Ticker symbol.
    pub ticker: String,
    /// Quote currency.
    pub currency: String,
}

/// One dated quote from a source's historical series.
#[derive(Debug, Clone)]
pub struct PricePoint {
    /// The quote's OWN civil date (exchange-local where applicable).
    pub date: NaiveDate,
    /// The settled price for that date.
    pub price: Decimal,
    /// Quote currency when the feed reports one; the request's currency
    /// is used otherwise.
    pub currency: Option<String>,
}

/// An inclusive civil-date range for a historical window fetch.
#[derive(Debug, Clone, Copy)]
pub struct DateWindow {
    /// First day (inclusive).
    pub start: NaiveDate,
    /// Last day (inclusive).
    pub end: NaiveDate,
}

/// How far back a source can serve dated quotes.
///
/// Declared as DATA rather than probed via errors — the ccxt
/// `has`-dictionary / pricehist `types()`+`start()` pattern: the
/// dispatch refuses an uncoverable dated request before any network
/// I/O, and callers can inspect capability up front. beanprice's
/// `None`-return signaling is the documented counterexample (its own
/// `TODO(blais)` calls the capability/failure conflation a flaw).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HistoricalCoverage {
    /// Latest quote only — dated fetches (other than today's) refuse.
    None,
    /// Dated quotes available from this day onward.
    Since(NaiveDate),
    /// Full history, as far back as the provider goes.
    Full,
}

impl HistoricalCoverage {
    /// Whether a quote for `date` can be requested under this coverage.
    #[must_use]
    pub fn covers(self, date: NaiveDate) -> bool {
        match self {
            Self::None => false,
            Self::Since(start) => date >= start,
            Self::Full => true,
        }
    }
}

/// Days of look-back slop when turning a point request into a window:
/// the window `requested - LOOKBACK ..= requested` spans weekends plus
/// multi-day market holidays (beanprice uses a 5-day window for the
/// same purpose; ours matches the pre-existing yahoo behavior).
const HISTORICAL_LOOKBACK_DAYS: i64 = 6;

/// Canonical on-or-before selection over a fetched window: the point
/// with the greatest date `<= requested`.
///
/// Ownership sits HERE — in the dispatch, not in each source — so the
/// #1794 invariant (a dated answer is labeled with the quote's own
/// date, never the requested one) is enforced in exactly one place.
/// Input order is irrelevant; providers do not guarantee sorted series.
fn select_on_or_before(points: Vec<PricePoint>, requested: NaiveDate) -> Option<PricePoint> {
    points
        .into_iter()
        .filter(|p| p.date <= requested)
        .max_by_key(|p| p.date)
}

/// Date label for a date-independent identity answer (X→X = 1.0).
///
/// Identity is numerically correct for any PAST day, which is why the
/// identity arm sits at the top of the [`PriceSource::fetch_price`]
/// dispatch — but a FUTURE label would fabricate a directive for a day
/// that hasn't happened, which every other dated path refuses; refuse
/// it here too (round-4 deep review of #1801: `--date 2030-01-01` on an
/// identity pair emitted `2030-01-01 price USD 1 USD` and cached it).
///
/// # Errors
/// Errors when `request.date` is after today.
fn identity_label_date(
    source: &str,
    request: &crate::cmd::price::PriceRequest,
) -> anyhow::Result<rustledger_core::NaiveDate> {
    let today = jiff::ZonedDateTime::now().date();
    match request.date {
        Some(date) if date > today => anyhow::bail!(
            "the '{source}' source cannot label a price with the future date {date}; \
             use a date on or before today"
        ),
        Some(date) => Ok(date),
        None => Ok(today),
    }
}

/// Parse a feed-supplied date label — either a bare `YYYY-MM-DD` or the
/// date prefix of a `YYYY-MM-DD HH:MM:SS` timestamp — falling back to
/// the local today when the field is absent or malformed.
///
/// Canonical helper for the "quote's OWN date" rule (#1794): a source
/// labels its response with the feed's reference date, never the
/// requested date and never the local clock when the feed says
/// otherwise. Round-3 deep review: the per-source copies of this
/// extraction had already drifted once (alphavantage forex/crypto kept
/// the local-clock label while the stock path was fixed), so the
/// parsing lives here and the sources pass in the raw field.
pub(super) fn feed_date_or_today(raw: Option<&str>) -> rustledger_core::NaiveDate {
    feed_date_or(raw, jiff::ZonedDateTime::now().date())
}

/// [`feed_date_or_today`] with an explicit fallback.
///
/// A LATEST fetch falls back to today; a DATED fetch must fall back to
/// the requested/window date instead — falling back to today there
/// labels a historical rate with the fetch day, which the dispatch's
/// on-or-before selection then discards, turning a served rate into a
/// spurious "no quote" error (deep review of #1803).
pub(super) fn feed_date_or(
    raw: Option<&str>,
    fallback: rustledger_core::NaiveDate,
) -> rustledger_core::NaiveDate {
    feed_date(raw).unwrap_or(fallback)
}

/// Strict variant of [`feed_date_or`]: the parsed feed date, or `None`.
///
/// For HISTORICAL rows a malformed date must SKIP the row — a fallback
/// label there would either mislabel the value or be discarded by the
/// dispatch's on-or-before selection (deep review of #1804: three
/// sources had re-derived this slice-and-parse inline).
pub(super) fn feed_date(raw: Option<&str>) -> Option<rustledger_core::NaiveDate> {
    raw.and_then(|s| s.get(..10))
        .and_then(|s| s.parse::<rustledger_core::NaiveDate>().ok())
}

/// Refuse ticker/currency values that could rewrite a provider URL.
///
/// Every builtin source interpolates the ticker and quote currency into
/// its request URLs unescaped; a crafted value like
/// `000001&endDate=2019-01-01` (for example from `price:` metadata in a
/// shared ledger) would override the window parameters and silently
/// fetch a different date's price (deep review of #1804). Real ticker
/// shapes need `.` `-` `_` `:` `/` `=` (`BRK.B`, `BTC-USD`, `EUR_USD`,
/// `CRYPTO:BTC`, `WIKI/AAPL`, `EURUSD=X`), so this rejects only the URL
/// metacharacters and whitespace/control bytes. Enforced ONCE in the
/// canonical dispatch — `ExternalCommandSource` has its own stricter
/// `validate_ticker` for shell safety.
///
/// # Errors
/// Errors when `value` is empty or contains a rejected character.
fn reject_url_metacharacters(kind: &str, value: &str) -> Result<()> {
    if value.is_empty() {
        anyhow::bail!("empty {kind} cannot be fetched");
    }
    if value.chars().any(|c| {
        matches!(c, '&' | '?' | '#' | '%' | '@' | '+') || c.is_whitespace() || c.is_control()
    }) {
        anyhow::bail!("{kind} '{value}' contains characters not allowed in a provider request");
    }
    Ok(())
}

/// Whether `s` is a non-empty run of ASCII word characters, the `\w+` of
/// the beanprice ticker patterns.
pub(crate) fn is_word(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Split a bean-price `XXX-YYY` ticker into its two codes, as the
/// beanprice modules that take one (`ratesapi`, `ecbrates`,
/// `coinmarketcap`) match it: `^(\w+)-(\w+)$`, so exactly one `-` with a
/// word on each side (#2866).
pub(crate) fn split_dash_pair(ticker: &str) -> Option<(&str, &str)> {
    let (first, second) = ticker.split_once('-')?;
    (is_word(first) && is_word(second)).then_some((first, second))
}

/// Trait for price data sources.
///
/// All price sources must implement this trait. The trait is object-safe
/// to allow dynamic dispatch through `Arc<dyn PriceSource>`.
///
/// # Architecture (#1802)
///
/// Sources implement the date-free [`Self::fetch_latest`] and, when the
/// provider has a history API, [`Self::fetch_window`] plus a
/// [`Self::historical_coverage`] declaration. All date SEMANTICS —
/// identity pairs, refusing uncoverable dates, on-or-before selection,
/// and labeling the answer with the quote's own date — live in the
/// provided [`Self::fetch_price`] dispatch, so they cannot drift per
/// source (every defect in #1801's four review rounds was a per-source
/// date-labeling mistake). Grounded in a survey of beanprice (split
/// point methods, capability signaled by an ambiguous `None` its author
/// flags as a flaw), pricehist (a single series primitive subsuming the
/// point protocols, capability as data), and ccxt (`has` capability
/// dictionary); see issue #1802.
///
/// # Implementation Notes
///
/// Sources receive a `timeout` and make every request through
/// `http_get`, which applies it to the whole request.
pub trait PriceSource: Send + Sync {
    /// Returns the unique name of this source.
    fn name(&self) -> &'static str;

    /// Returns a human-readable description of this source.
    fn description(&self) -> &'static str;

    /// Indicates if this source requires an API key.
    fn requires_api_key(&self) -> bool {
        false
    }

    /// Returns the environment variable name for the API key, if required.
    fn api_key_env_var(&self) -> Option<&'static str> {
        None
    }

    /// Read a ticker that names its own quote currency, the way the
    /// matching beanprice module reads it (#2866): `ratesapi`'s
    /// `BASE-SYMBOL` is the pair `(BASE, SYMBOL)`, whatever the requested
    /// currency. A bean-price ticker fully names what is fetched, and the
    /// requested currency only labels the result; reading it here, before
    /// any routing, lets every source keep fetching a plain
    /// `(ticker, currency)` pair.
    ///
    /// The default keeps the pair: the source's tickers name no currency,
    /// or (`coinbase`'s `BTC-USD`, `oanda`'s `EUR_USD`) the source already
    /// reads one itself.
    fn bean_price_pair(&self, pair: PricePair) -> PricePair {
        pair
    }

    /// The base of what the source fetches for `ticker`: the asset its
    /// quote is a price of (#2866). A pair ticker names it (`EUR-GBP` on
    /// `ratesapi`, `EUR_CHF` on `oanda`, `EURCHF=X` on `yahoo` are all
    /// `EUR`), and a bare ticker quoted in the requested currency is its
    /// own base on most sources (`EUR` on `ratesapi`, `BTC` on `coincap`).
    /// Implementations read it with the same code they build the request
    /// with. A bean-price `^` inversion is a price in that base, so it is
    /// written only when the declared quote currency is the base.
    ///
    /// The default is `None`: the ticker names an asset whose base this
    /// source cannot read (a quandl dataset, a TSP fund, a command
    /// source's ticker), and only the quote currency is checked.
    fn pair_base(&self, ticker: &str) -> Option<String> {
        let _ = ticker;
        None
    }

    /// Fetch the LATEST quote for a pair. Every provider has a latest
    /// endpoint, so this is the one mandatory fetch method.
    ///
    /// The response's `date` must be the quote's own trading day
    /// (`feed_date_or_today` is the canonical extraction helper) — a
    /// caller-chosen date is inexpressible here by design.
    ///
    /// # Errors
    ///
    /// Returns an error if:
    /// - The network request fails
    /// - The response cannot be parsed
    /// - The ticker is not found
    /// - The API key is missing (for sources that require it)
    fn fetch_latest(&self, pair: &PricePair) -> Result<PriceResponse>;

    /// How far back this source can serve dated quotes. Latest-only
    /// sources keep the default.
    fn historical_coverage(&self) -> HistoricalCoverage {
        HistoricalCoverage::None
    }

    /// Fetch the daily points the provider has in (or near) `window` —
    /// the single historical primitive (the pricehist model).
    ///
    /// Sources return RAW dated points; on-or-before selection and
    /// response labeling happen in the provided [`Self::fetch_price`]
    /// dispatch. Points outside the window are permitted (timezone
    /// slop, single-point providers) — the dispatch filters. An EMPTY
    /// vec means "the provider has no quotes there" and becomes the
    /// dispatch's no-quote error. Implementations must be consistent
    /// with [`Self::historical_coverage`].
    ///
    /// # Errors
    ///
    /// The default refuses (latest-only source); implementations error
    /// on network/parse/auth failures.
    fn fetch_window(&self, pair: &PricePair, window: DateWindow) -> Result<Vec<PricePoint>> {
        let _ = window;
        anyhow::bail!(
            "the '{}' source only provides the latest quote and has no historical window \
             fetch for {}",
            self.name(),
            pair.ticker
        )
    }

    /// Fetch a price — the canonical dispatch.
    ///
    /// Do NOT override this: implement [`Self::fetch_latest`] /
    /// [`Self::fetch_window`] instead, so the date semantics stay in
    /// one place. The single sanctioned override is
    /// `ExternalCommandSource`, whose trust-contract divergence is
    /// documented at both sites.
    ///
    /// Dispatch order:
    /// 1. Identity pair (X→X = 1.0 for any past-or-today date).
    /// 2. No date → [`Self::fetch_latest`].
    /// 3. Future date → refusal on every source.
    /// 4. Requested date is TODAY → [`Self::fetch_latest`] on every
    ///    source, uniformly: a day in progress has no close yet, and
    ///    the response carries the quote's own date. There is
    ///    deliberately no midnight-straddle acceptance for a completed
    ///    day (round-3 review of #1803).
    /// 5. Covered past date ([`Self::historical_coverage`]) →
    ///    [`Self::fetch_window`] over the trailing look-back window,
    ///    then canonical on-or-before selection, labeled with the
    ///    point's own date (#1794).
    /// 6. Anything else → refusal naming the source and its coverage.
    ///
    /// # Errors
    ///
    /// Fetch failures from the underlying methods; a refusal for dated
    /// requests the source cannot serve; "no quote on or before" when
    /// the fetched window is empty.
    fn fetch_price(&self, request: &PriceRequest) -> Result<PriceResponse> {
        // 0. URL-safety: the ticker and currency flow into provider
        // URLs unescaped in every source — refuse metacharacters here,
        // once, before any routing (deep review of #1804).
        reject_url_metacharacters("ticker", &request.ticker)?;
        reject_url_metacharacters("currency", &request.currency)?;

        // A bean-price ticker that names its own quote currency is read
        // into the pair first, so the identity check below sees the pair
        // actually fetched (#2866).
        let pair = self.bean_price_pair(PricePair {
            ticker: request.ticker.clone(),
            currency: request.currency.clone(),
        });

        // 1. Identity: X priced in X is 1.0 on any past-or-today date,
        // source-independent (hoisted out of per-source branches by the
        // #1801 reviews; future labels refuse). The currency is
        // uppercased — beancount commodities are uppercase, and main's
        // ecb identity branch normalized (deep review of #1803).
        if pair.ticker.eq_ignore_ascii_case(&pair.currency) {
            return Ok(PriceResponse {
                price: Decimal::ONE,
                currency: pair.currency.to_uppercase(),
                date: identity_label_date(self.name(), request)?,
                source: self.name().to_string(),
            });
        }

        // 2. Undated → latest. The response currency is uppercased on
        // the way out, like every other arm: feeds return uppercase,
        // but sources that echo the raw request currency would let a
        // lowercase `-c` value flow into an unparsable directive
        // (round-5 deep review of #1803).
        let Some(requested) = request.date else {
            let mut response = self.fetch_latest(&pair)?;
            response.currency = response.currency.to_uppercase();
            return Ok(response);
        };

        let today = jiff::ZonedDateTime::now().date();

        // 3. A price for a day that hasn't happened cannot exist:
        // refuse FUTURE dates on every source, before any coverage
        // routing. Without this, Full/Since coverage "covers" the
        // future and the dated provider endpoints get asked for it — a
        // provider that answers or clamps would have its response
        // labeled with the fabricated future date (#1794 class; deep
        // review of #1803).
        if requested > today {
            anyhow::bail!(
                "the '{}' source cannot fetch {} for the future date {requested}; \
                 prices for days that have not happened do not exist",
                self.name(),
                request.ticker
            );
        }

        // 4. Requested TODAY → latest, uniformly, on every source: the
        // latest quote IS the freshest answer for a day that is still
        // in progress, and the response carries the quote's own date —
        // never the requested one. There is deliberately NO midnight
        // "straddle" acceptance for a completed day: three review
        // rounds showed every straddle mechanism (labels clamped by
        // heuristics, process-wide latches, elapsed-time bounds) trades
        // one #1794-class mislabel for another, and the straddle only
        // ever existed as a workaround for missing historical support.
        // A batch that crosses midnight keeps working on every
        // window-capable source through the dated path; latest-only
        // sources refuse the completed day honestly, and their refusal
        // names the alternative.
        if requested == today {
            let mut response = self.fetch_latest(&pair)?;
            response.currency = response.currency.to_uppercase();
            return Ok(response);
        }

        // 5. Covered past date → window + canonical selection.
        let coverage = self.historical_coverage();
        if coverage.covers(requested) {
            let mut start = requested
                .checked_sub(jiff::Span::new().days(HISTORICAL_LOOKBACK_DAYS))
                .context("date underflow")?;
            // Never ask a source for days before its declared epoch —
            // the DateWindow contract requires consistency with
            // historical_coverage (deep review of #1803).
            if let HistoricalCoverage::Since(epoch) = coverage
                && start < epoch
            {
                start = epoch;
            }
            let window = DateWindow {
                start,
                end: requested,
            };
            let points = self.fetch_window(&pair, window)?;
            let point = select_on_or_before(points, requested).with_context(|| {
                format!(
                    "no {} quote for {} on or before {requested} in the fetched window; \
                     the market may not have traded that week",
                    self.name(),
                    pair.ticker
                )
            })?;
            return Ok(PriceResponse {
                price: point.price,
                // Uppercased like the identity arm: beancount
                // commodities are uppercase, and a lowercase -c value
                // must not flow into the emitted directive (round-4
                // deep review of #1803).
                currency: point
                    .currency
                    .unwrap_or_else(|| pair.currency.to_uppercase()),
                date: point.date,
                source: self.name().to_string(),
            });
        }

        // 6. Refuse: mislabeling the latest quote with this date is the
        // #1794 corruption. The wording tracks the coverage — a Since
        // source is NOT latest-only, its history just starts later than
        // the requested date (Copilot review). Only the None arm names
        // an example alternative (yahoo); the Since arm deliberately
        // does not, because which source covers a given asset/date pair
        // is asset-specific (round-3 review: yahoo has no 2012 crypto
        // either).
        match coverage {
            HistoricalCoverage::Since(s) => anyhow::bail!(
                "the '{}' source has no history before {s} and cannot fetch {} for \
                 {requested}; use a source whose history covers that date",
                self.name(),
                request.ticker
            ),
            _ => anyhow::bail!(
                "the '{}' source only provides the latest quote and cannot fetch {} \
                 for {requested}; drop --date, or use a source with historical \
                 support (e.g. yahoo)",
                self.name(),
                request.ticker
            ),
        }
    }
}

/// Helper function to build a User-Agent header for HTTP requests.
pub(crate) const fn user_agent() -> &'static str {
    "Mozilla/5.0 (compatible; rustledger/1.0; +https://github.com/rustledger/rustledger)"
}

/// The status and body of an HTTP response, read by [`http_get`].
#[derive(Debug)]
pub(crate) struct HttpReply {
    /// HTTP status code.
    pub(crate) status: u16,
    /// Response body, read whole (ureq's 10 MB limit applies).
    pub(crate) body: String,
}

impl HttpReply {
    /// The body of a 2xx response. Any other status is an error naming
    /// `what` (the provider and the thing fetched), the status, and the
    /// start of the body, so the provider's own message reaches the user.
    ///
    /// Each of `secrets` (the API key a source sent) is replaced in the
    /// quoted body by `[REDACTED]`: a provider or an intermediary's error
    /// page can echo the request URL, and Alpha Vantage and Quandl carry
    /// the key in its query string.
    pub(crate) fn into_success_body(self, what: &str, secrets: &[&str]) -> Result<String> {
        if (200..300).contains(&self.status) {
            return Ok(self.body);
        }
        let excerpt = body_excerpt(&redact(&self.body, secrets));
        if excerpt.is_empty() {
            anyhow::bail!("{what}: HTTP {}", self.status);
        }
        anyhow::bail!("{what}: HTTP {}: {excerpt}", self.status)
    }

    /// The JSON body of a 2xx response; see [`Self::into_success_body`].
    pub(crate) fn into_success_json(
        self,
        what: &str,
        secrets: &[&str],
    ) -> Result<serde_json::Value> {
        let body = self.into_success_body(what, secrets)?;
        serde_json::from_str(&body).with_context(|| format!("{what}: invalid JSON response"))
    }
}

/// `text` with every non-empty string in `secrets` replaced by
/// `[REDACTED]`.
fn redact(text: &str, secrets: &[&str]) -> String {
    secrets
        .iter()
        .filter(|secret| !secret.is_empty())
        .fold(text.to_string(), |text, secret| {
            text.replace(secret, "[REDACTED]")
        })
}

/// The longest error-body excerpt [`HttpReply::into_success_body`] quotes.
const MAX_ERROR_EXCERPT_CHARS: usize = 300;

/// The start of an error body on one line: whitespace runs collapsed,
/// cut at [`MAX_ERROR_EXCERPT_CHARS`] characters.
fn body_excerpt(body: &str) -> String {
    let line = body.split_whitespace().collect::<Vec<_>>().join(" ");
    match line.char_indices().nth(MAX_ERROR_EXCERPT_CHARS) {
        Some((cut, _)) => format!("{}...", &line[..cut]),
        None => line,
    }
}

/// GET `url` with the shared [`user_agent`] plus `headers`, the whole
/// request (connecting, sending, and reading the body) limited to
/// `timeout`. A zero `timeout` means no limit, as `[price] timeout = 0`
/// configures (the same convention as `cache_ttl = 0`), and so does one past
/// [`MAX_REQUEST_TIMEOUT`].
///
/// Every price source makes its requests through this function, so none
/// can block `rledger price` past its timeout (#2870). A 4xx/5xx status is
/// returned as a reply rather than an error, so the provider's error body
/// can be read (#2864); [`HttpReply::into_success_body`] turns it into an
/// error that quotes it.
///
/// # Errors
///
/// Fails if the request cannot be made or the body cannot be read. When
/// `timeout` elapses, the error says so and names the timeout.
pub(crate) fn http_get(
    url: &str,
    timeout: Duration,
    headers: &[(&str, &str)],
) -> Result<HttpReply> {
    let mut request = ureq::get(url)
        .config()
        .tls_config(ring_tls_config())
        .timeout_global(request_limit(timeout))
        .http_status_as_error(false)
        .build()
        .header("User-Agent", user_agent());
    for (name, value) in headers {
        request = request.header(*name, *value);
    }
    let mut response = request.call().map_err(|e| request_error(e, timeout))?;
    let status = response.status().as_u16();
    let body = response
        .body_mut()
        .read_to_string()
        .map_err(|e| request_error(e, timeout))?;
    Ok(HttpReply { status, body })
}

/// The TLS settings [`http_get`] gives ureq: its defaults, with rustls'
/// ring crypto provider. ureq is built without its `rustls` feature, which
/// since 3.6 forces aws-lc-rs (a C build) on every target (see the `ureq`
/// entry in the workspace `Cargo.toml`), so it has no provider of its own
/// and an https request without this one panics.
///
/// Deliberate copy: rustledger-plugin's `python/download.rs` builds the
/// same settings for its one download, because this crate's `http_get` is
/// out of its reach. Change both together, until the two share an HTTP
/// helper.
///
/// rustls 0.23.48 deprecated its ring provider ("no support for
/// post-quantum algorithms"): ring has no hybrid post-quantum key exchange.
/// It is the provider every release so far has shipped (ureq 3.5 chose it
/// internally); moving to aws-lc-rs, which has it, is a separate decision.
#[allow(deprecated)]
fn ring_tls_config() -> ureq::tls::TlsConfig {
    ureq::tls::TlsConfig::builder()
        .unversioned_rustls_crypto_provider(std::sync::Arc::new(
            rustls::crypto::ring::default_provider(),
        ))
        .build()
}

/// The longest timeout [`http_get`] applies: 100 years. ureq adds the
/// timeout to an `Instant`, which panics on overflow, and a timeout of
/// `[price] timeout = 9223372036854775807` (the largest TOML integer)
/// overflows it.
const MAX_REQUEST_TIMEOUT: Duration = Duration::from_hours(100 * 365 * 24);

/// The limit ureq is given for `timeout`: none for zero (`[price] timeout
/// = 0`) or for anything past [`MAX_REQUEST_TIMEOUT`], which no request
/// could reach anyway.
fn request_limit(timeout: Duration) -> Option<Duration> {
    (!timeout.is_zero() && timeout <= MAX_REQUEST_TIMEOUT).then_some(timeout)
}

/// A ureq error as an `anyhow` error. A timeout is reported as one
/// message naming the limit and the setting that configures it, so a
/// stalled provider reads as a timeout (ureq's own `timeout: global`
/// would only repeat it).
fn request_error(error: ureq::Error, timeout: Duration) -> anyhow::Error {
    if matches!(error, ureq::Error::Timeout(_)) {
        return anyhow::anyhow!(
            "no complete response within the {timeout:?} timeout (set by [price] timeout)"
        );
    }
    anyhow::Error::new(error)
}

/// [`http_get`] a 2xx body as text. `what` names the fetch in every error:
/// a failed request, or a non-2xx status quoting the provider's body with
/// `secrets` redacted (see [`HttpReply::into_success_body`]).
///
/// # Errors
///
/// As [`http_get`], plus any non-2xx status.
pub(crate) fn http_get_text(
    url: &str,
    timeout: Duration,
    headers: &[(&str, &str)],
    secrets: &[&str],
    what: &str,
) -> Result<String> {
    http_get(url, timeout, headers)
        .with_context(|| what.to_string())?
        .into_success_body(what, secrets)
}

/// [`http_get`] a 2xx body as JSON; see [`http_get_text`].
///
/// # Errors
///
/// As [`http_get_text`], plus a body that is not JSON.
pub(crate) fn http_get_json(
    url: &str,
    timeout: Duration,
    headers: &[(&str, &str)],
    secrets: &[&str],
    what: &str,
) -> Result<serde_json::Value> {
    http_get(url, timeout, headers)
        .with_context(|| what.to_string())?
        .into_success_json(what, secrets)
}

#[cfg(test)]
mod http_tests {
    use super::{HttpReply, MAX_REQUEST_TIMEOUT, body_excerpt, http_get, request_limit};
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::mpsc;
    use std::thread;
    use std::time::Duration;

    /// Run `http_get` on a thread and wait at most 10s for it, so a
    /// timeout that is not applied fails the test instead of hanging it.
    fn http_get_within_10s(url: String, timeout: Duration) -> anyhow::Result<HttpReply> {
        let (sender, receiver) = mpsc::channel();
        thread::spawn(move || {
            let result = http_get(&url, timeout, &[]);
            // The receiver is gone only if the test already failed.
            let _ = sender.send(result);
        });
        match receiver.recv_timeout(Duration::from_secs(10)) {
            Ok(result) => result,
            Err(mpsc::RecvTimeoutError::Timeout) => {
                panic!("the request was still waiting after 10s")
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => panic!("http_get panicked"),
        }
    }

    /// A server that takes the connection and never answers must not
    /// hang the request: the timeout ends it (#2870), and the error says
    /// it was the timeout.
    #[test]
    fn test_http_get_applies_the_timeout() {
        // Bound but never accepted: the kernel completes the TCP
        // handshake into the backlog, so the request connects and then
        // waits for a response that never comes.
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind a local listener");
        let url = format!("http://{}/", listener.local_addr().expect("local addr"));
        let err = http_get_within_10s(url, Duration::from_millis(200))
            .expect_err("a server that never answers must time out");
        assert_eq!(
            format!("{err:#}"),
            "no complete response within the 200ms timeout (set by [price] timeout)"
        );
        drop(listener);
    }

    /// `[price] timeout = 0` means no limit, as before #2870 and as
    /// `cache_ttl = 0` means no cache: a zero `Duration` given to ureq
    /// would fail every request at once.
    #[test]
    fn test_http_get_zero_timeout_means_no_limit() {
        assert_eq!(request_limit(Duration::ZERO), None);
        let (url, server) = serve_ok_after_100ms();
        let reply = http_get_within_10s(url, Duration::ZERO)
            .expect("a zero timeout must not fail the request");
        assert_eq!((reply.status, reply.body.as_str()), (200, "ok"));
        server.join().expect("the server thread");
    }

    /// A timeout too large to add to an `Instant` (the largest TOML
    /// integer is `i64::MAX` seconds) means no limit: given to ureq as-is
    /// it panics with "overflow when adding duration to instant".
    #[test]
    fn test_http_get_huge_timeout_means_no_limit() {
        for secs in [
            i64::MAX.unsigned_abs(),
            u64::MAX,
            MAX_REQUEST_TIMEOUT.as_secs() + 1,
        ] {
            assert_eq!(request_limit(Duration::from_secs(secs)), None, "{secs}s");
        }
        assert_eq!(
            request_limit(MAX_REQUEST_TIMEOUT),
            Some(MAX_REQUEST_TIMEOUT)
        );
        // The cap itself is applied, and a timeout past it is not, so
        // neither overflows inside ureq.
        for timeout in [
            MAX_REQUEST_TIMEOUT,
            Duration::from_secs(i64::MAX.unsigned_abs()),
        ] {
            let (url, server) = serve_ok_after_100ms();
            let reply = http_get_within_10s(url, timeout)
                .unwrap_or_else(|e| panic!("a {timeout:?} timeout failed the request: {e:#}"));
            assert_eq!((reply.status, reply.body.as_str()), (200, "ok"));
            server.join().expect("the server thread");
        }
    }

    /// A local server that reads one request and answers `200 ok` after
    /// 100ms, so a zero limit applied as-is fails. Returns its URL.
    fn serve_ok_after_100ms() -> (String, thread::JoinHandle<()>) {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind a local listener");
        let url = format!("http://{}/", listener.local_addr().expect("local addr"));
        let server = thread::spawn(move || {
            let (mut stream, _) = listener.accept().expect("accept the request");
            let mut request = Vec::new();
            let mut chunk = [0u8; 1024];
            while !request.ends_with(b"\r\n\r\n") {
                let read = stream.read(&mut chunk).expect("read the request");
                assert!(read > 0, "the client closed before sending its request");
                request.extend_from_slice(&chunk[..read]);
            }
            thread::sleep(Duration::from_millis(100));
            stream
                .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok")
                .expect("write the response");
        });
        (url, server)
    }

    /// No source calls ureq directly: every request goes through
    /// `http_get`, so none can skip the timeout (#2870). Reads the whole
    /// directory, so a new source file is checked too.
    #[test]
    fn test_http_get_is_the_only_request_path() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/cmd/price/sources");
        let mut checked = 0;
        for entry in std::fs::read_dir(&dir).expect("read the sources directory") {
            let path = entry.expect("a directory entry").path();
            let file = path
                .file_name()
                .and_then(|name| name.to_str())
                .expect("a UTF-8 file name")
                .to_string();
            if file == "mod.rs" || path.extension().is_none_or(|ext| ext != "rs") {
                continue;
            }
            let text = std::fs::read_to_string(&path).expect("read a source file");
            assert!(
                !text.contains("ureq::"),
                "{file} uses ureq directly; make the request with http_get"
            );
            assert!(
                text.contains("http_get"),
                "{file} makes no request through http_get"
            );
            checked += 1;
        }
        // Guards against the scan silently finding nothing.
        assert!(
            checked >= 11,
            "only {checked} source files found in {dir:?}"
        );
    }

    #[test]
    fn test_into_success_body_quotes_the_error_body() {
        let reply = HttpReply {
            status: 404,
            body: "{\"errors\": [\n  {\"message\": \"Invalid currency\"}]}".to_string(),
        };
        let err = reply
            .into_success_body("Coinbase price for XXX", &[])
            .expect_err("a 404 is an error");
        assert_eq!(
            err.to_string(),
            "Coinbase price for XXX: HTTP 404: {\"errors\": [ {\"message\": \"Invalid currency\"}]}"
        );
    }

    /// An error page that echoes the request URL must not show the API
    /// key the source put in its query string.
    #[test]
    fn test_into_success_body_redacts_the_api_key() {
        let reply = HttpReply {
            status: 502,
            body: "<p>Upstream failed for /query?symbol=AAPL&apikey=S3CRETKEY</p>".to_string(),
        };
        let err = reply
            .into_success_body("Failed to fetch quote for AAPL", &["S3CRETKEY", ""])
            .expect_err("a 502 is an error");
        assert_eq!(
            err.to_string(),
            "Failed to fetch quote for AAPL: HTTP 502: \
             <p>Upstream failed for /query?symbol=AAPL&apikey=[REDACTED]</p>"
        );
    }

    #[test]
    fn test_into_success_body_empty_error_body() {
        let reply = HttpReply {
            status: 503,
            body: " \n".to_string(),
        };
        let err = reply
            .into_success_body("TSP prices", &[])
            .expect_err("a 503 is an error");
        assert_eq!(err.to_string(), "TSP prices: HTTP 503");
    }

    #[test]
    fn test_into_success_body_passes_a_2xx_body() {
        let reply = HttpReply {
            status: 200,
            body: "ok".to_string(),
        };
        assert_eq!(reply.into_success_body("x", &[]).expect("2xx"), "ok");
    }

    #[test]
    fn test_body_excerpt_truncates_long_bodies() {
        let excerpt = body_excerpt(&"\u{e9}".repeat(400));
        assert_eq!(excerpt, format!("{}...", "\u{e9}".repeat(300)));
    }
}
#[cfg(test)]
// NOTE on clocks: the dispatch reads the wall clock internally (no
// injection seam), so each today-arm test computes "today" separately
// from the dispatch's own read. A CI run crossing local midnight
// between the two reads can flake — a known, accepted sub-second
// window (round-4 deep review of #1803); injecting a clock would
// change the public trait for a test-only concern.
mod dispatch_tests {
    use super::{
        DateWindow, HistoricalCoverage, PricePair, PricePoint, PriceSource, select_on_or_before,
    };
    use crate::cmd::price::{PriceRequest, PriceResponse};
    use anyhow::Result;
    use rust_decimal::Decimal;
    use rustledger_core::NaiveDate;

    fn request(date: Option<NaiveDate>) -> PriceRequest {
        PriceRequest {
            ticker: "AAPL".to_string(),
            currency: "USD".to_string(),
            date,
        }
    }

    /// A latest-only source whose feed labels its quote with a fixed
    /// (non-today) trading day, as a weekend feed would.
    struct LatestOnly;
    const FEED_DAY: (i32, u32, u32) = (2026, 7, 10);
    impl PriceSource for LatestOnly {
        fn name(&self) -> &'static str {
            "mock-latest"
        }
        fn description(&self) -> &'static str {
            "latest-only mock"
        }
        fn fetch_latest(&self, pair: &PricePair) -> Result<PriceResponse> {
            Ok(PriceResponse {
                price: Decimal::new(4200, 2),
                currency: pair.currency.clone(),
                date: rustledger_core::naive_date(FEED_DAY.0, FEED_DAY.1, FEED_DAY.2).unwrap(),
                source: self.name().to_string(),
            })
        }
    }

    /// A window-capable source returning a fixed unsorted series,
    /// including a point AFTER any plausible requested date.
    struct Windowed;
    impl PriceSource for Windowed {
        fn name(&self) -> &'static str {
            "mock-window"
        }
        fn description(&self) -> &'static str {
            "window mock"
        }
        fn fetch_latest(&self, _pair: &PricePair) -> Result<PriceResponse> {
            panic!("dated dispatch on a covered date must use fetch_window");
        }
        fn historical_coverage(&self) -> HistoricalCoverage {
            HistoricalCoverage::Full
        }
        fn fetch_window(&self, _pair: &PricePair, _window: DateWindow) -> Result<Vec<PricePoint>> {
            let d = |y, m, day| rustledger_core::naive_date(y, m, day).unwrap();
            Ok(vec![
                PricePoint {
                    date: d(2026, 7, 6),
                    price: Decimal::new(300, 2),
                    currency: Some("USD".to_string()),
                },
                // Deliberately after the tested request date: selection
                // must skip it (unsorted input, no early break).
                PricePoint {
                    date: d(2026, 7, 13),
                    price: Decimal::new(999, 2),
                    currency: Some("USD".to_string()),
                },
                PricePoint {
                    date: d(2026, 7, 10),
                    price: Decimal::new(500, 2),
                    currency: Some("USD".to_string()),
                },
            ])
        }
    }

    /// A source that panics on ANY fetch — proves identity answers
    /// never touch the network.
    struct NeverFetch;
    impl PriceSource for NeverFetch {
        fn name(&self) -> &'static str {
            "mock-never"
        }
        fn description(&self) -> &'static str {
            "panics on fetch"
        }
        fn fetch_latest(&self, _pair: &PricePair) -> Result<PriceResponse> {
            panic!("identity must not fetch");
        }
    }

    /// Latest-only: past and future dates refuse with the latest-quote
    /// message; today routes to `fetch_latest`, and the answer carries
    /// the FEED's day, not the requested one (#1794/#1801 semantics,
    /// now enforced by the shared dispatch instead of per-source
    /// guards).
    #[test]
    fn latest_only_refuses_past_and_future_but_serves_today() {
        let src = LatestOnly;
        let past = rustledger_core::naive_date(2000, 1, 3).unwrap();
        let err = src.fetch_price(&request(Some(past))).expect_err("refuse");
        assert!(err.to_string().contains("latest quote"), "{err}");
        assert!(err.to_string().contains("mock-latest"), "{err}");

        let today = jiff::ZonedDateTime::now().date();
        let future = today.checked_add(jiff::Span::new().days(7)).unwrap();
        assert!(src.fetch_price(&request(Some(future))).is_err());

        let response = src.fetch_price(&request(Some(today))).expect("today ok");
        assert_eq!(
            response.date,
            rustledger_core::naive_date(FEED_DAY.0, FEED_DAY.1, FEED_DAY.2).unwrap(),
            "the response carries the feed's own day, not the requested one"
        );

        assert!(src.fetch_price(&request(None)).is_ok(), "undated passes");
    }

    /// Covered dates go through the window primitive: the dispatch
    /// selects the greatest point `<= requested` from unsorted input
    /// and labels the response with THAT point's date.
    #[test]
    fn covered_date_selects_on_or_before_and_labels_with_point_date() {
        let src = Windowed;
        let requested = rustledger_core::naive_date(2026, 7, 12).unwrap();
        let response = src.fetch_price(&request(Some(requested))).expect("fetch");
        assert_eq!(response.price.to_string(), "5.00", "Friday's close");
        assert_eq!(
            response.date,
            rustledger_core::naive_date(2026, 7, 10).unwrap(),
            "labeled with the point's own date, never the requested one"
        );
    }

    /// An empty window is a hard error, never a mislabeled latest quote.
    #[test]
    fn empty_window_is_a_no_quote_error() {
        struct Empty;
        impl PriceSource for Empty {
            fn name(&self) -> &'static str {
                "mock-empty"
            }
            fn description(&self) -> &'static str {
                "empty window"
            }
            fn fetch_latest(&self, _p: &PricePair) -> Result<PriceResponse> {
                panic!("must not fall back to latest");
            }
            fn historical_coverage(&self) -> HistoricalCoverage {
                HistoricalCoverage::Full
            }
            fn fetch_window(&self, _p: &PricePair, _w: DateWindow) -> Result<Vec<PricePoint>> {
                Ok(vec![])
            }
        }
        let requested = rustledger_core::naive_date(2026, 7, 12).unwrap();
        let err = Empty
            .fetch_price(&request(Some(requested)))
            .expect_err("must refuse");
        assert!(err.to_string().contains("on or before"), "{err}");
    }

    /// `Since` coverage: a date before the epoch refuses and the
    /// message names where history begins.
    #[test]
    fn since_coverage_refuses_earlier_dates_with_epoch_in_message() {
        struct SinceSource;
        impl PriceSource for SinceSource {
            fn name(&self) -> &'static str {
                "mock-since"
            }
            fn description(&self) -> &'static str {
                "since mock"
            }
            fn fetch_latest(&self, _p: &PricePair) -> Result<PriceResponse> {
                panic!("uncovered past date must refuse, not fetch latest");
            }
            fn historical_coverage(&self) -> HistoricalCoverage {
                HistoricalCoverage::Since(rustledger_core::naive_date(1999, 1, 4).unwrap())
            }
            fn fetch_window(&self, _p: &PricePair, _w: DateWindow) -> Result<Vec<PricePoint>> {
                panic!("uncovered date must not reach fetch_window");
            }
        }
        let too_early = rustledger_core::naive_date(1980, 1, 1).unwrap();
        let err = SinceSource
            .fetch_price(&request(Some(too_early)))
            .expect_err("refuse");
        assert!(err.to_string().contains("no history before"), "{err}");
        assert!(err.to_string().contains("1999-01-04"), "{err}");
        assert!(
            !err.to_string().contains("latest quote"),
            "a Since source is not latest-only; the message must not claim it is: {err}"
        );
    }

    /// Identity pairs answer 1.0 for any past-or-today date without any
    /// fetch, on EVERY source; future identity labels refuse.
    #[test]
    fn identity_answers_without_fetching_and_refuses_future() {
        let src = NeverFetch;
        let past = rustledger_core::naive_date(2024, 6, 30).unwrap();
        let mut req = PriceRequest::new("USD", "USD");
        req.date = Some(past);
        let response = src.fetch_price(&req).expect("identity");
        assert_eq!(response.price, Decimal::ONE);
        assert_eq!(response.date, past);

        let today = jiff::ZonedDateTime::now().date();
        let future = today.checked_add(jiff::Span::new().days(7)).unwrap();
        req.date = Some(future);
        let err = src.fetch_price(&req).expect_err("future identity refuses");
        assert!(err.to_string().contains("future"), "{err}");
    }

    /// A future date refuses on EVERY source — including window-capable
    /// ones, whose coverage would otherwise "cover" it and forward the
    /// fabricated date to the provider's dated endpoint (deep review of
    /// #1803; #1794 class).
    #[test]
    fn future_dates_refuse_even_on_covered_sources() {
        struct PanicWindow;
        impl PriceSource for PanicWindow {
            fn name(&self) -> &'static str {
                "mock-covered"
            }
            fn description(&self) -> &'static str {
                "full coverage, panics on any fetch"
            }
            fn fetch_latest(&self, _p: &PricePair) -> Result<PriceResponse> {
                panic!("future date must refuse before any fetch");
            }
            fn historical_coverage(&self) -> HistoricalCoverage {
                HistoricalCoverage::Full
            }
            fn fetch_window(&self, _p: &PricePair, _w: DateWindow) -> Result<Vec<PricePoint>> {
                panic!("future date must refuse before any fetch");
            }
        }
        let future = jiff::ZonedDateTime::now()
            .date()
            .checked_add(jiff::Span::new().days(7))
            .unwrap();
        let err = PanicWindow
            .fetch_price(&request(Some(future)))
            .expect_err("refuse");
        assert!(err.to_string().contains("future"), "{err}");
    }

    /// A feed genuinely ahead of the local clock (labels tomorrow's
    /// civil day) passes through the dispatch UNTOUCHED: the response
    /// always carries the quote's own claimed day — no clamping of any
    /// kind exists since round 3 of the #1803 review deleted the
    /// straddle machinery (round-2's scoped clamp had rewritten
    /// eastmoneyfund's China-day labels).
    #[test]
    fn feed_ahead_of_local_clock_passes_through() {
        struct LabelsTomorrow;
        impl PriceSource for LabelsTomorrow {
            fn name(&self) -> &'static str {
                "mock-tomorrow"
            }
            fn description(&self) -> &'static str {
                "labels its quote with the next civil day"
            }
            fn fetch_latest(&self, pair: &PricePair) -> Result<PriceResponse> {
                Ok(PriceResponse {
                    price: Decimal::new(100, 2),
                    currency: pair.currency.clone(),
                    date: jiff::ZonedDateTime::now()
                        .date()
                        .checked_add(jiff::Span::new().days(1))
                        .unwrap(),
                    source: self.name().to_string(),
                })
            }
        }
        let today = jiff::ZonedDateTime::now().date();
        let tomorrow = today.checked_add(jiff::Span::new().days(1)).unwrap();
        let response = LabelsTomorrow
            .fetch_price(&request(Some(today)))
            .expect("today is accepted");
        assert_eq!(
            response.date, tomorrow,
            "a genuine ahead-of-clock feed label is preserved"
        );
    }

    /// The window handed to a Since source never starts before its
    /// declared epoch — the dispatch clamps the look-back (deep review
    /// of #1803: the `DateWindow` contract requires consistency with
    /// `historical_coverage`).
    #[test]
    fn since_window_start_is_clamped_to_epoch() {
        // Sync interior mutability for a cfg(test) mock capture; Cell/RefCell
        // fail the trait's Sync bound and parking_lot is not a dependency of
        // this crate.
        use std::sync::Mutex; // ratchet-allow: std-sync cfg(test) mock capture, not library code
        struct CapturesWindow(Mutex<Option<DateWindow>>);
        impl PriceSource for CapturesWindow {
            fn name(&self) -> &'static str {
                "mock-capture"
            }
            fn description(&self) -> &'static str {
                "records the window it is asked for"
            }
            fn fetch_latest(&self, _p: &PricePair) -> Result<PriceResponse> {
                panic!("covered date must use the window path");
            }
            fn historical_coverage(&self) -> HistoricalCoverage {
                HistoricalCoverage::Since(rustledger_core::naive_date(2020, 1, 6).unwrap())
            }
            fn fetch_window(&self, _p: &PricePair, w: DateWindow) -> Result<Vec<PricePoint>> {
                *self.0.lock().unwrap() = Some(w);
                Ok(vec![PricePoint {
                    date: w.end,
                    price: Decimal::ONE,
                    currency: None,
                }])
            }
        }
        let src = CapturesWindow(Mutex::new(None));
        let epoch = rustledger_core::naive_date(2020, 1, 6).unwrap();
        let requested = epoch.checked_add(jiff::Span::new().days(1)).unwrap();
        src.fetch_price(&request(Some(requested))).expect("fetch");
        let window = src.0.lock().unwrap().expect("window captured");
        assert_eq!(window.start, epoch, "look-back clamped to the epoch");
        assert_eq!(window.end, requested);
    }

    /// The selection helper itself: greatest date <= requested, order
    /// independent, currency carried through.
    #[test]
    fn select_on_or_before_picks_max_not_first() {
        let d = |day| rustledger_core::naive_date(2026, 7, day).unwrap();
        let point = |day, cents| PricePoint {
            date: d(day),
            price: Decimal::new(cents, 2),
            currency: None,
        };
        let picked =
            select_on_or_before(vec![point(10, 500), point(6, 300), point(13, 999)], d(12))
                .expect("some");
        assert_eq!(picked.date, d(10));
        assert!(select_on_or_before(vec![point(13, 999)], d(12)).is_none());
        assert!(select_on_or_before(vec![], d(12)).is_none());
    }

    /// Requested TODAY routes to `fetch_latest` on EVERY source — window
    /// capable ones included (round-3 review of #1803: uniform today
    /// semantics replaced the per-source same-day delegations and the
    /// straddle machinery; a day in progress has no close, so the
    /// latest quote labeled with its own day is the honest answer).
    #[test]
    fn today_routes_to_latest_even_on_covered_sources() {
        struct CoveredLatest;
        impl PriceSource for CoveredLatest {
            fn name(&self) -> &'static str {
                "mock-covered-latest"
            }
            fn description(&self) -> &'static str {
                "full coverage; today must still use latest"
            }
            fn fetch_latest(&self, pair: &PricePair) -> Result<PriceResponse> {
                Ok(PriceResponse {
                    price: Decimal::new(700, 2),
                    currency: pair.currency.clone(),
                    date: jiff::ZonedDateTime::now().date(),
                    source: self.name().to_string(),
                })
            }
            fn historical_coverage(&self) -> HistoricalCoverage {
                HistoricalCoverage::Full
            }
            fn fetch_window(&self, _p: &PricePair, _w: DateWindow) -> Result<Vec<PricePoint>> {
                panic!("requested==today must route to fetch_latest, not the window");
            }
        }
        let today = jiff::ZonedDateTime::now().date();
        let response = CoveredLatest
            .fetch_price(&request(Some(today)))
            .expect("today serves the latest quote");
        assert_eq!(response.price.to_string(), "7.00");
    }

    /// Identity answers accept any past-or-today label but refuse a
    /// future one — identity bypasses the main guard, so this is its
    /// own fence (round-4 deep review).
    #[test]
    fn identity_label_refuses_future_dates() {
        let today = jiff::ZonedDateTime::now().date();
        let past = rustledger_core::naive_date(2020, 1, 1).unwrap();
        let future = today.checked_add(jiff::Span::new().days(7)).unwrap();

        assert_eq!(
            super::identity_label_date("ecb", &request(Some(past))).unwrap(),
            past
        );
        assert_eq!(
            super::identity_label_date("ecb", &request(None)).unwrap(),
            today
        );
        let err = super::identity_label_date("ecb", &request(Some(future)))
            .expect_err("future labels are fabrication");
        assert!(err.to_string().contains("future"), "{err}");
    }
}

#[cfg(test)]
mod feed_date_tests {
    use super::feed_date_or_today;

    #[test]
    fn parses_bare_date_and_timestamp_prefix() {
        let expected = rustledger_core::naive_date(2024, 1, 15).unwrap();
        assert_eq!(feed_date_or_today(Some("2024-01-15")), expected);
        // Alpha Vantage "6. Last Refreshed" shape.
        assert_eq!(feed_date_or_today(Some("2024-01-15 10:30:00")), expected);
    }

    /// An explicit fallback is honored — a DATED fetch must fall back
    /// to the requested day, not today (deep review of #1803: a
    /// today-fallback on a historical response gets discarded by the
    /// on-or-before selection).
    #[test]
    fn explicit_fallback_is_used_for_missing_fields() {
        let fallback = rustledger_core::naive_date(2015, 8, 14).unwrap();
        assert_eq!(super::feed_date_or(None, fallback), fallback);
        assert_eq!(super::feed_date_or(Some("garbage"), fallback), fallback);
        assert_eq!(
            super::feed_date_or(Some("2015-08-14 16:00:00"), fallback),
            fallback
        );
    }

    /// URL metacharacters in tickers/currencies refuse at the dispatch
    /// before any routing — a crafted value must not rewrite a provider
    /// request's parameters (deep review of #1804). Real ticker shapes
    /// (dots, dashes, colons, slashes, equals) pass.
    #[test]
    fn url_metacharacters_are_refused() {
        for bad in [
            "000001&endDate=2019-01-01",
            "USD?x=1",
            "AAPL#frag",
            "BTC%2DUSD",
            "EUR USD",
            "",
        ] {
            assert!(
                super::reject_url_metacharacters("ticker", bad).is_err(),
                "must refuse {bad:?}"
            );
        }
        for good in [
            "BRK.B",
            "BTC-USD",
            "EUR_USD",
            "CRYPTO:BTC",
            "WIKI/AAPL",
            "EURUSD=X",
        ] {
            assert!(
                super::reject_url_metacharacters("ticker", good).is_ok(),
                "must allow {good:?}"
            );
        }
    }

    /// Absent, short, or malformed fields fall back to today instead of
    /// erroring — the date label degrades, the price still flows.
    #[test]
    fn falls_back_to_today_on_missing_or_malformed() {
        let today = jiff::ZonedDateTime::now().date();
        assert_eq!(feed_date_or_today(None), today);
        assert_eq!(feed_date_or_today(Some("")), today);
        assert_eq!(feed_date_or_today(Some("2024")), today);
        assert_eq!(feed_date_or_today(Some("not-a-date-at-all")), today);
        // Multibyte content at the 10-byte boundary must not panic.
        assert_eq!(feed_date_or_today(Some("2024-01-1é 10:30:00")), today);
    }
}

#[cfg(test)]
mod capability_wiring_tests {
    use super::HistoricalCoverage;
    use crate::cmd::price::{PriceConfig, PriceRequest, PriceSourceRegistry};

    /// Drift guard (#1801 reviews, rearchitected in #1802): every
    /// builtin that declares NO historical coverage must refuse a dated
    /// fetch through the shared dispatch, before any network I/O — a
    /// hermetic dated fetch fails with the refusal message. A source
    /// that wrongly declared coverage would instead surface a
    /// network/parse error here.
    #[test]
    fn latest_only_builtins_refuse_dated_fetches() {
        let registry = PriceSourceRegistry::new(&PriceConfig::default());
        let past = rustledger_core::naive_date(2000, 1, 3).expect("valid date");
        for name in ["coincap", "coinmarketcap", "oanda"] {
            let source = registry
                .get(name)
                .unwrap_or_else(|| panic!("builtin source '{name}' must exist"));
            assert_eq!(
                source.historical_coverage(),
                HistoricalCoverage::None,
                "'{name}' is expected to be latest-only; if it grew historical \
                 support, move it to the capable list below"
            );
            let request = PriceRequest {
                ticker: "AAPL".to_string(),
                currency: "USD".to_string(),
                date: Some(past),
            };
            let err = source
                .fetch_price(&request)
                .expect_err("dated fetch must be refused before any I/O");
            assert!(
                err.to_string().contains("latest quote"),
                "source '{name}' did not refuse through the dispatch: {err}"
            );
        }
    }

    /// The capable builtins declare their coverage as data. Today the
    /// only consumer is the trait's canonical dispatch (refusal before
    /// network I/O); future introspection callers — dry-run validation,
    /// fallback-chain skipping — can rely on the same declarations once
    /// wired (they are NOT wired yet; round-2 review of #1803 caught
    /// this comment overclaiming).
    #[test]
    fn historical_capable_builtins_declare_coverage() {
        let registry = PriceSourceRegistry::new(&PriceConfig::default());
        let coverage = |name: &str| registry.get(name).expect(name).historical_coverage();
        assert_eq!(coverage("yahoo"), HistoricalCoverage::Full);
        // Coinbase launched January 2015; earlier dates get the clean
        // capability refusal instead of a raw provider error.
        assert_eq!(
            coverage("coinbase"),
            HistoricalCoverage::Since(rustledger_core::naive_date(2015, 1, 1).unwrap())
        );
        // Frankfurter serves EU-reference history from 1999-01-04.
        assert_eq!(
            coverage("ratesapi"),
            HistoricalCoverage::Since(rustledger_core::naive_date(1999, 1, 4).unwrap())
        );
        // The remaining table rows of #1802, ported in the source-ports
        // PR: ecb shares ratesapi's EU-reference epoch; the rest carry
        // provider-defined history (per-ticker gaps surface as clean
        // no-quote/refusal errors at fetch).
        assert_eq!(
            coverage("ecb"),
            HistoricalCoverage::Since(rustledger_core::naive_date(1999, 1, 4).unwrap())
        );
        assert_eq!(coverage("alphavantage"), HistoricalCoverage::Full);
        assert_eq!(coverage("quandl"), HistoricalCoverage::Full);
        assert_eq!(coverage("tsp"), HistoricalCoverage::Full);
        assert_eq!(coverage("eastmoneyfund"), HistoricalCoverage::Full);
    }
}
