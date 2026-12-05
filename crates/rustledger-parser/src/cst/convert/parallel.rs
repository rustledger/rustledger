//! The loader's streamed parse (ADR-0011) with a file's items parsed
//! on up to [`PARALLEL_PARSE_THREADS`] threads (on by default in the loader
//! for files of two of the smallest regions, 128 KiB, or more;
//! `RLEDGER_PARALLEL_PARSE=0` turns it off,
//! `RLEDGER_PARSE_THREADS` changes the cap).
//!
//! A streamed parse converts a file a chunk of top-level items at a time, and
//! any item boundary can end a chunk without changing the result (the
//! `streamed_parse_parity` guards run every boundary as one). The parallel
//! parse cuts the file into **regions** of [`parallel_region_bytes`] at
//! likely item boundaries found by a byte scan ([`region_starts`]), and runs
//! the streamed parse of each region (`convert_streamed_region`: the same
//! builder, recorder and `Conversion::chunk`, started at the region's start
//! and stopped at the first item boundary at or past the next one's) on the
//! rayon pool. The regions' results are then appended in order and the
//! whole-file `Conversion::finish` runs once, as in the sequential parse.
//!
//! Each region's parse is **speculative**: it assumes its start is an item
//! boundary of the whole parse, where nothing is carried in. The merge checks
//! both against the region before it and re-runs the region from the real
//! boundary, with the real carried state, when either fails. So the byte
//! scan decides only how much runs in parallel, never the result. What a
//! region boundary has to carry, rule by rule (ADR-0011's cross-item rules):
//!
//! | Rule | Across a region boundary |
//! |------|--------------------------|
//! | `open_body_holds_a_failed_line` | a region never stops right after an `open` (the builder's chunk rule) |
//! | `previous_line_is_a_gap` (a multi-line string) | a region never stops after an item whose last line starts inside a multi-line string (the builder's chunk rule, #3203) |
//! | `report_no_metadata_continuations` | the carried lines are the previous region's `no_meta_carried`: a region assumed none, and is re-run when there are some |
//! | `report_invalid_dates` | the same for `dates_carry` |
//! | the recorder's lookahead | a region reads past its end like any chunk; what it recorded there is dropped, and the next region records it again |
//! | lexer state across lines | a region stops only where no line-at-a-time span crosses (`KindTokenIter::restartable_at`) |
//! | `pushtag` / `pushmeta`, error order, span fixup, the oracle | in `finish`, once, over the appended results |
//!
//! The token cache is per region, and so is the account and currency table
//! (`ParseStrings`), which takes a name it has not met yet from one table
//! all the regions share (`SharedNames`), so equal names come out on one
//! allocation across the whole file. Both decide which equal values share an
//! allocation, never a value.

use super::{
    Conversion, STREAMED_CHUNK_BYTES, STREAMED_MAX_CACHED_TOKENS, convert_streamed_region,
};
use crate::ParseResult;

/// The largest region, in bytes of source: a file of 4 MiB or more is cut
/// into regions of this size ([`PARALLEL_REGIONS_PER_FILE`]).
///
/// Wall time is flat from 256 KiB to 1 MiB on the 1M-transaction hledger
/// journal; peak RSS is lowest at 512 KiB (smaller regions pay their caches
/// more often, larger ones keep more results in flight).
pub const PARALLEL_REGION_BYTES: usize = 512 << 10;

/// The smallest region, in bytes of source. It sets the smallest file
/// parsed in parallel: two regions, 128 KiB, about 700 transactions of
/// hledger's benchmark shape.
///
/// From a sweep of 32 KiB to 512 KiB regions on 2 and 4 threads, over the
/// hledger, simple and metadata profile shapes from 100 to a million
/// transactions (`rledger check --no-cache`, 16-core machine, medians): at
/// 64 KiB every file of two regions or more is faster than the sequential
/// parse, on 2 threads and on 4. At 1,000 to 5,000 transactions (180 to
/// 750 KB, all on one thread under 512 KiB regions) wall time falls by 14%
/// to 38%, for 13% to 36% more CPU time and 1 to 3 MB more peak RSS.
/// 32 KiB still gains on a 100 KB file, but costs a 55 KB one about 0.5 ms,
/// and 5% to 10% more CPU time than 64 KiB on larger files.
pub const PARALLEL_MIN_REGION_BYTES: usize = 64 << 10;

/// How many regions a file is cut into, within the region bounds.
///
/// A region is the file's size over this, within
/// [`PARALLEL_MIN_REGION_BYTES`] and [`PARALLEL_REGION_BYTES`] (so a file
/// of 512 KiB to 4 MiB has eight). Eight is two per thread at the default
/// cap, one wave of the merge: enough that a thread finishing early takes
/// up another region, few enough that each pays its caches once.
///
/// No one region size fits every file. 64 KiB is the fastest at 1 MB but
/// 6% to 19% slower than 512 KiB from 3 to 17 MB (hledger's benchmark
/// ledger: 58.8 against 49.5 ms at 20,000 transactions, 272 against 244 ms
/// at 100,000), and 512 KiB leaves a file under 1 MiB on one thread. An
/// eighth of the file matches or beats the faster of the two on every file
/// of the sweep, 0.9 to 17 MB. In ms against 512 KiB regions: hledger's
/// benchmark ledger at 10,000 transactions (1.7 MB) 25.6 against 29.6 (41.2
/// sequential); hledger's profile shape at 10,000 (1.4 MB) 23.4 against
/// 25.3, at 20,000 (2.9 MB) 42.5 against 44.6; the simple shape at 10,000
/// (1.0 MB, on one thread before) 17.4 against 26.8; the metadata shape at
/// 5,000 (1.6 MB) 19.7 against 21.4.
pub const PARALLEL_REGIONS_PER_FILE: usize = 8;

/// The region size [`parse_streamed_parallel`] cuts a text of `len` bytes
/// into ([`PARALLEL_REGIONS_PER_FILE`]).
#[must_use]
pub const fn parallel_region_bytes(len: usize) -> usize {
    let region = len / PARALLEL_REGIONS_PER_FILE;
    if region < PARALLEL_MIN_REGION_BYTES {
        PARALLEL_MIN_REGION_BYTES
    } else if region > PARALLEL_REGION_BYTES {
        PARALLEL_REGION_BYTES
    } else {
        region
    }
}

/// The most regions of one file parsed at once, by default.
///
/// Four threads give most of the wall-time gain (on hledger's 1M-transaction
/// journal, `check` takes 3.53 s sequential, 2.45 s on 4 threads, 2.16 s on
/// 16), for +17% CPU time against +80% on 16 and a few percent of peak RSS:
/// past four, what is left of the wall time is the sequential rest of the
/// load (booking, validation), and the extra threads only add CPU.
pub const PARALLEL_PARSE_THREADS: usize = 4;

/// Regions parsed, and regions run again because the speculation failed,
/// since the process started (for the parity tests, which assert that the
/// parallel path ran).
static REGIONS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static RERUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// `(regions, re-runs)` of every parallel parse so far, process-wide.
#[doc(hidden)]
#[must_use]
pub fn parallel_parse_stats() -> (usize, usize) {
    use std::sync::atomic::Ordering::Relaxed;
    (REGIONS.load(Relaxed), RERUNS.load(Relaxed))
}

/// [`super::parse_streamed_without_occurrences`], up to `max_threads`
/// regions at a time on the rayon pool (module docs;
/// [`PARALLEL_PARSE_THREADS`] is the loader's default). Same result.
///
/// Regions of [`parallel_region_bytes`] of the text's length. A text
/// shorter than two of the smallest regions (128 KiB), or fewer than two
/// threads (`max_threads` or the pool's), takes the sequential streamed
/// parse.
///
/// `build`: as for [`super::parse_streamed_without_occurrences`]
/// (ADR-0012, ADR-0013), the caller's choice.
#[must_use]
pub fn parse_streamed_parallel(
    source: &str,
    max_threads: usize,
    build: super::StreamedBuild,
) -> ParseResult {
    parse_streamed_parallel_with(
        source,
        STREAMED_CHUNK_BYTES,
        STREAMED_MAX_CACHED_TOKENS,
        parallel_region_bytes(source.len()),
        max_threads,
        build,
    )
}

/// [`parse_streamed_parallel`] with its settings given (the streamed
/// parse's two, `region_bytes`, the size of a region, `max_threads`, and
/// `build`).
#[doc(hidden)]
#[must_use]
pub fn parse_streamed_parallel_with(
    source: &str,
    chunk_bytes: usize,
    max_cached_tokens: usize,
    region_bytes: usize,
    max_threads: usize,
    build: super::StreamedBuild,
) -> ParseResult {
    if let Some(oversized) = super::oversized_source(source) {
        return oversized;
    }
    let (stripped, has_leading_bom) = crate::bom::strip_leading(source);
    // A text of fewer than two regions, or one thread, gains nothing: each
    // region pays for its own caches and the merge copies the results
    // (about 2.5% more instructions on one thread). Decided before asking
    // the pool its size, which starts the pool: a small file never does.
    //
    // Otherwise at most this many regions in flight, and never more than
    // the pool has, so a file parsed inside the loader's parallel include
    // parse shares the same threads rather than adding any.
    let threads = if stripped.len() < 2 * region_bytes || max_threads < 2 {
        1
    } else {
        max_threads.min(pool_threads())
    };
    let starts = if threads < 2 {
        vec![0]
    } else {
        region_starts(stripped, region_bytes)
    };
    if starts.len() < 2 {
        return super::parse_streamed_with(source, chunk_bytes, max_cached_tokens, build);
    }
    // Whether this parse is the outermost one on its thread (the oracle's
    // reconciliation runs only there), decided now, with the guard released
    // before the regions run: a rayon thread waiting for them can take up
    // another task meanwhile, a whole parse of another file (the loader
    // parses included files in parallel) among them, and that one would see
    // this guard's depth and skip its reconciliation.
    let outermost = super::super::oracle::NestingGuard::enter().is_outermost();
    // One table of account and currency names for every region (`SharedNames`).
    #[cfg(all(feature = "parallel", not(target_family = "wasm")))]
    let new_strings = {
        let names = std::sync::Arc::new(super::super::green::SharedNames::new());
        move || super::super::green::ParseStrings::sharing(names.clone())
    };
    #[cfg(not(all(feature = "parallel", not(target_family = "wasm"))))]
    let new_strings = super::super::green::ParseStrings::new;
    let new_conversion = || {
        let mut conversion = Conversion {
            strings: new_strings(),
            ..Conversion::new(
                source,
                stripped,
                has_leading_bom,
                /* collect_occurrences = */ false,
                /* use_green = */ true,
            )
        };
        build.apply(&mut conversion, stripped);
        conversion
    };
    let stop_of = |k: usize| starts.get(k + 1).copied().unwrap_or(usize::MAX);
    let run = |k: usize| {
        let mut conversion = new_conversion();
        let (end, _) = convert_streamed_region::<true>(
            &mut conversion,
            starts[k],
            stop_of(k),
            chunk_bytes,
            max_cached_tokens,
        );
        (conversion, end)
    };
    // The regions run in waves of two per thread, each appended and dropped
    // before the next: all of them at once held every region's directives
    // next to the merged copy (+15% peak RSS on a 1M-transaction journal).
    // Two per thread, so a thread that finishes early takes up another; one
    // per thread left threads idle at the end of a wave.
    let wave = 2 * threads;
    let mut whole = new_conversion();
    let mut at = 0;
    let mut first = 0;
    while first < starts.len() && at < stripped.len() {
        let last = (first + wave).min(starts.len());
        let parts = map_in_order(first..last, threads, &run);
        REGIONS.fetch_add(last - first, std::sync::atomic::Ordering::Relaxed);
        for (k, (part, end)) in (first..last).zip(parts) {
            if at >= stripped.len() {
                // A region before ran to the end of the text.
                break;
            }
            let (part, end) = if starts[k] == at && whole.carries_nothing() {
                (part, end)
            } else {
                // The speculation failed: the region before ended elsewhere,
                // or hands this one state. Run it again from where it really
                // starts.
                drop(part);
                RERUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let mut conversion = new_conversion();
                conversion.dates_carry = std::mem::take(&mut whole.dates_carry);
                conversion.no_meta_carried = std::mem::take(&mut whole.no_meta_carried);
                let (end, _) = convert_streamed_region::<true>(
                    &mut conversion,
                    at,
                    stop_of(k),
                    chunk_bytes,
                    max_cached_tokens,
                );
                (conversion, end)
            };
            whole.append(part);
            at = end;
        }
        if first == 0 && at > 0 {
            // Sized once from the first wave, so the result does not grow by
            // doubling (two copies at each step).
            whole.reserve_by_estimate(at, stripped.len());
        }
        first = last;
    }
    debug_assert_eq!(at, stripped.len(), "the regions cover the text");
    let root = rowan::GreenNode::new(crate::SyntaxKind::SOURCE_FILE.into(), []);
    // `finish` runs the reconciler, whose own parses are nested in this one.
    let _nesting = super::super::oracle::NestingGuard::enter();
    whole.finish(outermost, root)
}

/// `run` over `range`, in order, on `threads` rayon tasks that each take
/// the next index until none is left: at most `threads` runs at once, on
/// the pool's own threads. Without the `parallel` feature, on this thread.
#[cfg(all(feature = "parallel", not(target_family = "wasm")))]
fn map_in_order<T: Send>(
    range: std::ops::Range<usize>,
    threads: usize,
    run: &(dyn Fn(usize) -> T + Sync),
) -> Vec<T> {
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let first = range.start;
    let slots: Vec<parking_lot::Mutex<Option<T>>> = range
        .clone()
        .map(|_| parking_lot::Mutex::new(None))
        .collect();
    let next = AtomicUsize::new(first);
    // The caller's place in the input, for a drift guard's report on a pool
    // thread (`rustledger_core::fast_paths::enter_context`).
    let context = rustledger_core::fast_paths::verifying()
        .then(rustledger_core::fast_paths::current_context)
        .flatten();
    (0..threads.min(range.len())).into_par_iter().for_each(|_| {
        let _context = context
            .clone()
            .map(rustledger_core::fast_paths::enter_context);
        loop {
            let k = next.fetch_add(1, Ordering::Relaxed);
            if k >= range.end {
                break;
            }
            let value = run(k);
            *slots[k - first].lock() = Some(value);
        }
    });
    slots
        .into_iter()
        .map(|slot| {
            #[allow(clippy::expect_used)]
            slot.into_inner().expect("every index of the range was run")
        })
        .collect()
}

#[cfg(not(all(feature = "parallel", not(target_family = "wasm"))))]
fn map_in_order<T: Send>(
    range: std::ops::Range<usize>,
    _threads: usize,
    run: &(dyn Fn(usize) -> T + Sync),
) -> Vec<T> {
    range.map(run).collect()
}

/// The threads of the pool the regions run on.
#[cfg(all(feature = "parallel", not(target_family = "wasm")))]
fn pool_threads() -> usize {
    rayon::current_num_threads()
}

/// Without the pool (no `parallel` feature, or a wasm target, which has no
/// threads), one thread: every text takes the sequential parse.
#[cfg(not(all(feature = "parallel", not(target_family = "wasm"))))]
const fn pool_threads() -> usize {
    1
}

impl Conversion<'_> {
    /// Reserves room for the results of `total` bytes of text, from what
    /// the first `done` bytes produced (plus 5%).
    fn reserve_by_estimate(&mut self, done: usize, total: usize) {
        let estimate = |len: usize| {
            // At most the whole text's share of what the first part made,
            // so never more than a small multiple of the text's length.
            let scaled = usize::try_from(len as u128 * total as u128 / done as u128).unwrap_or(0);
            scaled.saturating_add(scaled / 20).saturating_sub(len)
        };
        self.directives.reserve(estimate(self.directives.len()));
        self.converted.reserve(estimate(self.converted.len()));
        self.all_starts.reserve(estimate(self.all_starts.len()));
    }

    /// Whether the next chunk is handed nothing (`dates_carry`,
    /// `no_meta_carried`).
    const fn carries_nothing(&self) -> bool {
        self.dates_carry.is_empty() && self.no_meta_carried.is_empty()
    }

    /// Appends `part`, the conversion of the text after this one's, as if
    /// its chunks had been converted here: every result in order, and what
    /// it carries to the next chunk.
    fn append(&mut self, part: Self) {
        let Self {
            directives,
            converted,
            all_starts,
            options,
            includes,
            plugins,
            comments,
            errors,
            currency_occurrences,
            account_occurrences,
            state_nodes,
            dates_carry,
            no_meta_carried,
            ..
        } = part;
        self.directives.extend(directives);
        self.converted.append(converted);
        self.all_starts.append(all_starts);
        self.options.extend(options);
        self.includes.extend(includes);
        self.plugins.extend(plugins);
        self.comments.extend(comments);
        self.errors.extend(errors);
        self.currency_occurrences.extend(currency_occurrences);
        self.account_occurrences.extend(account_occurrences);
        self.state_nodes.extend(state_nodes);
        self.dates_carry = dates_carry;
        self.no_meta_carried = no_meta_carried;
    }
}

/// Where the regions start: 0, then, about every `region_bytes`, the first
/// likely item boundary (`likely_boundary_from`). A guess: the merge checks
/// each one.
fn region_starts(text: &str, region_bytes: usize) -> Vec<usize> {
    let bytes = text.as_bytes();
    let mut starts = vec![0];
    if region_bytes == 0 {
        return starts;
    }
    let mut target = region_bytes;
    while target < bytes.len() {
        let Some(start) = likely_boundary_from(bytes, target) else {
            break;
        };
        starts.push(start);
        target = start.saturating_add(region_bytes);
    }
    // A last region much smaller than the others is folded into the one
    // before (it is the same work either way, in one task fewer).
    if starts.len() > 2
        && let Some(&last) = starts.last()
        && bytes.len() - last < region_bytes / 4
    {
        starts.pop();
    }
    starts
}

/// The first line start at or after `from` that most likely ends a
/// transaction: right after its last indented body line, with only blank and
/// column-0 comment lines between there and the next dated line. Such a
/// boundary carries nothing to the next item (not after an `open`, nor after
/// a directive whose next line `report_no_metadata_continuations` reads).
fn likely_boundary_from(bytes: &[u8], from: usize) -> Option<usize> {
    // The first line start at or after `from`.
    let mut line = if from == 0 || bytes.get(from - 1) == Some(&b'\n') {
        from
    } else {
        from + memchr_newline(&bytes[from..])? + 1
    };
    // Whether the last header seen is a transaction's (None: none seen yet,
    // the scan started inside an item), and the end of the last body line of
    // that transaction, while only blank and comment lines follow it.
    let mut in_transaction: Option<bool> = None;
    let mut body_end: Option<usize> = None;
    let mut after_body = false;
    while line < bytes.len() {
        let end = memchr_newline(&bytes[line..]).map_or(bytes.len(), |n| line + n + 1);
        let text = &bytes[line..end];
        match text.first() {
            Some(b' ' | b'\t' | b'\r' | b'\n') => {
                let content = text
                    .iter()
                    .position(|b| !matches!(b, b' ' | b'\t' | b'\r' | b'\n'));
                match content.map(|i| text[i]) {
                    // A blank line: trivia.
                    None => after_body = false,
                    // An indented comment: the item's right after its body,
                    // else trivia (or not: no guess).
                    Some(b';') => {
                        if after_body {
                            body_end = Some(end);
                        } else {
                            body_end = None;
                        }
                    }
                    Some(_) => {
                        body_end = (in_transaction == Some(true)).then_some(end);
                        after_body = true;
                    }
                }
            }
            Some(b';') => after_body = false,
            Some(b) if b.is_ascii_digit() => {
                if let Some(boundary) = body_end {
                    return Some(boundary);
                }
                in_transaction = Some(is_transaction_header(text));
                after_body = true;
            }
            _ => {
                in_transaction = Some(false);
                body_end = None;
                after_body = false;
            }
        }
        line = end;
    }
    None
}

/// Whether `line` (a column-0 line starting with a digit) looks like a
/// transaction's header: a date, blanks, then a flag `*` or `!` or `txn`.
fn is_transaction_header(line: &[u8]) -> bool {
    let date_end = line
        .iter()
        .position(|b| !(b.is_ascii_digit() || matches!(b, b'-' | b'/')))
        .unwrap_or(line.len());
    let rest = &line[date_end..];
    let flag_at = rest
        .iter()
        .position(|b| !matches!(b, b' ' | b'\t'))
        .unwrap_or(rest.len());
    if flag_at == 0 {
        return false;
    }
    let rest = &rest[flag_at..];
    matches!(rest.first(), Some(b'*' | b'!')) || rest.starts_with(b"txn ")
}

fn memchr_newline(bytes: &[u8]) -> Option<usize> {
    memchr::memchr(b'\n', bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_region_starts_finds_transaction_ends() {
        let txn = "2024-01-01 * \"x\"\n  Assets:A  1 USD\n  Assets:B\n\n";
        let text = txn.repeat(100);
        let starts = region_starts(&text, 200);
        assert!(starts.len() > 2);
        for &s in &starts[1..] {
            // Right after a body line, before the blank line.
            assert!(text[s..].starts_with('\n'), "{s}");
            assert!(text[..s].ends_with("Assets:B\n"));
        }
    }

    #[test]
    fn test_parallel_region_bytes_is_an_eighth_within_bounds() {
        const KIB: usize = 1 << 10;
        // Under 1 MiB: the smallest region, so 128 KiB is two regions.
        assert_eq!(parallel_region_bytes(0), PARALLEL_MIN_REGION_BYTES);
        assert_eq!(parallel_region_bytes(128 * KIB), 64 * KIB);
        assert_eq!(parallel_region_bytes(512 * KIB), 64 * KIB);
        // 512 KiB to 4 MiB: eight regions.
        assert_eq!(parallel_region_bytes(1_716_000), 1_716_000 / 8);
        assert_eq!(parallel_region_bytes(4096 * KIB), 512 * KIB);
        // Over 4 MiB: the largest region.
        assert_eq!(parallel_region_bytes(17_060_237), PARALLEL_REGION_BYTES);
        assert_eq!(parallel_region_bytes(usize::MAX), PARALLEL_REGION_BYTES);
    }

    #[test]
    fn test_region_starts_skips_after_open() {
        let text = format!(
            "{}2024-01-01 open Assets:A\n  k: 1\n\n2024-01-02 * \"x\"\n  Assets:A  1 USD\n  Assets:B\n\n2024-01-03 * \"y\"\n",
            ";".repeat(10)
        );
        let starts = region_starts(&text, 5);
        let after_txn = text.find("2024-01-03").map(|i| i - 1);
        assert_eq!(starts.get(1).copied(), after_txn);
    }
}
