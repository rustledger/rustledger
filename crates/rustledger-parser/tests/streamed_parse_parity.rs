//! The loader's streamed parse (ADR-0011,
//! `parse_streamed_without_occurrences`, which converts the tree a chunk of
//! top-level items at a time and drops each chunk's tree) reports exactly
//! what the whole-tree lean parse (`parse_without_occurrences`) reports:
//! directives with their spans, errors in order, options, includes, plugins,
//! comments, warnings, the BOM flag and the defect spans. Every comparison
//! runs at several chunk sizes, the smallest one item per chunk, and with the
//! tree builder's token cache trimmed after every chunk.
//!
//! `STREAMED_PARITY_DIRS` (colon-separated) adds every file under those
//! directories to `streamed_equals_whole_on_files` (the fuzz and compat
//! corpora); without it the test reads the ledgers tracked in the repo. CI
//! sets it in the `parse-error-parity` job (`compat.yml`), over the pinned
//! fuzz corpus and the compat corpus. The generated-ledger property test
//! runs in every `cargo test`; `STREAMED_PARITY_CASES` raises its count.
//!
//! The parallel streamed parse (`parse_streamed_parallel_with`, a file's
//! regions on the rayon pool) is held to the same result, on pools of 1, 2,
//! 4 and 16 threads, with the loader's cap of 4 regions in flight and with
//! none, and at several region sizes, the smallest a region per item
//! boundary the region scan finds. It needs the crate's `parallel` feature
//! (without it every region runs on the calling thread, and a one-thread
//! pool takes the sequential parse); the CI job that sets
//! `STREAMED_PARITY_DIRS` builds with it and asserts that regions ran.

use proptest::prelude::*;
use rustledger_parser::{
    ParseResult, parse_streamed_parallel_with, parse_streamed_with, parse_without_occurrences,
};

/// `(chunk_bytes, max_cached_tokens)`: one item per chunk with and without
/// trimming the cache, small chunks, and the loader's default.
const CONFIGS: [(usize, usize); 4] = [(0, usize::MAX), (0, 0), (100, 8), (2_048, 16_384)];

fn observables(r: &ParseResult) -> Vec<(&'static str, String)> {
    vec![
        ("directives", format!("{:?}", r.directives)),
        ("errors", format!("{:?}", r.errors)),
        ("options", format!("{:?}", r.options)),
        ("includes", format!("{:?}", r.includes)),
        ("plugins", format!("{:?}", r.plugins)),
        ("comments", format!("{:?}", r.comments)),
        ("warnings", format!("{:?}", r.warnings)),
        ("has_leading_bom", format!("{:?}", r.has_leading_bom)),
        ("defect_spans", format!("{:?}", r.__defect_spans())),
    ]
}

/// The parallel parse's settings: `(chunk_bytes, max_cached_tokens,
/// region_bytes, max_threads)`. Regions of 1 byte start at every boundary
/// the region scan finds; one item per chunk with the cache trimmed, small
/// chunks, and the loader's chunk settings and thread cap.
const PARALLEL_CONFIGS: [(usize, usize, usize, usize); 4] = [
    (0, 0, 1, usize::MAX),
    (2_048, 16_384, 1, rustledger_parser::PARALLEL_PARSE_THREADS),
    (100, 8, 300, usize::MAX),
    (
        2_048,
        16_384,
        4_096,
        rustledger_parser::PARALLEL_PARSE_THREADS,
    ),
];

/// Thread pools of 1, 2, 4 and 16 threads, with the big stacks
/// [`compare_on_big_stack`] explains.
fn pools() -> &'static [rayon::ThreadPool] {
    static POOLS: std::sync::OnceLock<Vec<rayon::ThreadPool>> = std::sync::OnceLock::new();
    POOLS.get_or_init(|| {
        [1, 2, 4, 16]
            .into_iter()
            .map(|n| {
                rayon::ThreadPoolBuilder::new()
                    .num_threads(n)
                    .stack_size(64 << 20)
                    .build()
                    .expect("build a thread pool")
            })
            .collect()
    })
}

/// The first field the streamed parse reports differently, per config.
fn differences(source: &str) -> Vec<String> {
    let whole = observables(&parse_without_occurrences(source));
    let mut out = Vec::new();
    let mut compare = |config: String, other: &ParseResult| {
        for ((name, a), (_, b)) in whole.iter().zip(&observables(other)) {
            if a != b {
                out.push(format!(
                    "{config}: {name} differs\n whole:    {a}\n streamed: {b}"
                ));
                break;
            }
        }
    };
    // The tree-less loader parse (ADR-0012, the loader's default) and the
    // tree path are each held to the whole-tree parse at every setting.
    for treeless in [false, true] {
        for (chunk, max_tokens) in CONFIGS {
            let streamed = parse_streamed_with(source, chunk, max_tokens, treeless);
            compare(
                format!("treeless={treeless} chunk={chunk} max_tokens={max_tokens}"),
                &streamed,
            );
        }
        for pool in pools() {
            for (chunk, max_tokens, region, max_threads) in PARALLEL_CONFIGS {
                let parallel = pool.install(|| {
                    parse_streamed_parallel_with(
                        source,
                        chunk,
                        max_tokens,
                        region,
                        max_threads,
                        treeless,
                    )
                });
                compare(
                    format!(
                        "treeless={treeless} parallel pool={} max_threads={max_threads} chunk={chunk} max_tokens={max_tokens} region={region}",
                        pool.current_num_threads()
                    ),
                    &parallel,
                );
            }
        }
    }
    out
}

#[test]
fn test_streamed_parse_simple_cases() {
    let cases = [
        "",
        "\n",
        "; only a comment",
        "\u{feff}2024-01-01 open Assets:A\n",
        "  2024-01-01 open Assets:A\n2024-01-02 open Assets:B\n",
        "pushtag #t\n2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\npoptag #t\n",
        "pushmeta k: 1\n2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n",
        "pushtag #t\n2024-01-01 open Assets:A\n",
        "poptag #t\n",
        "option \"title\" \"t\"\n  kk: 1\n2024-01-01 open Assets:A\n",
        "2024-01-01 open Assets:A\n\n\n; c\n\n2024-01-02 close Assets:A\n; tail\n",
        "2024-13-01 open Assets:A\n2024-01-01 open Assets:B $x\n",
        "2024-01-01 * \"x\"\n  k: 1\n  k: 2\n  Assets:A 1 USD {\n  Assets:B\n",
        "2024-01-01 open Assets:A\r\n2024-01-02 open Assets:B\r\n",
        "include \"other.beancount\"\nplugin \"p\" \"cfg\"\n",
        "2024-01-01 open Assets:A\n\u{feff}2024-01-02 open Assets:B\n",
        "garbage\n  more garbage\n* org heading\n2024-01-01 open Assets:A",
        // Region boundaries after a transaction, with state carried over them.
        "2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n\n2024-01-02 * \"y\"\n  Assets:A 1 USD\n  Assets:B\n",
        "pushtag #t\n2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n2024-01-02 * \"y\"\n  Assets:A 1 USD\n  Assets:B\n",
        "2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n  ; c\n\n  ; d\n2024-02-30 * \"y\"\n  Assets:A 1 USD\n",
        "2024-01-01 * \"x\n  Assets:A 1 USD\n  Assets:B\n2024-01-02 * \"y\"\n  Assets:A 1 USD\n  Assets:B\n",
        "2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n\"\n2024-01-02 * \"y\"\n  Assets:A 1 USD\n  Assets:B \\\"\n2024-01-03 * \"z\"\n  Assets:A 1 USD\n",
        "2024-01-01 * \"x\"\r\n  Assets:A 1 USD\r\n  Assets:B\r\n\r\n2024-01-02 * \"y\"\r\n  Assets:A 1 USD\r\n",
        "2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n\u{feff}2024-01-02 * \"y\"\n  Assets:A 1 USD\n",
        "2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B $x\n\n2024-01-02 * \"y\"\n  Assets:A 1 USD\n",
        // Tree-less parse: a clean transaction next to every kind of item.
        "2024-01-01 open Assets:A\n2024-01-02 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n",
        "option \"title\" \"t\"\n  ; c\n2024-01-02 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n",
        "pushtag #t\n  kk: 1\n2024-01-02 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n",
        "; c\n2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n; d\n\n2024-01-02 * \"y\"\n  Assets:A 1 USD\n  Assets:B",
        "2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n  2024-01-02 * \"y\"\n  Assets:A 1 USD\n",
        "2024-01-01 * \"p\" \"n\" #a ^b\n  #c\n  id: \"1\"\n  Assets:A  1 HOOL {2 USD} @ 3 USD ; c\n    m: 2024-01-01\n  Assets:B\n",
        "2024-01-01 * \"x\"\n  ; c\n  Assets:A 1 USD\n  Assets:B\n2024-01-02 * \"y\"\n  Assets:A 1+1 USD\n  Assets:B\n",
        "2024-02-30 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n2024-01-02 * \"y\"\n  Assets:A 1 USD\n  Assets:B\n",
        "2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n2024-01-01 * \"x\"\n  k: 1\n  k: 1\n  Assets:A 1 USD\n",
        "2024-01-01 balance Assets:A 1 USD\n2024-01-02 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n2024-01-03 price A 1 USD\n",
        "\u{feff}; c\n2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n2024-01-02 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n",
        "2024-01-01 * \"x\"\r\n  Assets:A 1 USD\r\n  Assets:B\r\n\r\n2024-01-02 * \"y\"\r\n  Assets:A 1 USD\r\n  Assets:B\r\n",
    ];
    let (direct_before, _) = rustledger_parser::treeless_parse_stats();
    for source in cases {
        let diffs = differences(source);
        assert!(diffs.is_empty(), "{source:?}:\n{}", diffs.join("\n"));
    }
    let (direct_after, _) = rustledger_parser::treeless_parse_stats();
    assert!(
        direct_after > direct_before,
        "the tree-less parse converted no item without a tree"
    );
}

const ACCOUNTS: &[&str] = &["Assets:Bank", "Expenses:Food", "Income:Job", "Assets:A"];

/// One top-level item, of every kind the parser reads and many it rejects,
/// with the cross-item state (push/pop, comments, blank lines) and the
/// constructs the recorder flags (bad dates, invalid tokens, BOMs, repeated
/// keys, links as values, custom values, unclosed cost braces).
fn item() -> impl Strategy<Value = String> {
    (1u32..29, 0usize..ACCOUNTS.len(), 0u32..200).prop_flat_map(|(d, a, n)| {
        let acct = ACCOUNTS[a];
        prop_oneof![
            Just(format!(
                "2024-01-{d:02} * \"p\" \"n\" #t ^l\n  id: \"{n}\"\n  {acct}  {n}.00 USD\n  Assets:Other\n"
            )),
            Just(format!("2024-01-{d:02} * \"n\"\n  {acct}  1 HOOL {{{n} USD}}\n  Assets:Other\n")),
            Just(format!("2024-01-{d:02} * \"n\"\n  {acct}  1 HOOL {{{n} USD\n  Assets:Other\n")),
            Just(format!("2024-01-{d:02} * \"n\"\n  k: 1\n  k: 2\n  {acct}  1 USD\n    m: ^l\n  Assets:Other\n")),
            Just(format!("2024-01-{d:02} * \"n\"\n  {acct}  {n} USD\n  Assets:Other\n\n; between\n")),
            Just(format!("2024-01-{d:02} txn \"n\"\n  {acct}  {n} USD\n  ; body comment\n\n")),
            Just(format!("2024-01-{d:02} open {acct} USD\n")),
            Just(format!("2024-01-{d:02} open {acct} USD \"BAD\"\n")),
            Just("  $x\n".to_owned()),
            Just("  2024-02-30 5\n".to_owned()),
            Just(format!("2024-01-{d:02} close {acct} #t\n")),
            Just(format!("2024-01-{d:02} balance {acct} {n} USD\n")),
            Just(format!("2024-01-{d:02} custom \"budget\" {acct} USD #t\n")),
            Just(format!("2024-02-30 open {acct}\n")),
            Just(format!("2024-01-{d:02} open {acct} $bad\n")),
            Just(format!("2024-01-{d:02} * \"n\"\n  {acct} 1 USD\n  junk line here\n")),
            Just(format!("pushtag #t{}\n", n % 3)),
            Just(format!("poptag #t{}\n", n % 3)),
            Just(format!("pushmeta k{}: \"v\"\n", n % 2)),
            Just(format!("popmeta k{}:\n", n % 2)),
            Just("option \"operating_currency\" \"USD\"\n".to_owned()),
            Just("option \"title\" \"t\"\n  kk: 1\n".to_owned()),
            Just("include \"x.beancount\"\n".to_owned()),
            Just("plugin \"beancount.plugins.auto\"\n".to_owned()),
            Just("; a comment\n".to_owned()),
            Just("  ; an indented comment\n".to_owned()),
            Just("\n".to_owned()),
            Just("* org heading\n".to_owned()),
            Just("garbage line\n".to_owned()),
            Just(format!("  2024-01-{d:02} open {acct}\n")),
            Just(format!("\u{feff}2024-01-{d:02} open {acct}\n")),
            Just(format!("2024-01-{d:02} open {acct}\r\n")),
            Just(format!("2024-01-{d:02} open {acct}\r \n")),
            Just(format!("2024-01-{d:02} note {acct} \"multi\nline\"\n")),
            Just(format!("2024-01-{d:02} * \"unterminated\n")),
        ]
    })
}

fn ledger() -> impl Strategy<Value = String> {
    (
        any::<bool>(),
        prop::collection::vec(item(), 1..24),
        any::<bool>(),
    )
        .prop_map(|(bom, items, cut_last_newline)| {
            let mut s = if bom {
                "\u{feff}".to_owned()
            } else {
                String::new()
            };
            s.push_str(&items.concat());
            if cut_last_newline && s.ends_with('\n') {
                s.pop();
            }
            s
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(
        std::env::var("STREAMED_PARITY_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(256)
    ))]

    #[test]
    fn test_streamed_parse_equals_whole_on_generated_ledgers(source in ledger()) {
        let diffs = differences(&source);
        prop_assert!(diffs.is_empty(), "{source:?}:\n{}", diffs.join("\n"));
    }

    /// The two settings of the loader's parse (ADR-0012) give the same
    /// result as each other, directly: every observable, at one item per
    /// chunk and at the loader's chunk size, sequential and in regions.
    #[test]
    fn test_treeless_parse_equals_tree_parse_on_generated_ledgers(source in ledger()) {
        let diffs = treeless_differences(&source);
        prop_assert!(diffs.is_empty(), "{source:?}:\n{}", diffs.join("\n"));
    }
}

/// The first field the tree-less parse reports differently from the tree
/// path, per setting.
fn treeless_differences(source: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut compare = |config: String, tree: &ParseResult, treeless: &ParseResult| {
        for ((name, a), (_, b)) in observables(tree).iter().zip(&observables(treeless)) {
            if a != b {
                out.push(format!(
                    "{config}: {name} differs\n tree:     {a}\n treeless: {b}"
                ));
                break;
            }
        }
    };
    for (chunk, max_tokens) in [(0, 0), (2_048, 16_384)] {
        compare(
            format!("chunk={chunk}"),
            &parse_streamed_with(source, chunk, max_tokens, false),
            &parse_streamed_with(source, chunk, max_tokens, true),
        );
        let (tree, treeless) = pools()[2].install(|| {
            (
                parse_streamed_parallel_with(source, chunk, max_tokens, 1, 4, false),
                parse_streamed_parallel_with(source, chunk, max_tokens, 1, 4, true),
            )
        });
        compare(format!("parallel chunk={chunk}"), &tree, &treeless);
    }
    out
}

/// The tree-less parse takes the tree path for the items it cannot convert
/// (ADR-0012), and converts the others: on the simple cases above and a
/// clean ledger, both happen, and every result is the tree path's.
#[test]
fn test_treeless_parse_equals_tree_parse_and_skips_the_tree() {
    let clean = (1..=60).fold(String::new(), |mut acc, d| {
        use std::fmt::Write as _;
        let day = d % 28 + 1;
        let _ = write!(
            acc,
            "2024-01-{day:02} * \"p\" \"n\"\n  Assets:A  {d}.00 USD\n  Assets:B\n\n2024-01-{day:02} price HOOL {d} USD\n"
        );
        acc
    });
    let (direct_before, offered_before) = rustledger_parser::treeless_parse_stats();
    let diffs = treeless_differences(&format!("2024-01-01 open Assets:A\n{clean}"));
    assert!(diffs.is_empty(), "{}", diffs.join("\n"));
    let (direct, offered) = rustledger_parser::treeless_parse_stats();
    assert!(direct > direct_before, "no item skipped the tree");
    assert!(
        offered - offered_before > direct - direct_before,
        "every item skipped the tree: the `open` must not"
    );
}

fn collect_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>, ledgers_only: bool) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if !path.ends_with("target")
                && !path.ends_with("node_modules")
                && !path.ends_with(".git")
            {
                collect_files(&path, out, ledgers_only);
            }
        } else if !ledgers_only
            || path
                .extension()
                .is_some_and(|e| e == "beancount" || e == "bean")
        {
            out.push(path);
        }
    }
}

#[test]
fn test_streamed_parse_equals_whole_on_files() {
    let mut files = Vec::new();
    let corpus_run = std::env::var("STREAMED_PARITY_DIRS").is_ok();
    if let Ok(dirs) = std::env::var("STREAMED_PARITY_DIRS") {
        for dir in dirs.split(':').filter(|d| !d.is_empty()) {
            collect_files(std::path::Path::new(dir), &mut files, false);
        }
    } else {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        collect_files(&root.join("tests"), &mut files, true);
        collect_files(&root.join("crates"), &mut files, true);
    }
    files.sort();
    assert!(!files.is_empty(), "no files to compare");
    let failures = compare_on_big_stack(files.clone());
    let (regions, reruns) = rustledger_parser::parallel_parse_stats();
    let (direct, offered) = rustledger_parser::treeless_parse_stats();
    eprintln!("tree-less parse: {direct} of {offered} items offered converted without a tree");
    eprintln!(
        "streamed parity: {} files, {} differ; parallel parse: {regions} regions, {reruns} re-run",
        files.len(),
        failures.len()
    );
    // The CI corpus run builds with `parallel`: a parallel parse that never
    // cut a file into regions would compare the sequential parse with
    // itself.
    assert!(
        !corpus_run || regions > 0,
        "the parallel parse ran no regions: build with `--features parallel`"
    );
    assert!(
        failures.is_empty(),
        "{} of {} files differ:\n{}",
        failures.len(),
        files.len(),
        failures
            .iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n\n")
    );
}

/// [`differences`] for each of `files`, on a thread with a 64 MB stack.
///
/// libtest's threads have 2 MB. The fuzz corpus holds amounts of a few
/// thousand nested parentheses, and the parser's arithmetic reader
/// (`read_arith_primary`/`read_arith_sum`/`read_arith_term` in
/// `cst/convert.rs`) recurses once per parenthesis, so the whole-tree parse
/// itself needs more than 2 MB there, on `main` as here: this test compares
/// the two parses, it does not size the parser's stack.
fn compare_on_big_stack(files: Vec<std::path::PathBuf>) -> Vec<String> {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let mut failures = Vec::new();
            for path in &files {
                let Ok(bytes) = std::fs::read(path) else {
                    continue;
                };
                let source = String::from_utf8_lossy(&bytes);
                let diffs = differences(&source);
                if !diffs.is_empty() {
                    failures.push(format!("{}:\n{}", path.display(), diffs.join("\n")));
                }
            }
            failures
        })
        .expect("spawn the comparison thread")
        .join()
        .expect("the comparison thread did not panic")
}

/// Every region of a parallel parse hands out the same allocation for a name
/// (`SharedNames`): an account or currency used in many regions comes out on
/// one `Arc`, as it does from the sequential parse, which the loader's
/// re-interning walk relies on to take its pointer fast path. Without the
/// `parallel` feature every text takes the sequential parse, which shares
/// them too.
#[test]
fn test_parse_streamed_parallel_shares_names_across_regions() {
    use rustledger_core::{Directive, IncompleteAmount};
    let source = (0..400)
        .map(|i| format!("2024-01-01 * \"t{i}\"\n  Assets:Cash  1 USD\n  Expenses:Food\n\n"))
        .collect::<Vec<_>>()
        .concat();
    let (regions_before, _) = rustledger_parser::parallel_parse_stats();
    let result = pools()[2].install(|| parse_streamed_parallel_with(&source, 0, 0, 256, 4, false));
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    if cfg!(feature = "parallel") {
        let (regions_after, _) = rustledger_parser::parallel_parse_stats();
        assert!(
            regions_after > regions_before + 1,
            "the parse ran in regions"
        );
    }
    let mut accounts = Vec::new();
    let mut currencies = Vec::new();
    for d in &result.directives {
        let Directive::Transaction(t) = &d.value else {
            panic!("only transactions")
        };
        for p in &t.postings {
            accounts.push(p.account.as_interned().clone());
            if let Some(IncompleteAmount::Complete(a)) = &p.units {
                currencies.push(a.currency.as_interned().clone());
            }
        }
    }
    assert_eq!(accounts.len(), 800);
    let (cash, food) = (&accounts[0], &accounts[1]);
    for (k, account) in accounts.iter().enumerate() {
        let first = if k % 2 == 0 { cash } else { food };
        assert!(
            account.ptr_eq(first),
            "{account} at {k} shares one allocation"
        );
    }
    assert!(currencies.iter().all(|c| c.ptr_eq(&currencies[0])));
}

/// Every input under `fuzz/regressions/fuzz_streamed_eq_whole` (each once
/// made the `fuzz_streamed_eq_whole` target fail) parses identically
/// through every streamed, parallel and tree-less configuration.
#[test]
fn test_streamed_parse_equals_whole_on_fuzz_regressions() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("fuzz/regressions/fuzz_streamed_eq_whole");
    let mut files = Vec::new();
    collect_files(&dir, &mut files, false);
    files.retain(|p| p.extension().is_none_or(|e| e != "md"));
    files.sort();
    assert!(
        !files.is_empty(),
        "no regression inputs under {}",
        dir.display()
    );
    let failures = compare_on_big_stack(files);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// #3203, minimized from the `fuzz_streamed_eq_whole` inputs: the line before
/// an indented line with a bad date (`%"`) starts inside a multi-line string
/// that opened on the line above (`"`). The whole parse reads the string, so
/// `%"` is the end of the `"` line, not a column-0 comment, and the indented
/// line is no `unexpected INDENT` after a gap: its orphan-line error is the
/// date's doing and goes (`report_invalid_dates`). A streamed chunk that ended
/// after `"\n%"\n` lost the string, read `%"` as a comment, and kept a second
/// defect at 5..14. A chunk no longer ends on such a line.
#[test]
fn test_streamed_parse_keeps_a_multi_line_string_before_a_chunk() {
    let source = "\"\n%\"\n 2024-2-0";
    let spans = |r: &ParseResult| {
        r.__defect_spans()
            .iter()
            .map(|s| (s.start, s.end))
            .collect::<Vec<_>>()
    };
    assert_eq!(spans(&parse_without_occurrences(source)), [(0, 5), (6, 14)]);
    for treeless in [false, true] {
        assert_eq!(
            spans(&parse_streamed_with(source, 0, usize::MAX, treeless)),
            [(0, 5), (6, 14)],
            "treeless={treeless}"
        );
    }
    let cases = [
        source,
        // The same after a `pushtag`, as the fuzz inputs had it, and with the
        // string's line a directive that takes no metadata (a gap again).
        "pushtag #t\n\"\n%\"\n 2024-02-30 5\n",
        "pushtag #t \"\n%\"\n 2024-02-30 5\n",
        "option \"a\n%\" \"b\"\n 2024-02-30 5\n",
        // Tree-less parse: a clean transaction whose last line starts inside
        // a multi-line metadata value, before an item with a bad date.
        "2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n  k: \"a\n%b\"\n\"\n%\"\n 2024-2-0\n",
        "2024-01-01 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n  k: \"a\n%b\"\n 2024-02-30 5\n",
    ];
    for case in cases {
        let diffs = differences(case);
        assert!(diffs.is_empty(), "{case:?}:\n{}", diffs.join("\n"));
    }
}
