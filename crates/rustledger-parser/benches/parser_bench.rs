//! Parser performance benchmarks.
//!
//! Run with: cargo bench -p rustledger-parser

#![allow(missing_docs)]

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};

use rustledger_parser::format::{format_source, format_source_with_parsed};
use rustledger_parser::logos_lexer::tokenize;
use rustledger_parser::parse;

/// Generate a synthetic ledger with N transactions.
#[allow(clippy::vec_init_then_push)]
fn generate_ledger(num_transactions: usize) -> String {
    let mut lines = Vec::new();

    // Add opening directives
    lines.push("2024-01-01 open Assets:Bank:Checking USD".to_string());
    lines.push("2024-01-01 open Expenses:Food USD".to_string());
    lines.push("2024-01-01 open Expenses:Coffee USD".to_string());
    lines.push("2024-01-01 open Expenses:Groceries USD".to_string());
    lines.push("2024-01-01 open Expenses:Transport USD".to_string());
    lines.push(String::new());

    // Generate transactions
    let categories = ["Food", "Coffee", "Groceries", "Transport"];
    let payees = ["Store A", "Store B", "Cafe", "Gas Station", "Supermarket"];
    let mut day = 1;
    let mut month = 1;
    let mut year = 2024;

    for i in 0..num_transactions {
        let category = categories[i % categories.len()];
        let payee = payees[i % payees.len()];
        let amount = format!("{:.2}", 10.0 + (i % 100) as f64);

        lines.push(format!(
            "{year:04}-{month:02}-{day:02} * \"{payee}\" \"Transaction {i}\""
        ));
        lines.push(format!("  Expenses:{category}  {amount} USD"));
        lines.push(format!("  Assets:Bank:Checking  -{amount} USD"));
        lines.push(String::new());

        // Advance date
        day += 1;
        if day > 28 {
            day = 1;
            month += 1;
            if month > 12 {
                month = 1;
                year += 1;
            }
        }
    }

    lines.join("\n")
}

fn bench_parse_small(c: &mut Criterion) {
    let ledger = generate_ledger(10);
    let bytes = ledger.len();

    let mut group = c.benchmark_group("parse_small");
    group.throughput(Throughput::Bytes(bytes as u64));

    group.bench_function("10_transactions", |b| {
        b.iter(|| parse(std::hint::black_box(&ledger)));
    });

    group.finish();
}

fn bench_parse_medium(c: &mut Criterion) {
    let ledger = generate_ledger(100);
    let bytes = ledger.len();

    let mut group = c.benchmark_group("parse_medium");
    group.throughput(Throughput::Bytes(bytes as u64));

    group.bench_function("100_transactions", |b| {
        b.iter(|| parse(std::hint::black_box(&ledger)));
    });

    group.finish();
}

fn bench_parse_large(c: &mut Criterion) {
    let ledger = generate_ledger(1000);
    let bytes = ledger.len();

    let mut group = c.benchmark_group("parse_large");
    group.throughput(Throughput::Bytes(bytes as u64));

    group.bench_function("1000_transactions", |b| {
        b.iter(|| parse(std::hint::black_box(&ledger)));
    });

    group.finish();
}

fn bench_parse_scaling(c: &mut Criterion) {
    let mut group = c.benchmark_group("parse_scaling");

    for size in [10, 50, 100, 500, 1000] {
        let ledger = generate_ledger(size);
        group.throughput(Throughput::Bytes(ledger.len() as u64));

        group.bench_with_input(BenchmarkId::from_parameter(size), &ledger, |b, ledger| {
            b.iter(|| parse(std::hint::black_box(ledger)));
        });
    }

    group.finish();
}

// ===== Lexer Benchmarks =====

fn bench_tokenize_small(c: &mut Criterion) {
    let ledger = generate_ledger(10);
    let bytes = ledger.len();

    let mut group = c.benchmark_group("tokenize_small");
    group.throughput(Throughput::Bytes(bytes as u64));

    group.bench_function("10_transactions", |b| {
        b.iter(|| tokenize(std::hint::black_box(&ledger)));
    });

    group.finish();
}

fn bench_tokenize_large(c: &mut Criterion) {
    let ledger = generate_ledger(1000);
    let bytes = ledger.len();

    let mut group = c.benchmark_group("tokenize_large");
    group.throughput(Throughput::Bytes(bytes as u64));

    group.bench_function("1000_transactions", |b| {
        b.iter(|| tokenize(std::hint::black_box(&ledger)));
    });

    group.finish();
}

fn bench_tokenize_scaling(c: &mut Criterion) {
    let mut group = c.benchmark_group("tokenize_scaling");

    for size in [10, 50, 100, 500, 1000] {
        let ledger = generate_ledger(size);
        group.throughput(Throughput::Bytes(ledger.len() as u64));

        group.bench_with_input(BenchmarkId::from_parameter(size), &ledger, |b, ledger| {
            b.iter(|| tokenize(std::hint::black_box(ledger)));
        });
    }

    group.finish();
}

fn bench_tokenize_vs_parse(c: &mut Criterion) {
    let ledger = generate_ledger(1000);
    let bytes = ledger.len();

    let mut group = c.benchmark_group("tokenize_vs_parse");
    group.throughput(Throughput::Bytes(bytes as u64));

    group.bench_function("tokenize_only", |b| {
        b.iter(|| tokenize(std::hint::black_box(&ledger)));
    });

    group.bench_function("full_parse", |b| {
        b.iter(|| parse(std::hint::black_box(&ledger)));
    });

    group.finish();
}

// ===== Formatter Benchmarks =====
//
// `format_source` parses + computes alignment + emits. The
// `format_source_with_parsed` path skips the parse + alignment by
// consuming a cached `ParseResult`. These benches pin the perf
// claim: per-call cost of the cached path should be substantially
// lower than the bare entry on the same input.

fn bench_format_source_vs_with_parsed(c: &mut Criterion) {
    let mut group = c.benchmark_group("format_source_vs_with_parsed");

    for size in [10, 100, 1000] {
        let ledger = generate_ledger(size);
        let parse_result = parse(&ledger);
        group.throughput(Throughput::Bytes(ledger.len() as u64));

        // Bare path: re-parses every iteration AND re-walks every
        // posting via compute_alignment.
        group.bench_with_input(
            BenchmarkId::new("format_source", size),
            &ledger,
            |b, ledger| {
                b.iter(|| format_source(std::hint::black_box(ledger)));
            },
        );

        // The same ledger with CRLF line endings (a Windows-authored file).
        let crlf = ledger.replace('\n', "\r\n");
        group.bench_with_input(
            BenchmarkId::new("format_source_crlf", size),
            &crlf,
            |b, crlf| {
                b.iter(|| format_source(std::hint::black_box(crlf)));
            },
        );

        // Already-canonical input (format-on-save of a formatted file): the
        // certifier's fast path, output == input, skips the reparse.
        let canonical = format_source(&ledger);
        group.bench_with_input(
            BenchmarkId::new("format_source_canonical", size),
            &canonical,
            |b, canonical| {
                b.iter(|| format_source(std::hint::black_box(canonical)));
            },
        );

        // Cached path: skips the parse + the alignment walk. The
        // `parse_result` is set up outside the iter() closure so
        // its construction cost is excluded from the measurement
        // — the bench measures the per-format-call cost only,
        // which is what the LSP / FFI / WASM consumers care about.
        group.bench_with_input(
            BenchmarkId::new("format_source_with_parsed", size),
            &ledger,
            |b, ledger| {
                b.iter(|| {
                    format_source_with_parsed(
                        std::hint::black_box(&parse_result),
                        std::hint::black_box(ledger),
                    )
                });
            },
        );
    }

    group.finish();
}

/// `generate_ledger` with a same-line comment on every transaction header and
/// every posting.
fn generate_commented_ledger(num_transactions: usize) -> String {
    let mut out = String::new();
    for (i, line) in generate_ledger(num_transactions).lines().enumerate() {
        out.push_str(line);
        if line.starts_with("  ") || line.contains(" * ") {
            out.push_str(&format!(" ; comment {i}"));
        }
        out.push('\n');
    }
    out
}

// Trailing comments are written by the emitter at the end of the line it is
// writing. They were once spliced into the finished output, shifting every
// recorded line ending after the splice point, which made this shape
// quadratic (24 s for 100k commented transactions). The scaling series makes
// a regression to superlinear growth visible.
fn bench_format_commented(c: &mut Criterion) {
    let mut group = c.benchmark_group("format_commented");
    group.sample_size(10);

    for size in [1000, 10000, 50000] {
        let ledger = generate_commented_ledger(size);
        group.throughput(Throughput::Elements(size as u64));
        group.bench_with_input(
            BenchmarkId::new("format_source", size),
            &ledger,
            |b, ledger| {
                b.iter(|| format_source(std::hint::black_box(ledger)));
            },
        );
    }

    group.finish();
}

/// `generate_ledger` with East Asian Wide account names, payees and
/// narrations: every posting is measured by `display_width`'s table path
/// rather than its ASCII shortcut.
fn generate_cjk_ledger(num_transactions: usize) -> String {
    generate_ledger(num_transactions)
        .replace("Expenses:Food", "Expenses:食費")
        .replace("Expenses:Groceries", "Expenses:食料品")
        .replace("Assets:Bank:Checking", "Assets:銀行:普通預金")
        .replace("Store A", "店舗 A")
        .replace("Transaction ", "取引 ")
}

// The formatter's shapes at 10k transactions, one ledger each: not yet
// canonical (every posting re-aligned, so every item is rewritten and
// certified), already canonical (output equal to input, returned without
// certification), canonical but for one transaction (format-on-save after
// an edit), and wide characters (alignment by display width). A comment on
// every line is `format_commented/format_source/10000` above.
fn bench_format_10k(c: &mut Criterion) {
    let mut group = c.benchmark_group("format_10k");
    group.sample_size(10);

    let size = 10_000;
    let ledger = generate_ledger(size);
    let canonical = format_source(&ledger);
    // One transaction's amount written unaligned, in the middle of the file.
    let one_edit = {
        let at = canonical.len() / 2;
        let line = at + canonical[at..].find("\n  Expenses:").expect("a posting") + 1;
        let end = line + canonical[line..].find('\n').expect("a line ending");
        let posting = canonical[line..end]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        format!("{}  {posting}{}", &canonical[..line], &canonical[end..])
    };
    assert_ne!(one_edit, canonical);
    let cjk = generate_cjk_ledger(size);

    for (name, text) in [
        ("non_canonical", &ledger),
        ("canonical", &canonical),
        ("canonical_one_edit", &one_edit),
        ("cjk", &cjk),
    ] {
        group.throughput(Throughput::Bytes(text.len() as u64));
        group.bench_with_input(BenchmarkId::new("format_source", name), text, |b, text| {
            b.iter(|| format_source(std::hint::black_box(text)));
        });
    }

    group.finish();
}

criterion_group!(
    benches,
    bench_parse_small,
    bench_parse_medium,
    bench_parse_large,
    bench_parse_scaling,
    bench_tokenize_small,
    bench_tokenize_large,
    bench_tokenize_scaling,
    bench_tokenize_vs_parse,
    bench_format_source_vs_with_parsed,
    bench_format_commented,
    bench_format_10k,
);
criterion_main!(benches);
