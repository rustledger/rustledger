//! The loader's side of [`rustledger_core::fast_paths`]: it reads the
//! process's fast-path setting from the environment, once, and installs it,
//! and under verify mode it holds the streamed parse to the whole-tree parse.

use std::fmt::Debug;

use rustledger_core::fast_paths::{self as core_fast_paths, FastPath, FastPaths};

/// The process's fast-path setting, read from the environment on the first
/// call and installed; every later call returns the same setting.
///
/// The environment is read by [`FastPaths::from_lookup`] (each fast path's
/// off switch, `RLEDGER_FAST_PATHS=0` and `RLEDGER_VERIFY=1`), and the
/// setting installed with [`core_fast_paths::install`].
///
/// A binary calls this at startup, so the setting is in place before any
/// work. The load path calls it too, so an embedder that never does still
/// gets the environment's setting. One that wants another setting calls
/// this first and then [`core_fast_paths::install`]s its own.
pub fn install_fast_paths_from_env() -> FastPaths {
    static SETTINGS: std::sync::OnceLock<FastPaths> = std::sync::OnceLock::new();
    *SETTINGS.get_or_init(|| {
        let settings = FastPaths::from_lookup(|name| std::env::var(name).ok());
        core_fast_paths::install(settings);
        settings
    })
}

/// [`install_fast_paths_from_env`], for a load path that only needs the
/// setting in place.
pub fn ensure_installed() {
    let _ = install_fast_paths_from_env();
}

/// The 1-based line of byte `at` in `source`.
fn line_of(source: &str, at: usize) -> usize {
    let at = at.min(source.len());
    // One more piece than there are line breaks before `at`.
    source.as_bytes()[..at].split(|&b| b == b'\n').count()
}

/// The first index at which `whole` and `streamed` differ, by `Debug`, and
/// the two renderings there (`None` past the end of either).
fn first_difference<T: Debug>(whole: &[T], streamed: &[T]) -> Option<(usize, String, String)> {
    (0..whole.len().max(streamed.len())).find_map(|i| {
        let (a, b) = (
            format!("{:?}", whole.get(i)),
            format!("{:?}", streamed.get(i)),
        );
        (a != b).then_some((i, a, b))
    })
}

/// Verify mode: the whole-tree parse of `source` reports exactly what the
/// load path's streamed parse (`build`, on up to `threads` regions)
/// reported, field by field, as `streamed_parse_parity` holds them in the
/// tests. A difference is reported through [`core_fast_paths::diverged`]
/// against [`FastPath::StreamingParse`], with the line it starts on and the
/// settings of the parse's other fast paths, which it also covers (parallel
/// regions, the tree-less and direct conversions, the line-check recorder).
pub fn verify_streamed_parse(
    source: &str,
    streamed: &rustledger_parser::ParseResult,
    build: rustledger_parser::StreamedBuild,
    threads: usize,
) {
    let whole = rustledger_parser::parse_without_occurrences(source);
    let setting = format!("the streamed parse ({build:?}, up to {threads} regions at once)");
    let report = |what: &str, at: Option<usize>, a: &str, b: &str| -> ! {
        let line = at.map_or_else(String::new, |at| format!(", line {}", line_of(source, at)));
        core_fast_paths::diverged(
            FastPath::StreamingParse,
            format_args!(
                "{setting} and the whole-tree parse differ in {what}{line}\n  \
                 whole-tree: {a}\n  streamed:   {b}"
            ),
        )
    };
    if let Some((i, a, b)) = first_difference(&whole.directives, &streamed.directives) {
        let at = whole
            .directives
            .get(i)
            .or_else(|| streamed.directives.get(i))
            .map(|d| d.span.start());
        report(&format!("directive {i}"), at, &a, &b);
    }
    if let Some((i, a, b)) = first_difference(&whole.errors, &streamed.errors) {
        let at = whole
            .errors
            .get(i)
            .or_else(|| streamed.errors.get(i))
            .map(|e| e.span.start());
        report(&format!("error {i}"), at, &a, &b);
    }
    let fields = [
        (
            "options",
            format!("{:?}", whole.options),
            format!("{:?}", streamed.options),
        ),
        (
            "includes",
            format!("{:?}", whole.includes),
            format!("{:?}", streamed.includes),
        ),
        (
            "plugins",
            format!("{:?}", whole.plugins),
            format!("{:?}", streamed.plugins),
        ),
        (
            "comments",
            format!("{:?}", whole.comments),
            format!("{:?}", streamed.comments),
        ),
        (
            "warnings",
            format!("{:?}", whole.warnings),
            format!("{:?}", streamed.warnings),
        ),
        (
            "the leading BOM flag",
            format!("{:?}", whole.has_leading_bom),
            format!("{:?}", streamed.has_leading_bom),
        ),
        (
            "defect spans",
            format!("{:?}", whole.__defect_spans()),
            format!("{:?}", streamed.__defect_spans()),
        ),
    ];
    for (what, a, b) in &fields {
        if a != b {
            report(what, None, a, b);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_line_of_counts_lines_from_one() {
        assert_eq!(line_of("a\nb\nc", 0), 1);
        assert_eq!(line_of("a\nb\nc", 2), 2);
        assert_eq!(line_of("a\nb\nc", 99), 3);
    }

    #[test]
    fn test_first_difference_finds_the_first_index_or_length_change() {
        assert_eq!(first_difference(&[1, 2], &[1, 2]), None);
        assert_eq!(first_difference(&[1, 2], &[1, 3]).map(|d| d.0), Some(1));
        assert_eq!(first_difference(&[1], &[1, 2]).map(|d| d.0), Some(1));
    }

    #[test]
    fn test_verify_streamed_parse_accepts_the_load_paths_parse() {
        let source = "2024-01-01 open Assets:A USD\n\n2024-01-02 * \"x\"\n  Assets:A  1 USD\n  Assets:A  -1 USD\n";
        let build = rustledger_parser::StreamedBuild::Direct;
        let streamed = rustledger_parser::parse_streamed_parallel(source, 4, build);
        verify_streamed_parse(source, &streamed, build, 4);
    }

    #[test]
    #[should_panic(expected = "`streaming-parse` fast path")]
    fn test_verify_streamed_parse_reports_a_difference() {
        let source = "2024-01-01 open Assets:A USD\n";
        let build = rustledger_parser::StreamedBuild::Direct;
        let mut streamed = rustledger_parser::parse_streamed_parallel(source, 1, build);
        streamed.directives.clear();
        verify_streamed_parse(source, &streamed, build, 1);
    }
}
