//! Plugin conformance matrix: every plugin kind through every user entry
//! point, asserting the plugin's EFFECT in each command's output (a
//! diagnostic it reports, a tag it adds, a transaction it imports), never
//! just an exit code (#2500 review).
//!
//! | Kind | Entry point | Commands |
//! |---|---|---|
//! | native | `plugin "check_commodity"` / `"auto_tag"` directives | check, query, report |
//! | native | `check --native-plugin check_commodity` | check |
//! | native | a `beancount.plugins.*` name resolves native, not Python | check |
//! | WASM (a `wasm_plugin_main!` guest) | `plugin "x.wasm"` directive | check, query, report |
//! | WASM | `check --plugin x.wasm` | check |
//! | Python file | `plugin "x.py"` (fixtures in `tests/fixtures/python-plugins`) | check, query, report |
//! | Python file | `plugin "python:./x.py"` | check |
//! | Python module | `plugin "python:module"`: rejected by design (#1432) | check |
//! | Python built-in | `plugin "python:leafonly"` / `"python:check_commodity"` force the Python implementation | check |
//! | native + Python together | `with_plugins.beancount` fixture | check |
//! | Python compat layer | `beancount.core.realization` and `.compare`, as beancount's `leafonly` and `noduplicates` use them | check |
//! | native vs Python | each plugin with both implementations reports beancount's message, severity and location either way | check |
//! | native vs beancount | the nine native plugins the compat layer cannot run beancount's module for give bean-check's text or bean-query's rows | check, query |
//! | native vs Python | `noduplicates` reports a copy of every directive type but `price` at bean-check's lines, natively and as beancount's plugin in the compat layer | check |
//! | WASM importer (a `wasm_importer_main!` guest) | `extract --wasm-importer x.wasm` | extract |
//! | WASM importer + `importers.toml` `[payees]` | `extract --wasm-importer x.wasm` | extract |
//! | WASM + Python | an entry returned whole keeps its tags and links (notes and documents) | query |
//! | Python compat layer | events, queries and prices (`@@` as per-unit) read as beancount presents them, and return unchanged | check, query |
//! | native, WASM, Python | the ledger's tolerance options and booking's interpolation marks reach every kind, through every entry point; `sellgains` judges by them; the marks are gone from the ledger afterwards (#2653) | check, query, report |
//! | WASM vs Python vs beancount | the tolerance options and interpolated postings a plugin reads agree, and are what beancount's `options_map` and `__automatic__` give | check |
//!
//! And the LIMITS of each sandboxed kind (WASM plugin, Python plugin,
//! WASM importer), through the same commands:
//!
//! - the default time budget covers a realistic plugin (the effect cases);
//! - a tight budget, from `--plugin-max-time-secs` and from
//!   `[plugins] max_time_secs`, stops a plugin that never finishes, with a
//!   message naming the budget and how to raise it;
//! - a plugin that allocates past the 256 MiB sandbox cap is stopped with
//!   a memory error, and rledger itself survives to report it;
//! - isolation: a WASM guest cannot import anything (so no filesystem, no
//!   network); a Python plugin sees exactly `/lib`, read-only (its inputs
//!   arrive on stdin), and cannot reach the ledger's directory, `$HOME`,
//!   `/etc/passwd` or the network;
//! - a plugin's error is reported with its message and source location.
//!
//! Tool-gated: the WASM guests are built for `wasm32-unknown-unknown` by
//! this test (once), and the Python cases need the `CPython` WASI runtime.
//! Where either is missing the cases skip with a marker; the
//! `python-gated-cargo-tests` CI job sets `RLEDGER_REQUIRE_WASM32=1` and
//! `RLEDGER_REQUIRE_PYTHON_WASI=1`, which turn the skips into failures,
//! and greps its log for the markers.
#![cfg(feature = "python-plugin-wasm")]

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

/// What a run that started the Python runtime prints, telling a Python
/// implementation's output from a native one's now that their messages
/// agree (#2539).
const PYTHON_RAN: &str = "Loading Python plugin runtime";

/// Printed when the WASM guests cannot be built; CI fails on it.
const WASM_SKIP_MARKER: &str = "Skipping: conformance WASM guests unavailable";

/// Two transactions, one without a payee (for the Python `error_plugin`
/// fixture), posting to `Assets:Bank`, which has a child account (for
/// `leafonly`), in `USD`, which has no `commodity` directive (for
/// `check_commodity`).
const BODY: &str = "\
2024-01-01 open Assets:Bank USD
2024-01-01 open Assets:Bank:Sub USD
2024-01-01 open Expenses:Food USD

2024-01-02 * \"Shop\" \"Lunch\"
  Assets:Bank  -10 USD
  Expenses:Food

2024-01-03 * \"Snack\"
  Assets:Bank  -2 USD
  Expenses:Food
";

/// Line of the payee-less transaction in a ledger of a one-line header,
/// a blank line, and [`BODY`].
const SNACK_LINE: usize = 11;

struct Out {
    text: String,
    code: Option<i32>,
}

/// How miette continues a diagnostic's message on the next line, in the
/// uncolored theme `rledger` uses when its output is not a terminal.
const WRAP: &str = "\n  | ";

/// The bytes of `text` from its start that `needle` matches, reading past
/// the line breaks miette puts in a diagnostic's message: at one it wraps
/// (`WRAP` in place of a space, or inside a word), or at a newline of the
/// message itself (`WRAP` in place of the `\n`).
///
/// A located diagnostic is drawn as a snippet whose message miette wraps at
/// 200 columns, so where it breaks depends on how long the temp dir's path
/// in the message is; a plain substring match then fails on one machine and
/// passes on another (#3624). This matches the message exactly otherwise;
/// only at a break, which cannot show whether it replaced a space, are both
/// readings accepted.
fn match_len_across_wraps(text: &str, needle: &str) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    if let Some(rest) = text.strip_prefix(WRAP) {
        let after = |n: &str| match_len_across_wraps(rest, n).map(|len| WRAP.len() + len);
        if let Some(len) = needle.strip_prefix([' ', '\n']).and_then(after) {
            return Some(len);
        }
        if let Some(len) = after(needle) {
            return Some(len);
        }
    }
    let c = needle.chars().next()?;
    if !text.starts_with(c) {
        return None;
    }
    match_len_across_wraps(&text[c.len_utf8()..], &needle[c.len_utf8()..])
        .map(|len| c.len_utf8() + len)
}

/// How many times `needle` occurs in `text`, not overlapping, read across
/// miette's line breaks ([`match_len_across_wraps`]).
fn count_across_wraps(text: &str, needle: &str) -> usize {
    let mut count = 0;
    let mut at = 0;
    while at < text.len() {
        match match_len_across_wraps(&text[at..], needle) {
            Some(len) if len > 0 => {
                count += 1;
                at += len;
            }
            _ => at += text[at..].chars().next().map_or(1, char::len_utf8),
        }
    }
    count
}

#[test]
fn test_count_across_wraps_reads_past_miette_line_breaks() {
    let text =
        "  x it took too long; time spent\n  | waiting counts: m\\u{1b}\n  | [2J\n  |     0: trap";
    for needle in [
        "time spent waiting counts",
        "m\\u{1b}[2J",
        "[2J\n    0: trap",
    ] {
        assert_eq!(count_across_wraps(text, needle), 1, "{needle:?}");
    }
    for needle in ["time spent  waiting", "counts:m", "took too long: time"] {
        assert_eq!(count_across_wraps(text, needle), 0, "{needle:?}");
    }
    assert_eq!(count_across_wraps("ab a\n  | b ab", "a b"), 1);
    assert_eq!(count_across_wraps("ab ab\n  | ab", "ab"), 3);
}

impl Out {
    /// How many times `needle` occurs in the output, read across the line
    /// breaks miette puts in a diagnostic's message.
    fn count(&self, needle: &str) -> usize {
        count_across_wraps(&self.text, needle)
    }

    #[track_caller]
    fn has(&self, needle: &str) -> &Self {
        assert!(
            self.count(needle) > 0,
            "expected {needle:?} in the output:\n{}",
            self.text
        );
        self
    }

    #[track_caller]
    fn lacks(&self, needle: &str) -> &Self {
        assert!(
            self.count(needle) == 0,
            "did not expect {needle:?} in the output:\n{}",
            self.text
        );
        self
    }

    /// rledger reported a failure and exited normally (not killed).
    #[track_caller]
    fn failed_cleanly(&self) -> &Self {
        assert_eq!(self.code, Some(1), "{}", self.text);
        self
    }
}

fn bin() -> PathBuf {
    common::rledger_binary()
}

/// Run `rledger <args>` in `dir`, with `dir` as the only config source.
fn run(dir: &Path, args: &[&str]) -> Out {
    run_env(dir, args, &[])
}

/// [`run`] with extra environment variables.
fn run_env(dir: &Path, args: &[&str], env: &[(&str, &Path)]) -> Out {
    let mut command = Command::new(bin());
    command
        .args(args)
        .current_dir(dir)
        .env("RLEDGER_CONFIG_DIR", dir)
        .env("PROGRAMDATA", dir);
    for (key, value) in env {
        command.env(key, value);
    }
    let output = command.output().expect("run rledger");
    Out {
        text: format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
        code: output.status.code(),
    }
}

/// A temp dir holding `ledger.beancount` = `header`, a blank line, [`BODY`].
fn ledger(header: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("ledger.beancount"),
        format!("{header}\n\n{BODY}"),
    )
    .unwrap();
    dir
}

/// `check`, `query` and `report`, the three commands that run a ledger's
/// plugins, on `dir/ledger.beancount`.
fn all_commands(dir: &Path) -> [(&'static str, Out); 3] {
    [
        ("check", run(dir, &["check", "ledger.beancount"])),
        (
            "query",
            run(
                dir,
                &["query", "ledger.beancount", "SELECT date, narration, tags"],
            ),
        ),
        (
            "report",
            run(dir, &["report", "ledger.beancount", "journal"]),
        ),
    ]
}

// ---------------------------------------------------------------------------
// Tool gates
// ---------------------------------------------------------------------------

/// The built conformance guests: (directive plugin, importer).
struct Guests {
    plugin: PathBuf,
    importer: PathBuf,
}

/// Build `tests/fixtures/conformance` for wasm32 once per test binary, or
/// `None` (after printing [`WASM_SKIP_MARKER`]) when that is impossible
/// here; with `RLEDGER_REQUIRE_WASM32` set, panic instead.
fn guests() -> Option<&'static Guests> {
    static GUESTS: OnceLock<Option<Guests>> = OnceLock::new();
    let guests = GUESTS.get_or_init(|| {
        let manifest =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/conformance/Cargo.toml");
        let target = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("conformance-guests");
        // Scrub what the outer build set that does not apply to a wasm32
        // build (as the fixture build scripts in rustledger-plugin and
        // rustledger-importer do).
        let output = Command::new(env!("CARGO"))
            .env_remove("RUSTFLAGS")
            .env_remove("CARGO_ENCODED_RUSTFLAGS")
            .env_remove("CARGO_BUILD_RUSTFLAGS")
            .env_remove("CARGO_BUILD_TARGET")
            .env_remove("RUSTDOCFLAGS")
            .env_remove("CARGO_INCREMENTAL")
            .env_remove("LLVM_PROFILE_FILE")
            .args([
                "--config",
                "target.wasm32-unknown-unknown.rustflags=[]",
                "build",
                "--release",
                "--target",
                "wasm32-unknown-unknown",
                "--manifest-path",
            ])
            .arg(&manifest)
            .arg("--target-dir")
            .arg(&target)
            .output();
        let release = target.join("wasm32-unknown-unknown/release");
        let built = Guests {
            plugin: release.join("conformance_wasm_plugin.wasm"),
            importer: release.join("conformance_wasm_importer.wasm"),
        };
        match output {
            Ok(out) if out.status.success() && built.plugin.exists() && built.importer.exists() => {
                Some(built)
            }
            other => {
                let why = match other {
                    Ok(out) => String::from_utf8_lossy(&out.stderr).into_owned(),
                    Err(e) => e.to_string(),
                };
                assert!(
                    std::env::var_os("RLEDGER_REQUIRE_WASM32").is_none(),
                    "RLEDGER_REQUIRE_WASM32 is set but the conformance WASM guests did \
                     not build:\n{why}"
                );
                eprintln!("{WASM_SKIP_MARKER}: {why}");
                None
            }
        }
    });
    if guests.is_none() {
        eprintln!("{WASM_SKIP_MARKER}");
    }
    guests.as_ref()
}

fn python_ready() -> bool {
    common::python_wasi_ready(&bin())
}

/// Copy the WASM directive plugin into `dir` as `conformance.wasm`.
fn install_wasm_plugin(dir: &Path, guests: &Guests) {
    std::fs::copy(&guests.plugin, dir.join("conformance.wasm")).unwrap();
}

/// Copy the `tests/fixtures/python-plugins` files into `dir`.
fn install_python_fixtures(dir: &Path) {
    let fixtures = common::project_root().join("tests/fixtures/python-plugins");
    for entry in std::fs::read_dir(fixtures).unwrap() {
        let path = entry.unwrap().path();
        std::fs::copy(&path, dir.join(path.file_name().unwrap())).unwrap();
    }
}

// ---------------------------------------------------------------------------
// Native
// ---------------------------------------------------------------------------

#[test]
fn native_directive_in_check_query_report() {
    let dir = ledger("plugin \"check_commodity\"\nplugin \"auto_tag\"");
    for (cmd, out) in all_commands(dir.path()) {
        out.has("Missing Commodity directive for 'USD' in 'Assets:Bank'");
        if cmd == "query" {
            out.has("food");
        }
    }
}

#[test]
fn native_flag_in_check() {
    let dir = ledger("");
    run(dir.path(), &["check", "ledger.beancount"]).lacks("not declared");
    run(
        dir.path(),
        &[
            "check",
            "--native-plugin",
            "check_commodity",
            "ledger.beancount",
        ],
    )
    .has("error[PLUGIN]: Missing Commodity directive for 'USD' in 'Assets:Bank'");
}

/// `beancount.plugins.*` names resolve to the native plugins: no Python
/// runtime is started for them.
#[test]
fn native_is_preferred_for_beancount_plugin_names() {
    let dir = tempfile::tempdir().unwrap();
    install_python_fixtures(dir.path());
    run(dir.path(), &["check", "native_preferred.beancount"])
        .has("No errors found")
        .lacks("Python");
    let dir = ledger("plugin \"beancount.plugins.check_commodity\"");
    run(dir.path(), &["check", "ledger.beancount"])
        .has("error[PLUGIN]: Missing Commodity directive for 'USD' in 'Assets:Bank'")
        .lacks("Python");
}

// ---------------------------------------------------------------------------
// WASM directive plugin
// ---------------------------------------------------------------------------

#[test]
fn wasm_directive_in_check_query_report() {
    let Some(guests) = guests() else { return };
    let dir = ledger("plugin \"conformance.wasm\"");
    install_wasm_plugin(dir.path(), guests);
    for (cmd, out) in all_commands(dir.path()) {
        out.has("conformance: WASM plugin ran over 5 directives");
        if cmd == "query" {
            out.has("conformance-wasm");
        }
    }
}

#[test]
fn wasm_flag_in_check() {
    let Some(guests) = guests() else { return };
    let dir = ledger("");
    install_wasm_plugin(dir.path(), guests);
    run(
        dir.path(),
        &["check", "--plugin", "conformance.wasm", "ledger.beancount"],
    )
    .has("conformance: WASM plugin ran over 5 directives");
}

// ---------------------------------------------------------------------------
// Python
// ---------------------------------------------------------------------------

#[test]
fn python_file_in_check_query_report() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"tag_plugin.py\"\nplugin \"error_plugin.py\"");
    install_python_fixtures(dir.path());
    let located = format!("ledger.beancount:{}", SNACK_LINE + 1);
    for (cmd, out) in all_commands(dir.path()) {
        out.has("Transaction on 2024-01-03 has no payee");
        if cmd == "check" {
            // The error is located at its entry (the header is two lines,
            // so the transaction is on line SNACK_LINE + 1).
            out.has(&located);
        }
        if cmd == "query" {
            out.has("food");
        }
    }
}

/// `python:` before a file path runs that file in Python.
#[test]
fn python_prefixed_file_in_check() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"python:./error_plugin.py\"");
    install_python_fixtures(dir.path());
    run(dir.path(), &["check", "ledger.beancount"]).has("Transaction on 2024-01-03 has no payee");
}

/// `python:module` is refused by design (#1432): the sandbox cannot see
/// the host's Python path, so a plugin is referenced by file.
#[test]
fn python_module_name_is_refused() {
    let dir = ledger("plugin \"python:my_company.plugins.tagger\"");
    run(dir.path(), &["check", "ledger.beancount"])
        .has("is not supported by module name; reference the file directly");
}

/// `python:<name>` for a built-in Python plugin runs the Python
/// implementation, whose messages are beancount's, instead of the native
/// one.
#[test]
fn python_prefix_forces_builtin_python_plugins() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"python:leafonly\"");
    run(dir.path(), &["check", "ledger.beancount"])
        .has("ledger.beancount:3:1: error[PLUGIN]: Non-leaf account 'Assets:Bank' has postings on it")
        .has(PYTHON_RAN);
    let dir = ledger("plugin \"python:beancount.plugins.check_commodity\"");
    run(dir.path(), &["check", "ledger.beancount"])
        .has("Missing Commodity directive for 'USD' in 'Assets:Bank'")
        .has(PYTHON_RAN);
}

/// The plugin diagnostics in `out`, one per line, as `file:line: severity:
/// message` with the column dropped, sorted, so implementations can be
/// compared line for line.
fn plugin_diagnostics(out: &Out) -> Vec<String> {
    let mut lines: Vec<String> = out
        .text
        .lines()
        .filter_map(|l| {
            let at = l
                .find(" error[PLUGIN]")
                .or_else(|| l.find(" warning[PLUGIN]"))?;
            let (location, rest) = l.split_at(at);
            // `<dir>/ledger.beancount:3:1:` -> `ledger.beancount:3:`.
            let location = location.rsplit(['/', '\\']).next().unwrap_or(location);
            let location = if location.ends_with(":1:") {
                &location[..location.len() - 2]
            } else {
                location
            };
            Some(format!("{location}{rest}"))
        })
        .collect();
    lines.sort();
    lines
}

/// Every plugin rledger has both natively and in Python reports the same
/// thing either way, and what bean-check reports: its message, an error
/// (never a warning), at the same entry (#2539). Before, the native
/// implementations had messages of their own, `check_commodity` warned, and
/// `leafonly` reported every posting with no location.
///
/// Both implementations, compared line for line: `check_commodity` and
/// `leafonly`, native and `python:` built-in. The other plugins whose
/// beancount module also runs as a Python plugin (`coherent_cost`,
/// `onecommodity`, `unique_prices`, `commodity_attr`, `noduplicates`;
/// beancount's code is not vendored here) are held to the text bean-check
/// prints for the same ledger.
#[test]
fn native_and_python_implementations_agree() {
    // `check_commodity` and `leafonly` on BODY, which uses USD without a
    // `commodity` and posts to Assets:Bank, a parent.
    // The config exempts USD in Assets:Bank, so Expenses:Food reports it;
    // a `pad` posts to both its accounts, so Equity:Opening (a parent) is
    // reported too.
    let pad = "\n2024-01-01 open Equity:Opening\n2024-01-01 open Equity:Opening:Sub\n\
               2024-01-04 pad Assets:Bank:Sub Equity:Opening\n\
               2024-01-05 balance Assets:Bank:Sub 5 USD";
    for (plugin, extra, expected) in [
        (
            "check_commodity",
            "",
            &["<unknown>: error[PLUGIN]: Missing Commodity directive for 'USD' in 'Assets:Bank'"][..],
        ),
        (
            "check_commodity\" \"{'Assets:B.*': 'USD'}",
            "",
            &["<unknown>: error[PLUGIN]: Missing Commodity directive for 'USD' in 'Expenses:Food'"],
        ),
        (
            "leafonly",
            "",
            &[
                "ledger.beancount:3: error[PLUGIN]: Non-leaf account 'Assets:Bank' has postings on it",
            ],
        ),
        (
            "leafonly",
            pad,
            &[
                "ledger.beancount:15: error[PLUGIN]: Non-leaf account 'Equity:Opening' has postings on it",
                "ledger.beancount:3: error[PLUGIN]: Non-leaf account 'Assets:Bank' has postings on it",
            ],
        ),
    ] {
        let write = |dir: &Path, header: String| {
            std::fs::write(
                dir.join("ledger.beancount"),
                format!("{header}\n\n{BODY}{extra}\n"),
            )
            .unwrap();
        };
        let dir = tempfile::tempdir().unwrap();
        write(dir.path(), format!("plugin \"beancount.plugins.{plugin}\""));
        let native = run(dir.path(), &["check", "ledger.beancount"]);
        assert_eq!(plugin_diagnostics(&native), expected, "{}", native.text);
        native.failed_cleanly().lacks(PYTHON_RAN);
        if python_ready() {
            let dir = tempfile::tempdir().unwrap();
            write(dir.path(), format!("plugin \"python:{plugin}\""));
            let python = run(dir.path(), &["check", "ledger.beancount"]);
            python.has(PYTHON_RAN);
            assert_eq!(
                plugin_diagnostics(&python),
                plugin_diagnostics(&native),
                "{}",
                python.text
            );
        }
    }

    // The rest, each on a ledger of its own: (plugin and config, ledger
    // body after a header line and a blank line, what bean-check prints).
    // Where beancount joins a set (onecommodity's currencies, commodity_attr's
    // valid options) its order changes from run to run; rledger sorts the
    // currencies and keeps the options in the order the config writes them.
    let cases: [(&str, &str, &[&str]); 5] = [
        (
            "coherent_cost",
            "2024-01-01 open Assets:Stock\n2024-01-01 open Assets:Bank\n\
             2024-01-02 * \"Buy\"\n  Assets:Stock  1 HOOL {5 USD}\n  Assets:Bank  -5 USD\n\
             2024-01-03 * \"Gift\"\n  Assets:Stock  1 HOOL\n  Assets:Bank  -1 HOOL\n",
            &[
                "ledger.beancount:8: error[PLUGIN]: Currency 'HOOL' is used both with and without cost",
            ],
        ),
        (
            "onecommodity",
            "2024-01-01 open Assets:Bank\n2024-01-01 open Expenses:Food\n\
             2024-01-02 * \"a\"\n  Assets:Bank  -10 USD\n  Expenses:Food\n\
             2024-01-03 * \"b\"\n  Assets:Bank  -10 EUR\n  Expenses:Food\n",
            &[
                "ledger.beancount:8: error[PLUGIN]: More than one currency in account 'Assets:Bank': EUR,USD",
                "ledger.beancount:8: error[PLUGIN]: More than one currency in account 'Expenses:Food': EUR,USD",
            ],
        ),
        (
            "unique_prices",
            "2024-01-01 commodity HOOL\n2024-01-02 price HOOL 10 USD\n\
             2024-01-02 price HOOL 11 USD\n2024-01-03 price HOOL 12 USD\n\
             2024-01-03 price HOOL 12 USD\n",
            &["ledger.beancount:4: error[PLUGIN]: Disagreeing price entries"],
        ),
        (
            "commodity_attr\" \"{'name': None, 'asset-class': ('stock', 'bond')}",
            "2024-01-01 commodity HOOL\n  name: \"Hooli\"\n  asset-class: \"stock\"\n\
             2024-01-01 commodity EUR\n  asset-class: \"bogus\"\n",
            &[
                "ledger.beancount:6: error[PLUGIN]: Invalid value 'bogus' for attribute asset-class, Commodity directive EUR; valid options: stock, bond",
                "ledger.beancount:6: error[PLUGIN]: Missing attribute 'name' for Commodity directive EUR",
            ],
        ),
        (
            "noduplicates",
            "2024-01-01 open Assets:Bank\n2024-01-01 open Expenses:Food\n\
             2024-01-02 * \"Shop\" \"Lunch\"\n  Assets:Bank  -10 USD\n  Expenses:Food  10 USD\n\
             2024-01-02 * \"Shop\" \"Lunch\"\n  Assets:Bank  -10 USD\n  Expenses:Food  10 USD\n",
            // beancount follows "Duplicate entry: " with both entries'
            // Python reprs; rledger names the duplicate (the documented
            // divergence).
            &["ledger.beancount:8: error[PLUGIN]: Duplicate entry: 2024-01-02 \"Lunch\""],
        ),
    ];
    for (plugin, body, expected) in cases {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("ledger.beancount"),
            format!("plugin \"beancount.plugins.{plugin}\"\n\n{body}"),
        )
        .unwrap();
        let out = run(dir.path(), &["check", "ledger.beancount"]);
        assert_eq!(
            plugin_diagnostics(&out),
            expected,
            "{plugin}:\n{}",
            out.text
        );
        out.failed_cleanly();
    }

    // The inputs both kinds read (#2653): the WASM guest, which decodes the
    // `PluginInput` a native plugin is given, and a Python plugin read the
    // same tolerance options and the same interpolated postings, in the
    // ledger's order, and the Python plugin reads them exactly as it does
    // under bean-check (`INTERPOLATED`, `python_inputs_report`). Native
    // `sellgains` judging by them is held to bean-check in
    // `native_plugins_without_a_python_twin_match_beancount`.
    let wasm_list = guests().map(|guests| {
        let dir = tempfile::tempdir().unwrap();
        install_wasm_plugin(dir.path(), guests);
        write_inputs_ledger(dir.path(), "plugin \"conformance.wasm\"");
        let out = run(dir.path(), &["check", "ledger.beancount"]);
        reported_list(&out, "conformance: WASM plugin options:")
    });
    let python_list = python_ready().then(|| {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("inputs.py"), INPUTS_PY).unwrap();
        write_inputs_ledger(dir.path(), "plugin \"inputs.py\"");
        let out = run(dir.path(), &["check", "ledger.beancount"]);
        out.has(&python_inputs_report(INTERPOLATED));
        reported_list(&out, "conformance: Python plugin options:")
    });
    for list in [&wasm_list, &python_list].into_iter().flatten() {
        assert_eq!(list, INTERPOLATED);
    }
}

/// The `interpolated:` list of the report line starting `prefix` in `out`.
#[track_caller]
fn reported_list(out: &Out, prefix: &str) -> String {
    let line = out
        .text
        .lines()
        .find_map(|l| l.split_once(prefix).map(|(_, rest)| rest))
        .unwrap_or_else(|| panic!("no {prefix:?} line in:\n{}", out.text));
    let (_, list) = line
        .split_once("interpolated: ")
        .unwrap_or_else(|| panic!("no interpolated list in {line:?}"));
    list.trim_end().to_string()
}

/// The native plugins whose beancount modules the Python compat layer cannot
/// run (they need `inventory`, `account_types`, `number` or `loader`), held to
/// what beancount 3.2 gives for the same ledger (#2600): the validators to
/// the text bean-check prints, the transformers to the rows bean-query
/// returns for a query that shows their effect.
///
/// Rows are compared with whitespace collapsed and sorted (the two tools
/// align columns differently, and beancount emits `check_drained`'s balances
/// in set order). A metadata column prints a boolean as `True` in both (#3622).
#[test]
fn native_plugins_without_a_python_twin_match_beancount() {
    // Validators: (plugin and config, ledger body after a header line and a
    // blank line, what bean-check prints).
    let validators: [(&str, &str, &[&str]); 16] = [
        (
            // Python's `abs()` rounds units of 29 digits before a total cost
            // is divided by them.
            "check_average_cost",
            "2020-01-01 open Assets:S \"NONE\"\n2020-01-01 open Assets:C\n\
             2020-01-02 * \"buy\"\n  Assets:S  5 X {{100000 USD}}\n  Assets:C\n\
             2020-01-03 * \"sell\"\n  Assets:S  -110390.13178145679734909816645 X {{12345.67 USD}}\n  Assets:C\n",
            &[
                "ledger.beancount:8: error[PLUGIN]: Cost basis on reducing posting is too far from the average cost (0.1118367176555342324475625119 vs. 20000)",
            ],
        ),
        (
            // A `{{total}}` on fractional units: beancount books it as
            // `(T + 0 × N) / N`, so it prints `100`, not `1E+2`.
            "check_average_cost",
            "2020-01-01 open Assets:S \"NONE\"\n2020-01-01 open Assets:C\n\
             2020-01-02 * \"buy\"\n  Assets:S  0.5 X {{100 USD}}\n  Assets:C\n\
             2020-01-03 * \"sell\"\n  Assets:S  -0.25 X {{25 USD}}\n  Assets:C\n",
            &[
                "ledger.beancount:8: error[PLUGIN]: Cost basis on reducing posting is too far from the average cost (100 vs. 200)",
            ],
        ),
        (
            // The average in Python's decimal arithmetic: a `{{total}}` lot's
            // 28-digit cost, each product and sum rounded to 28 digits.
            "check_average_cost",
            "2020-01-01 open Assets:S \"NONE\"\n2020-01-01 open Assets:C\n\
             2020-01-02 * \"buy\"\n  Assets:S  3 STK {{100 USD}}\n  Assets:S  1 STK {50 USD}\n  Assets:C\n\
             2020-01-03 * \"sell off\"\n  Assets:S  -1 STK {10 USD}\n  Assets:C\n",
            &[
                "ledger.beancount:9: error[PLUGIN]: Cost basis on reducing posting is too far from the average cost (10 vs. 37.5000000000000000000000000)",
            ],
        ),
        (
            // Numbers print as Python's `str(Decimal)`: `1E-7`.
            "check_average_cost",
            "2020-01-01 open Assets:S \"NONE\"\n2020-01-01 open Assets:C\n\
             2020-01-02 * \"buy\"\n  Assets:S  10 STK {0.00000100 USD}\n  Assets:C\n\
             2020-01-03 * \"sell\"\n  Assets:S  -1 STK {0.0000001 USD}\n  Assets:C\n",
            &[
                "ledger.beancount:8: error[PLUGIN]: Cost basis on reducing posting is too far from the average cost (1E-7 vs. 0.00000100)",
            ],
        ),
        (
            // A `{{total}}` cost prints at Python's 28 digits.
            "check_average_cost\" \"0.1",
            "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock \"NONE\"\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {100 USD}\n  Assets:Cash\n\
             2024-01-03 * \"buy, total cost\"\n  Assets:Stock  3 AAA {{100 USD}}\n  Assets:Cash\n\
             2024-01-04 * \"sell, total cost\"\n  Assets:Stock  -3 AAA {{200 USD}}\n  Assets:Cash\n",
            &[
                "ledger.beancount:11: error[PLUGIN]: Cost basis on reducing posting is too far from the average cost (66.66666666666666666666666667 vs. 84.61538461538461538461538462)",
            ],
        ),
        (
            // Amounts print in beancount's inventory order, USD before EUR,
            // whatever order the postings were written in.
            "sellgains",
            "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n2024-01-01 open Income:Gains\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  100 AAA {10 EUR}\n  Assets:Stock  100 BBB {10 USD}\n  \
             Assets:Cash  -1000 EUR\n  Assets:Cash  -1000 USD\n\
             2024-01-03 * \"euros written first\"\n  Assets:Stock  -1 AAA {10 EUR} @ 13 EUR\n  \
             Assets:Stock  -1 BBB {10 USD} @ 13 USD\n  Assets:Cash  13 EUR\n  Assets:Cash  14 USD\n  \
             Income:Gains  -3 EUR\n  Income:Gains  -4 USD\n",
            &[
                "ledger.beancount:11: error[PLUGIN]: Invalid price vs. proceeds/gains: (13 USD, 13 EUR) vs. (14 USD, 13 EUR); difference: (-1 USD)",
            ],
        ),
        (
            // An implicit price is at its transaction's location, as
            // beancount's: `unique_prices` reports the disagreement there.
            "implicit_prices\"\nplugin \"beancount.plugins.unique_prices",
            "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {10 USD}\n  Assets:Cash\n\
             2024-01-02 * \"buy at another price\"\n  Assets:Stock  5 AAA {11 USD}\n  Assets:Cash\n",
            &["ledger.beancount:6: error[PLUGIN]: Disagreeing price entries"],
        ),
        (
            // The average is of what the account holds, each sale at its own
            // cost: 16.67 after the first sale, as beancount computes it.
            "check_average_cost",
            "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock \"NONE\"\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {10 USD}\n  Assets:Cash\n\
             2024-01-03 * \"buy\"\n  Assets:Stock  10 AAA {20 USD}\n  Assets:Cash\n\
             2024-01-04 * \"sell off-average\"\n  Assets:Stock  -5 AAA {10 USD}\n  Assets:Cash  50 USD\n\
             2024-01-05 * \"sell at the average before the last sale\"\n  \
             Assets:Stock  -5 AAA {15 USD}\n  Assets:Cash  75 USD\n\
             2024-01-06 * \"sell within one percent\"\n  Assets:Stock  -5 AAA {17.4 USD}\n  \
             Assets:Cash  87 USD\n",
            &[
                "ledger.beancount:11: error[PLUGIN]: Cost basis on reducing posting is too far from the average cost (10 vs. 15)",
                "ledger.beancount:14: error[PLUGIN]: Cost basis on reducing posting is too far from the average cost (15 vs. 16.66666666666666666666666667)",
            ],
        ),
        (
            "nounused",
            "2024-01-01 open Assets:Zeta\n2024-01-01 open Assets:Alpha\n2024-01-01 open Assets:Used\n\
             2024-01-01 open Assets:Closed\n2024-01-01 open Assets:Noted\n2024-01-01 open Assets:Cash\n\
             2024-01-02 * \"x\"\n  Assets:Used  1 USD\n  Assets:Cash\n\
             2024-01-03 close Assets:Closed\n2024-01-03 note Assets:Noted \"hi\"\n",
            &[
                "ledger.beancount:3: error[PLUGIN]: Unused account 'Assets:Zeta'",
                "ledger.beancount:4: error[PLUGIN]: Unused account 'Assets:Alpha'",
            ],
        ),
        (
            // Fees count toward the proceeds, a sale within twice the
            // tolerance passes, a typo and proceeds in another currency fail.
            "sellgains",
            "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n\
             2024-01-01 open Income:Gains\n2024-01-01 open Expenses:Fees\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {10 USD}\n  Assets:Cash\n\
             2024-01-03 * \"sell, fees counted\"\n  Assets:Stock  -2 AAA {10 USD} @ 13 USD\n  \
             Assets:Cash  25.92 USD\n  Expenses:Fees  0.08 USD\n  Income:Gains\n\
             2024-01-04 * \"sell with a typo in the proceeds\"\n  \
             Assets:Stock  -2 AAA {10 USD} @ 13 USD\n  Assets:Cash  27.00 USD\n  Income:Gains\n\
             2024-01-05 * \"within the tolerance\"\n  Assets:Stock  -3 AAA {10 USD} @ 13.333 USD\n  \
             Assets:Cash  40.00 USD\n  Income:Gains\n\
             2024-01-06 * \"proceeds in another currency\"\n  \
             Assets:Stock  -1 AAA {10 USD} @ 13 USD\n  Assets:Cash  13 USD\n  Assets:Cash  1 EUR\n  \
             Income:Gains  -1 EUR\n  Income:Gains\n",
            &[
                "ledger.beancount:15: error[PLUGIN]: Invalid price vs. proceeds/gains: (26 USD) vs. (27.00 USD); difference: (-1.00 USD)",
                "ledger.beancount:23: error[PLUGIN]: Invalid price vs. proceeds/gains: (13 USD) vs. (13 USD, 1 EUR); difference: (-1 EUR)",
            ],
        ),
        (
            // Units booking solved through the cost: a quotient that does
            // not terminate passes over its last digit (#3427), units solved
            // exactly beside a price set apart from the cost do not.
            "sellgains",
            "2021-01-01 open Assets:Stock\n2021-01-01 open Assets:Cash\n2021-01-01 open Income:Gains\n\
             2021-03-20 * \"units solved through the cost\"\n  \
             Assets:Stock  DYNE {135.6559 USD} @ 135.6559 USD\n  Assets:Cash  -1843 USD\n\
             2021-03-21 * \"units solved, a price apart from the cost\"\n  \
             Assets:Stock  DYNE {5 USD} @ 6 USD\n  Assets:Cash  -10 USD\n",
            &[
                "ledger.beancount:9: error[PLUGIN]: Invalid price vs. proceeds/gains: (-12 USD) vs. (-10 USD); difference: (-2 USD)",
            ],
        ),
        (
            // The ledger's `tolerance_multiplier` decides (#2653): 5 lets
            // proceeds 4 cents off pass and 11 cents off fail; the default
            // 0.5 fails both.
            "sellgains",
            "option \"tolerance_multiplier\" \"5\"\n\
             2024-01-01 open Assets:Cash\n\
             2024-01-01 open Assets:Stock\n\
             2024-01-01 open Income:Gains\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {100 USD}\n  Assets:Cash  -1000 USD\n\
             2024-01-05 * \"within five times the tolerance\"\n  Assets:Stock  -2 AAA {100 USD} @ 150 USD\n  Assets:Cash  300.04 USD\n  Income:Gains\n\
             2024-01-06 * \"beyond it\"\n  Assets:Stock  -2 AAA {100 USD} @ 150 USD\n  Assets:Cash  300.11 USD\n  Income:Gains\n",
            &[
                "ledger.beancount:14: error[PLUGIN]: Invalid price vs. proceeds/gains: (300 USD) vs. (300.11 USD); difference: (-0.11 USD)",
            ],
        ),
        (
            // A posting booking interpolated widens nothing (#2653): cash
            // computed as `40.0` gives no slack, where the same cash written
            // by hand allows 0.1.
            "sellgains",
            "2024-01-01 open Assets:Cash\n\
             2024-01-01 open Assets:Stock\n\
             2024-01-01 open Income:Gains\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {10.0 USD}\n  Assets:Cash  -100.0 USD\n\
             2024-01-05 * \"interpolated cash\"\n  Assets:Stock  -3 AAA {10.0 USD} @ 13.33 USD\n  Assets:Cash\n  Income:Gains  -10 USD\n\
             2024-01-06 * \"written cash\"\n  Assets:Stock  -3 AAA {10.0 USD} @ 13.33 USD\n  Assets:Cash  40.0 USD\n  Income:Gains  -10 USD\n",
            &[
                "ledger.beancount:9: error[PLUGIN]: Invalid price vs. proceeds/gains: (39.99 USD) vs. (40.0 USD); difference: (-0.01 USD)",
            ],
        ),
        (
            // `inferred_tolerance_default` (#2653): a currency's default
            // floors its tolerance, and `*` is the tolerance of a currency
            // nothing else gives one; with no option all three fail.
            "sellgains",
            "option \"inferred_tolerance_default\" \"USD:0.05\"\n\
             option \"inferred_tolerance_default\" \"*:0.02\"\n\
             2024-01-01 open Assets:Cash\n\
             2024-01-01 open Assets:Stock\n\
             2024-01-01 open Income:Gains\n\
             2024-01-01 open Assets:Euro\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {100 USD}\n  Assets:Cash  -1000 USD\n\
             2024-01-03 * \"buy in euros\"\n  Assets:Stock  10 BBB {10 EUR}\n  Assets:Euro  -100 EUR\n\
             2024-01-05 * \"within the dollar default\"\n  Assets:Stock  -2 AAA {100 USD} @ 150 USD\n  Assets:Cash  300.04 USD\n  Income:Gains\n\
             2024-01-06 * \"within the default for the rest\"\n  Assets:Stock  -1 BBB {10 EUR} @ 13.03 EUR\n  Assets:Euro  13 EUR\n  Income:Gains\n\
             2024-01-07 * \"beyond it\"\n  Assets:Stock  -1 BBB {10 EUR} @ 13.05 EUR\n  Assets:Euro  13 EUR\n  Income:Gains\n",
            &[
                "ledger.beancount:23: error[PLUGIN]: Invalid price vs. proceeds/gains: (13.05 EUR) vs. (13 EUR); difference: (0.05 EUR)",
            ],
        ),
        (
            // `infer_tolerance_from_cost` (#2653): units written to one place
            // imply a tolerance of 0.05 x 150 USD; whole units imply none.
            "sellgains",
            "option \"infer_tolerance_from_cost\" \"TRUE\"\n\
             2024-01-01 open Assets:Cash\n\
             2024-01-01 open Assets:Stock\n\
             2024-01-01 open Income:Gains\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {100 USD}\n  Assets:Cash  -1000 USD\n\
             2024-01-05 * \"units to one place\"\n  Assets:Stock  -2.0 AAA {100 USD} @ 150 USD\n  Assets:Cash  300.04 USD\n  Income:Gains\n\
             2024-01-06 * \"whole units\"\n  Assets:Stock  -2 AAA {100 USD} @ 150 USD\n  Assets:Cash  300.04 USD\n  Income:Gains\n",
            &[
                "ledger.beancount:14: error[PLUGIN]: Invalid price vs. proceeds/gains: (300 USD) vs. (300.04 USD); difference: (-0.04 USD)",
            ],
        ),
        (
            // All nine of beancount's pedantic plugins: check_commodity,
            // coherent_cost, leafonly, nounused, sellgains, unique_prices
            // here, and check_drained's balance below.
            "pedantic",
            "2024-01-01 commodity USD\n2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Cash:Sub\n\
             2024-01-01 open Assets:Stock\n2024-01-01 open Assets:Unused\n2024-01-01 open Income:Gains\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {10 USD}\n  Assets:Cash\n\
             2024-01-03 * \"gift\"\n  Assets:Stock  1 AAA\n  Assets:Cash:Sub  -1 AAA\n\
             2024-01-04 * \"sell typo\"\n  Assets:Stock  -2 AAA {10 USD} @ 13 USD\n  \
             Assets:Cash  27.00 USD\n  Income:Gains\n\
             2024-01-05 price AAA 12 USD\n2024-01-05 price AAA 13 USD\n\
             2024-01-07 close Assets:Cash:Sub\n",
            &[
                "<unknown>: error[PLUGIN]: Missing Commodity directive for 'AAA' in 'Assets:Cash:Sub'",
                "ledger.beancount:12: error[PLUGIN]: Currency 'AAA' is used both with and without cost",
                "ledger.beancount:15: error[PLUGIN]: Invalid price vs. proceeds/gains: (26 USD) vs. (27.00 USD); difference: (-1.00 USD)",
                "ledger.beancount:19: error[PLUGIN]: Disagreeing price entries",
                "ledger.beancount:4: error[PLUGIN]: Non-leaf account 'Assets:Cash' has postings on it",
                "ledger.beancount:7: error[PLUGIN]: Unused account 'Assets:Unused'",
            ],
        ),
    ];
    // Every case runs, and every mismatch is reported together.
    let mut mismatches: Vec<String> = Vec::new();
    for (plugin, body, expected) in validators {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("ledger.beancount"),
            format!("plugin \"beancount.plugins.{plugin}\"\n\n{body}"),
        )
        .unwrap();
        let out = run(dir.path(), &["check", "ledger.beancount"]);
        // Every case reports an error, so `check` fails, as bean-check does.
        if plugin_diagnostics(&out) != expected || out.code != Some(1) {
            mismatches.push(format!("{plugin}: expected {expected:#?}\n{}", out.text));
        }
        // check_drained's balance the day after the close, failing:
        // bean-check reports `expected 0 AAA != accumulated -1 AAA`.
        if plugin == "pedantic"
            && !out.text.contains(
                "Balance failed for Assets:Cash:Sub: expected 0 AAA, got -1 AAA (1 AAA too little)",
            )
        {
            mismatches.push(format!("pedantic: no check_drained balance\n{}", out.text));
        }
    }

    let closing = "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n2024-01-01 open Assets:C\n\
                   2024-01-01 open Assets:Cash\n\
                   2024-01-02 * \"fund\"\n  Assets:A  2 AAA\n  Assets:B  2 BBB\n  Assets:C  2 CCC\n  \
                   Assets:Cash  -2 AAA\n  Assets:Cash  -2 BBB\n  Assets:Cash  -2 CCC\n\
                   2024-01-03 * \"close\"\n  Assets:A  -2 AAA\n    closing: TRUE\n  \
                   Assets:B  -1 BBB\n    closing: \"yes\"\n  Assets:C  -2 CCC\n    closing: FALSE\n  \
                   Assets:Cash  2 AAA\n  Assets:Cash  1 BBB\n  Assets:Cash  2 CCC\n";
    let auto = "2024-01-05 * \"x\"\n  Expenses:Food  1 USD\n  Assets:Cash\n\
                2024-01-03 note Assets:Noted \"a note\"\n2024-01-04 balance Assets:Bal 0 USD\n\
                2024-01-06 close Assets:Closed\n\
                2024-01-07 custom \"budget\" Expenses:Custom \"monthly\" 10 USD\n";
    // Transformers: (plugin and config, ledger body, query, the rows
    // bean-query returns, sorted).
    let transformers: [(&str, &str, &str, &[&str]); 9] = [
        (
            // A base account that is not an account name falls back to the
            // default, as beancount's does.
            "currency_accounts\" \"not an account",
            "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Euro\n\
             2024-01-02 * \"x\"\n  Assets:Euro  10 EUR @ 1.1 USD\n  Assets:Cash  -11 USD\n",
            "SELECT account, position",
            &[
                "Assets:Cash -11.0 USD",
                "Assets:Euro 10 EUR",
                "Equity:CurrencyAccounts:EUR -10 EUR",
                "Equity:CurrencyAccounts:USD 11.0 USD",
            ],
        ),
        (
            // A currency first posted after the close gets no check.
            "check_drained",
            "2024-01-01 open Assets:A\n2024-01-01 open Assets:Cash\n\
             2024-01-02 * \"fund\"\n  Assets:A  2 AAA\n  Assets:Cash  -2 AAA\n\
             2024-01-04 * \"drain\"\n  Assets:A  -2 AAA\n  Assets:Cash  2 AAA\n\
             2024-01-05 close Assets:A\n\
             2024-01-07 * \"late\"\n  Assets:A  1 BBB\n  Assets:Cash  -1 BBB\n",
            "SELECT date, account, amount FROM #balances",
            &["2024-01-06 Assets:A 0 AAA"],
        ),
        (
            // An account a note, balance or close names gets its open, at its
            // first use; one only a `custom` names does not.
            "auto_accounts",
            auto,
            "SELECT account FROM #accounts",
            &[
                "Assets:Bal",
                "Assets:Cash",
                "Assets:Closed",
                "Assets:Noted",
                "Expenses:Food",
            ],
        ),
        (
            "auto_accounts",
            auto,
            "SELECT date, type FROM #entries",
            &[
                "2024-01-03 note",
                "2024-01-03 open",
                "2024-01-04 balance",
                "2024-01-04 open",
                "2024-01-05 open",
                "2024-01-05 open",
                "2024-01-05 transaction",
                "2024-01-06 close",
                "2024-01-06 open",
                "2024-01-07 custom",
            ],
        ),
        (
            // Any truthy `closing` value, and the marker is removed.
            "check_closing",
            closing,
            "SELECT date, account, amount FROM #balances",
            &["2024-01-04 Assets:A 0 AAA", "2024-01-04 Assets:B 0 BBB"],
        ),
        (
            "check_closing",
            closing,
            "SELECT account, meta('closing') WHERE number < 0",
            &[
                "Assets:A",
                "Assets:B",
                "Assets:C False",
                "Assets:Cash",
                "Assets:Cash",
                "Assets:Cash",
            ],
        ),
        (
            // A currency only a `balance` names gets no check.
            "check_drained",
            "2024-01-01 open Assets:A AAA,ZZZ\n2024-01-01 open Assets:Cash\n2024-01-01 open Expenses:X\n\
             2024-01-02 * \"fund\"\n  Assets:A  2 AAA\n  Assets:Cash  -2 AAA\n\
             2024-01-03 balance Assets:A 0 CCC\n\
             2024-01-04 * \"drain\"\n  Assets:A  -2 AAA\n  Assets:Cash  2 AAA\n\
             2024-01-05 close Assets:A\n2024-01-05 close Expenses:X\n",
            "SELECT date, account, amount FROM #balances",
            &[
                "2024-01-03 Assets:A 0 CCC",
                "2024-01-06 Assets:A 0 AAA",
                "2024-01-06 Assets:A 0 ZZZ",
            ],
        ),
        (
            "currency_accounts\" \"Equity:Trading",
            "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Euro\n2024-01-01 open Assets:Pound\n\
             2024-01-02 * \"x\"\n  Assets:Pound  10 GBP @ 1.3 USD\n  Assets:Cash  -24 USD\n  \
             Assets:Euro  10 EUR @ 1.1 USD\n",
            "SELECT account, position, entry_meta('currency_accounts_processed')",
            &[
                "Assets:Cash -24.0 USD True",
                "Assets:Euro 10 EUR True",
                "Assets:Pound 10 GBP True",
                "Equity:Trading:EUR -10 EUR True",
                "Equity:Trading:GBP -10 GBP True",
                "Equity:Trading:USD 24.0 USD True",
            ],
        ),
        (
            "implicit_prices",
            "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n2024-01-01 open Assets:Euro\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 AAA {10 USD}\n  Assets:Cash\n\
             2024-01-02 * \"buy again, same price\"\n  Assets:Stock  5 AAA {10 USD}\n  Assets:Cash\n\
             2024-01-03 * \"buy with a price\"\n  Assets:Stock  5 AAA {11 USD} @ 12 USD\n  Assets:Cash\n\
             2024-01-04 * \"sell at a price\"\n  Assets:Stock  -5 AAA {10 USD} @ 13 USD\n  \
             Assets:Cash  65 USD\n  Assets:Cash  -15 USD\n\
             2024-01-05 * \"sell, no price\"\n  Assets:Stock  -5 AAA {10 USD}\n  Assets:Cash  50 USD\n\
             2024-01-06 * \"convert\"\n  Assets:Euro  10 EUR @ 1.1 USD\n  Assets:Cash\n",
            "SELECT date, currency, amount FROM #prices",
            &[
                "2024-01-02 AAA 10 USD",
                "2024-01-03 AAA 12 USD",
                "2024-01-04 AAA 13 USD",
                "2024-01-06 EUR 1 USD",
            ],
        ),
    ];
    for (plugin, body, query, expected) in transformers {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("ledger.beancount"),
            format!("plugin \"beancount.plugins.{plugin}\"\n\n{body}"),
        )
        .unwrap();
        let output = Command::new(bin())
            .args(["query", "ledger.beancount", query])
            .current_dir(dir.path())
            .env("RLEDGER_CONFIG_DIR", dir.path())
            .env("PROGRAMDATA", dir.path())
            .output()
            .expect("run rledger");
        let stdout = String::from_utf8_lossy(&output.stdout);
        // Drop the header, the rule under it and blank lines.
        let mut rows: Vec<String> = stdout
            .lines()
            .skip(2)
            .filter(|l| !l.trim().is_empty())
            .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
            .collect();
        rows.sort();
        if rows != expected {
            mismatches.push(format!(
                "{plugin}: {query}: expected {expected:#?}\n{stdout}{}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
    }
    assert!(
        mismatches.is_empty(),
        "{} mismatches with beancount across the 20 cases:\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}

/// A ledger with a copy of every directive type `noduplicates` compares,
/// and near-copies it must not report, after a header line and a blank line
/// (#2599). Each `dup` line repeats the directive before it, differing at
/// most in metadata, the order of tags, custom values or postings, or `@@`
/// for `@`; each `distinct` line differs in a field that counts.
const NODUPLICATES_LEDGER: &str = "\
2024-01-01 open Assets:Bank USD
2024-01-01 open Assets:Bank USD
2024-01-01 open Assets:Old
2024-01-01 open Equity:Opening
2024-01-01 open Expenses:Food
2024-01-01 commodity USD
2024-01-01 commodity USD
  name: \"US Dollar\"
2024-01-02 pad Assets:Bank Equity:Opening
2024-01-02 pad Assets:Bank Equity:Opening
2024-01-03 balance Assets:Bank 10 USD
2024-01-03 balance Assets:Bank 10 USD
2024-01-03 balance Assets:Bank 10.00 USD
2024-01-04 note Assets:Bank \"hello\" #a #b
2024-01-04 note Assets:Bank \"hello\" #b #a
2024-01-04 note Assets:Bank \"hello2\"
2024-01-04 document Assets:Bank \"doc.pdf\"
2024-01-04 document Assets:Bank \"doc.pdf\"
2024-01-04 event \"location\" \"Paris\"
2024-01-04 event \"location\" \"Paris\"
2024-01-04 event \"location\" \"Rome\"
2024-01-04 query \"q\" \"SELECT 1\"
2024-01-04 query \"q\" \"SELECT 1\"
2024-01-04 price USD 1 EUR
2024-01-04 price USD 1 EUR
2024-01-04 custom \"budget\" \"a\" Expenses:Food
2024-01-04 custom \"budget\" Expenses:Food \"a\"
2024-01-04 custom \"budget\" \"a\" \"Expenses:Food\"
2024-01-05 * \"Shop\" \"Lunch\"
  Assets:Bank  -10 USD
  Expenses:Food  10 USD
2024-01-05 * \"Shop\" \"Lunch\"
  src: \"import\"
  Expenses:Food  10 USD
  Assets:Bank  -10 USD
2024-01-05 ! \"Shop\" \"Lunch\"
  Assets:Bank  -10 USD
  Expenses:Food  10 USD
2024-01-06 * \"Buy\"
  Expenses:Food  2 HOOL @@ 10 USD
  Assets:Bank
2024-01-06 * \"Buy\"
  Expenses:Food  2 HOOL @ 5 USD
  Assets:Bank
2024-06-01 close Assets:Old
2024-06-01 close Assets:Old
";

/// `noduplicates` compares every directive type but `price`, as beancount's
/// does (#2599; before, only transactions): on [`NODUPLICATES_LEDGER`] it
/// reports the lines bean-check reports, natively and as beancount's own
/// plugin (`compare.hash_entries(entries, exclude_meta=True)`) running in
/// the Python compat layer.
#[test]
fn noduplicates_compares_every_directive_type() {
    let write = |header: &str| {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("ledger.beancount"),
            format!("{header}\n\n{NODUPLICATES_LEDGER}"),
        )
        .unwrap();
        std::fs::write(dir.path().join("doc.pdf"), "").unwrap();
        dir
    };
    // What bean-check 3 reports for this ledger: "Duplicate entry" at each
    // of these lines (open, commodity, pad, balance, note, document, event,
    // query, custom, transaction, transaction, close).
    let lines = [4, 9, 12, 14, 17, 20, 22, 25, 29, 34, 44, 48];

    let dir = write("plugin \"beancount.plugins.noduplicates\"");
    let native = run(dir.path(), &["check", "ledger.beancount"]);
    native.failed_cleanly().lacks(PYTHON_RAN);
    let native = plugin_diagnostics(&native);
    let mut reported: Vec<usize> = native
        .iter()
        .map(|l| {
            assert!(l.contains(" error[PLUGIN]: Duplicate entry: "), "{l}");
            let line = l.strip_prefix("ledger.beancount:").expect(l);
            line[..line.find(':').unwrap()].parse().unwrap()
        })
        .collect();
    reported.sort_unstable();
    assert_eq!(reported, lines, "{native:#?}");
    // Each names the duplicate.
    for message in [
        "ledger.beancount:4: error[PLUGIN]: Duplicate entry: 2024-01-01 open Assets:Bank",
        "ledger.beancount:9: error[PLUGIN]: Duplicate entry: 2024-01-01 commodity USD",
        "ledger.beancount:12: error[PLUGIN]: Duplicate entry: 2024-01-02 pad Assets:Bank Equity:Opening",
        "ledger.beancount:14: error[PLUGIN]: Duplicate entry: 2024-01-03 balance Assets:Bank 10 USD",
        "ledger.beancount:17: error[PLUGIN]: Duplicate entry: 2024-01-04 note Assets:Bank \"hello\"",
        "ledger.beancount:22: error[PLUGIN]: Duplicate entry: 2024-01-04 event \"location\" \"Paris\"",
        "ledger.beancount:25: error[PLUGIN]: Duplicate entry: 2024-01-04 query \"q\"",
        "ledger.beancount:29: error[PLUGIN]: Duplicate entry: 2024-01-04 custom \"budget\"",
        "ledger.beancount:34: error[PLUGIN]: Duplicate entry: 2024-01-05 \"Lunch\"",
        "ledger.beancount:44: error[PLUGIN]: Duplicate entry: 2024-01-06 \"Buy\"",
        "ledger.beancount:48: error[PLUGIN]: Duplicate entry: 2024-06-01 close Assets:Old",
    ] {
        assert!(
            native.iter().any(|l| l == message),
            "{message}\n{native:#?}"
        );
    }

    if python_ready() {
        // beancount's `noduplicates`, whose code is not vendored here: the
        // one call it makes.
        let dir = write("plugin \"noduplicates.py\"");
        std::fs::write(
            dir.path().join("noduplicates.py"),
            "from beancount.core import compare\n\
             __plugins__ = ('validate_no_duplicates',)\n\
             def validate_no_duplicates(entries, unused_options_map):\n    \
                 unused_hashes, errors = compare.hash_entries(entries, exclude_meta=True)\n    \
                 return entries, errors\n",
        )
        .unwrap();
        let python = run(dir.path(), &["check", "ledger.beancount"]);
        python.failed_cleanly().has(PYTHON_RAN).lacks("Traceback");
        // Python's message goes on with both entries' reprs; the locations
        // are what is compared.
        let at = |diagnostics: Vec<String>| -> Vec<String> {
            diagnostics
                .into_iter()
                .map(|l| l[..l.find(" error[PLUGIN]: Duplicate entry: ").expect(&l)].to_string())
                .collect()
        };
        assert_eq!(
            at(plugin_diagnostics(&python)),
            at(native),
            "{}",
            python.text
        );
    }
}

/// A Python plugin sees an event's description, a query's string and a
/// posting's price as beancount presents them (a `@@` total as the per-unit
/// price), and entries it returns unchanged come back as written (#2599).
/// Before, the compat layer read the wrong wire fields, so the description,
/// the query and every price were empty, and returning any of those entries
/// failed the whole plugin with a serialization error.
#[test]
fn python_compat_reads_events_queries_and_prices() {
    if !python_ready() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("ledger.beancount"),
        "plugin \"show.py\"\n\n\
         2024-01-01 open Assets:Bank\n2024-01-01 open Assets:Stock\n\
         2024-01-02 event \"location\" \"Paris\"\n\
         2024-01-02 query \"cash\" \"SELECT account\"\n\
         2024-01-03 * \"Buy\"\n  Assets:Stock  2 HOOL @@ 10.00 USD\n  Assets:Bank\n\
         2024-01-04 * \"Buy\"\n  Assets:Stock  3 HOOL @ 4 USD\n  Assets:Bank\n\
         2024-01-05 * \"Buy\"\n  Assets:Stock  3 HOOL @@ 10 USD\n  Assets:Bank\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("show.py"),
        "from beancount.core import data\n\
         __plugins__ = ['show']\n\
         def show(entries, options_map):\n    \
             seen = []\n    \
             for e in entries:\n        \
                 if isinstance(e, data.Event):\n            \
                     seen.append(f'event {e.type}={e.description}')\n        \
                 elif isinstance(e, data.Query):\n            \
                     seen.append(f'query {e.name}={e.query_string}')\n        \
                 elif isinstance(e, data.Transaction):\n            \
                     seen.append(f'price {e.postings[0].price.number} {e.postings[0].price.currency}')\n    \
             return entries, [ValidationError(None, '; '.join(seen), None)]\n",
    )
    .unwrap();
    run(dir.path(), &["check", "ledger.beancount"])
        .has(PYTHON_RAN)
        .has(
            "event location=Paris; query cash=SELECT account; price 5.00 USD; price 4 USD; \
             price 3.333333333333333333333333333 USD",
        )
        .lacks("serialization error");
    // Returned unchanged, the entries are the ledger as written: the same
    // postings, `@@` totals and weights, to the digit, as without the plugin.
    let query = |dir: &Path| {
        run(
            dir,
            &[
                "query",
                "-f",
                "json",
                "ledger.beancount",
                "SELECT date, account, position, price, weight",
            ],
        )
        .text
        .lines()
        // The JSON document, without the runtime's notice or the plugin's
        // report.
        .skip_while(|l| *l != "{")
        .take_while(|l| *l != "}")
        .collect::<Vec<_>>()
        .join("\n")
    };
    let with_plugin = query(dir.path());
    let source = std::fs::read_to_string(dir.path().join("ledger.beancount")).unwrap();
    let bare = tempfile::tempdir().unwrap();
    std::fs::write(
        bare.path().join("ledger.beancount"),
        source.replacen("plugin \"show.py\"", "", 1),
    )
    .unwrap();
    let without = query(bare.path());
    assert!(without.contains("\"10.00\""), "{without}");
    assert_eq!(with_plugin, without);
}

/// `beancount.core.realization` and `beancount.core.compare`, which
/// beancount's own `leafonly` and `noduplicates` import, are in the compat
/// layer (#2540; the import failed before). These plugins call them as
/// beancount's do: `realize(entries, compute_balance=False)` and its tree
/// walk, and `compare.hash_entries(entries, exclude_meta=True)`.
#[test]
fn python_compat_realization_and_compare() {
    if !python_ready() {
        return;
    }
    // As beancount's `leafonly`: a non-leaf account holding anything but
    // an open or a balance, reported at its open.
    let dir = python_plugin(
        "leaves",
        "from beancount.core import data, getters, realization\n\
         __plugins__ = ['leaves']\n\
         def leaves(entries, options_map):\n    \
             root = realization.realize(entries, compute_balance=False)\n    \
             opens = getters.get_account_open_close(entries)\n    \
             errors = []\n    \
             for real in realization.iter_children(root):\n        \
                 if len(real) == 0 or not real.txn_postings:\n            \
                     continue\n        \
                 if all(isinstance(p, (data.Open, data.Balance)) for p in real.txn_postings):\n            \
                     continue\n        \
                 open_entry = opens[real.account][0]\n        \
                 errors.append(ValidationError(open_entry.meta,\n            \
                     f\"Non-leaf account '{real.account}' has postings on it\", open_entry))\n    \
             assert realization.get(root, 'Assets:Bank:Sub').account == 'Assets:Bank:Sub'\n    \
             assert realization.contains(root, 'Expenses') and not realization.contains(root, 'Income')\n    \
             leaves = [r.account for r in realization.iter_children(root, leaf_only=True)]\n    \
             errors.append(ValidationError(None, f'leaves={leaves}', None))\n    \
             return entries, errors\n",
    );
    run(dir.path(), &["check", "ledger.beancount"])
        .failed_cleanly()
        .has("ledger.beancount:3:1: error[PLUGIN]: Non-leaf account 'Assets:Bank' has postings on it")
        .has("leaves=['Assets:Bank:Sub', 'Expenses:Food']")
        .lacks("Traceback");

    // As beancount's `noduplicates`, plus `includes_entries`.
    let dir = python_plugin(
        "dups",
        "from beancount.core import compare\n\
         __plugins__ = ['dups']\n\
         def dups(entries, options_map):\n    \
             _, errors = compare.hash_entries(entries, exclude_meta=True)\n    \
             unique = list({compare.hash_entry(e, exclude_meta=True): e for e in entries}.values())\n    \
             ok, missing = compare.includes_entries(unique[:2], unique)\n    \
             assert ok and missing == [], (ok, missing)\n    \
             ok, missing = compare.includes_entries(unique, unique[:2])\n    \
             errors.append(ValidationError(None, f'includes={ok} missing={len(missing)}', None))\n    \
             return entries, errors\n",
    );
    let snack = "2024-01-03 * \"Snack\"\n  Assets:Bank  -2 USD\n  Expenses:Food\n";
    let source = std::fs::read_to_string(dir.path().join("ledger.beancount")).unwrap();
    std::fs::write(
        dir.path().join("ledger.beancount"),
        format!("{source}\n{snack}"),
    )
    .unwrap();
    let out = run(dir.path(), &["check", "ledger.beancount"]);
    out.failed_cleanly()
        .has(&format!(
            "ledger.beancount:{}:1: error[PLUGIN]: Duplicate entry: ",
            SNACK_LINE + 4
        ))
        .has("includes=False missing=3")
        .lacks("Traceback");
    assert_eq!(
        out.text.matches("Duplicate entry").count(),
        1,
        "{}",
        out.text
    );

    // The balance needs `beancount.core.inventory`, which is not there:
    // asking for it is an error naming the way around, not a tree without
    // balances.
    let dir = python_plugin(
        "balances",
        "from beancount.core import realization\n\
         __plugins__ = ['balances']\n\
         def balances(entries, options_map):\n    \
             realization.realize(entries)\n    \
             return entries, []\n",
    );
    run(dir.path(), &["check", "ledger.beancount"])
        .failed_cleanly()
        .has("NotImplementedError")
        .has("pass compute_balance=False");
}

/// Native and Python plugins in one ledger (the `with_plugins` fixture):
/// each one's effect shows.
#[test]
fn native_and_python_together() {
    if !python_ready() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    install_python_fixtures(dir.path());
    run(dir.path(), &["check", "with_plugins.beancount"])
        .has("with_plugins.beancount:21:1: error[PLUGIN]: Transaction on 2020-01-15 has no payee")
        .has("with_plugins.beancount:17:1: error[PLUGIN]: Non-leaf account 'Expenses:Food' has postings on it");
}

/// What a plugin prints goes to stderr and leaves its result intact.
#[test]
fn python_print_reaches_stderr_without_corrupting_output() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"count_plugin.py\"");
    install_python_fixtures(dir.path());
    run(dir.path(), &["check", "ledger.beancount"])
        .has("Entry counts: {")
        .has("No errors found");
}

// ---------------------------------------------------------------------------
// WASM importer
// ---------------------------------------------------------------------------

fn extract(dir: &Path, guests: &Guests, content: &str, flags: &[&str]) -> Out {
    std::fs::copy(&guests.importer, dir.join("importer.wasm")).unwrap();
    std::fs::write(dir.join("statement.conformance"), content).unwrap();
    let mut args: Vec<&str> = flags.to_vec();
    args.extend([
        "extract",
        "--wasm-importer",
        "importer.wasm",
        "--account",
        "Assets:Bank",
        "statement.conformance",
    ]);
    run(dir, &args)
}

#[test]
fn wasm_importer_in_extract() {
    let Some(guests) = guests() else { return };
    let dir = tempfile::tempdir().unwrap();
    extract(dir.path(), guests, "statement", &[])
        .has("conformance: WASM importer ran")
        .has("2024-01-15 * \"conformance import\"")
        .has("Expenses:Conformance   12.34 USD");
}

/// `importers.toml`'s `[payees]` rewrites a WASM importer's payee like a
/// built-in's (#2550): the step runs on every importer's output. The guest
/// writes no payee, so its narration is matched, and is kept.
#[test]
fn wasm_importer_output_gets_payee_rewrites() {
    let Some(guests) = guests() else { return };
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("importers.toml"),
        "[payees]\n\"/^conformance\\\\b/\" = \"Conformance Bank\"\n",
    )
    .unwrap();
    extract(dir.path(), guests, "statement", &[])
        .has("2024-01-15 * \"Conformance Bank\" \"conformance import\"");
}

// ---------------------------------------------------------------------------
// Limits: time budget
// ---------------------------------------------------------------------------

/// The budget message: names the budget and how to raise it.
fn budget(secs: u64) -> String {
    format!(
        "exceeded its {secs}-second time budget (rledger raises it with \
         --plugin-max-time-secs or [plugins] max_time_secs)"
    )
}

/// Run `f` with the budget set by the flag, then by the config file.
fn both_budget_sources(dir: &Path, secs: u64, f: impl Fn(&[&str]) -> Out) {
    let secs_str = secs.to_string();
    f(&["--plugin-max-time-secs", &secs_str])
        .failed_cleanly()
        .has(&budget(secs));
    std::fs::write(
        dir.join("config.toml"),
        format!("[plugins]\nmax_time_secs = {secs}\n"),
    )
    .unwrap();
    f(&[]).failed_cleanly().has(&budget(secs));
    std::fs::remove_file(dir.join("config.toml")).unwrap();
}

#[test]
fn wasm_plugin_time_budget() {
    let Some(guests) = guests() else { return };
    let dir = ledger("plugin \"conformance.wasm\" \"burn\"");
    install_wasm_plugin(dir.path(), guests);
    // The default (30 s) stops it too, and says so.
    run(dir.path(), &["check", "ledger.beancount"])
        .failed_cleanly()
        .has(&budget(30));
    both_budget_sources(dir.path(), 1, |flags| {
        let mut args = flags.to_vec();
        args.extend(["check", "ledger.beancount"]);
        run(dir.path(), &args)
    });
}

#[test]
fn python_plugin_time_budget() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"burn.py\"");
    std::fs::write(
        dir.path().join("burn.py"),
        "__plugins__ = ['burn']\ndef burn(entries, options_map):\n    while True:\n        pass\n",
    )
    .unwrap();
    both_budget_sources(dir.path(), 3, |flags| {
        let mut args = flags.to_vec();
        args.extend(["check", "ledger.beancount"]);
        run(dir.path(), &args)
    });
}

#[test]
fn wasm_importer_time_budget() {
    let Some(guests) = guests() else { return };
    let dir = tempfile::tempdir().unwrap();
    both_budget_sources(dir.path(), 1, |flags| {
        extract(dir.path(), guests, "burn", flags)
    });
}

// ---------------------------------------------------------------------------
// Limits: memory
// ---------------------------------------------------------------------------

const OUT_OF_MEMORY: &str = "ran out of the 256 MiB sandbox memory limit (rledger raises it with \
     --plugin-max-memory-mb or [plugins] max_memory_mb)";

#[test]
fn wasm_plugin_memory_cap() {
    let Some(guests) = guests() else { return };
    let dir = ledger("plugin \"conformance.wasm\" \"alloc\"");
    install_wasm_plugin(dir.path(), guests);
    run(dir.path(), &["check", "ledger.beancount"])
        .failed_cleanly()
        .has(OUT_OF_MEMORY);
}

#[test]
fn python_plugin_memory_cap() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"hog.py\"");
    // One allocation past the cap: refused by the sandbox (CPython turns
    // the refusal into a MemoryError), where an unlimited one succeeds.
    std::fs::write(
        dir.path().join("hog.py"),
        "__plugins__ = ['hog']\n\
         def hog(entries, options_map):\n    \
             held = bytearray(300 << 20)\n    \
             return entries, []\n",
    )
    .unwrap();
    run(dir.path(), &["check", "ledger.beancount"])
        .failed_cleanly()
        .has(
            "ran out of the sandbox memory limit (MemoryError; rledger raises it with \
             --plugin-max-memory-mb or [plugins] max_memory_mb)",
        );
}

#[test]
fn wasm_importer_memory_cap() {
    let Some(guests) = guests() else { return };
    let dir = tempfile::tempdir().unwrap();
    extract(dir.path(), guests, "alloc", &[])
        .failed_cleanly()
        .has(OUT_OF_MEMORY);
}

// ---------------------------------------------------------------------------
// Limits: isolation
// ---------------------------------------------------------------------------

/// A WASM plugin or importer that imports anything (here WASI's
/// `fd_read`, which a file-reading guest needs) is refused: guests get no
/// host functions at all, so no filesystem and no network.
#[test]
fn wasm_guests_cannot_import_host_functions() {
    let wat = r#"(module
        (import "wasi_snapshot_preview1" "fd_read" (func (param i32 i32 i32 i32) (result i32)))
        (memory (export "memory") 1)
        (func (export "alloc") (param i32) (result i32) i32.const 0)
        (func (export "__rustledger_abi_version") (result i32) i32.const 4)
        (func (export "process") (param i32 i32) (result i64) i64.const 0)
        (func (export "identify") (param i32 i32) (result i64) i64.const 0)
        (func (export "extract") (param i32 i32) (result i64) i64.const 0)
        (func (export "extract_enriched") (param i32 i32) (result i64) i64.const 0)
        (func (export "metadata") (result i64) i64.const 0))"#;
    let dir = ledger("plugin \"reader.wasm\"");
    std::fs::write(
        dir.path().join("reader.wasm"),
        wat::parse_str(wat).expect("WAT parses"),
    )
    .unwrap();
    run(dir.path(), &["check", "ledger.beancount"])
        .failed_cleanly()
        .has("wasi_snapshot_preview1");
    std::fs::write(dir.path().join("statement.conformance"), "x").unwrap();
    run(
        dir.path(),
        &[
            "extract",
            "--wasm-importer",
            "reader.wasm",
            "--account",
            "Assets:Bank",
            "statement.conformance",
        ],
    )
    .failed_cleanly()
    .has("forbidden import wasi_snapshot_preview1::fd_read");
}

/// A Python plugin sees exactly `/lib` (the standard library), read-only,
/// and nothing of the host (its inputs arrive on stdin): not the
/// ledger's directory, not `$HOME`, not `/etc/passwd`, not the network.
#[test]
fn python_plugin_isolation() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"probe.py\"");
    let ledger_dir = dir.path().canonicalize().unwrap();
    let home = std::env::var("HOME").unwrap_or_else(|_| "/root".to_string());
    std::fs::write(dir.path().join("secret.txt"), "host secret").unwrap();
    let probe = format!(
        r"
import os
__plugins__ = ['probe']

def _try(f):
    try:
        f()
        return 'OK'
    except Exception as e:
        return type(e).__name__

def probe(entries, options_map):
    listable = sorted(p for p in ['/', '/lib', '/work', '/tmp', '/etc', '/home',
                                  {ledger_dir:?}, {home:?}]
                      if _try(lambda: os.listdir(p)) == 'OK')
    reads = {{
        'secret': _try(lambda: open({secret:?}).read()),
        'passwd': _try(lambda: open('/etc/passwd').read()),
        'escape': _try(lambda: open('/lib/../../etc/passwd').read()),
    }}
    writes = {{p: _try(lambda: open(p, 'w').write('x'))
               for p in ['/work/x', '/lib/x', '/x', '/tmp/x']}}
    net = _try(lambda: __import__('socket').create_connection(('1.1.1.1', 80), 1))
    return entries, [ValidationError(None, f'listable={{listable}}', None),
                     ValidationError(None, f'reads={{reads}}', None),
                     ValidationError(None, f'writes={{writes}}', None),
                     ValidationError(None, f'net={{net}}', None)]
",
        ledger_dir = ledger_dir.display().to_string(),
        home = home,
        secret = ledger_dir.join("secret.txt").display().to_string(),
    );
    std::fs::write(dir.path().join("probe.py"), probe).unwrap();
    let out = run(dir.path(), &["check", "ledger.beancount"]);
    out.has("listable=['/lib']").lacks("host secret");
    for line in out
        .text
        .lines()
        .filter(|l| l.contains("reads=") || l.contains("writes=") || l.contains("net="))
    {
        assert!(
            !line.contains("'OK'"),
            "the sandbox let this through: {line}"
        );
    }
    out.has("reads=").has("writes=").has("net=");
}

// ---------------------------------------------------------------------------
// Round trip
// ---------------------------------------------------------------------------

/// A note and a document whose tags come from their own header and from a
/// `pushtag` block, with links.
const TAGGED_NOTE_AND_DOCUMENT: &str = "\
pushtag #pushed
2024-01-04 note Assets:Bank \"called the bank\" #ntag ^nlink
2024-01-04 document Assets:Bank \"statement.pdf\" #dtag ^dlink
poptag #pushed
";

/// The note's and the document's tags and links, as `query` lists them.
fn note_and_document_tags(dir: &Path) -> Out {
    run(
        dir,
        &[
            "query",
            "ledger.beancount",
            "SELECT type, tags, links FROM #entries WHERE type = 'note' OR type = 'document'",
        ],
    )
}

#[track_caller]
fn assert_tags_kept(out: &Out) {
    for want in ["ntag", "dtag", "nlink", "dlink"] {
        out.has(want);
    }
    // Both entries carry the pushed tag.
    assert_eq!(out.text.matches("pushed").count(), 2, "{}", out.text);
}

/// A plugin that hands every entry back (a WASM guest returning each as a
/// modification, a Python plugin returning its input) keeps a note's tags
/// and links, including those `pushtag` gives it, and a document's. A note
/// came back with none before #2573: neither the wire nor the Python compat
/// layer carried them.
#[test]
fn tags_and_links_survive_a_plugin_round_trip() {
    let dir = tempfile::tempdir().unwrap();
    let write = |header: &str| {
        std::fs::write(
            dir.path().join("ledger.beancount"),
            format!("{header}\n\n{BODY}\n{TAGGED_NOTE_AND_DOCUMENT}"),
        )
        .unwrap();
    };
    write("");
    assert_tags_kept(&note_and_document_tags(dir.path()));

    if let Some(guests) = guests() {
        install_wasm_plugin(dir.path(), guests);
        write("plugin \"conformance.wasm\" \"rebuild\"");
        let out = note_and_document_tags(dir.path());
        out.has("conformance: WASM plugin ran over 7 directives")
            .lacks("plugin execution failed");
        assert_tags_kept(&out);
    }

    if python_ready() {
        // It reports what it saw of the document, so the test sees it ran
        // and read the document's own path (it read the entry's source
        // file there, and wrote it back under a key the host rejected,
        // before #2573's review).
        std::fs::write(
            dir.path().join("passthrough.py"),
            "__plugins__ = ['passthrough']\n\
             def passthrough(entries, options_map):\n    \
             docs = [e.filename for e in entries if type(e).__name__ == 'Document']\n    \
             return list(entries), [ValidationError(None, f'passthrough saw {docs}', None)]\n",
        )
        .unwrap();
        write("plugin \"passthrough.py\"");
        let out = note_and_document_tags(dir.path());
        // The path resolved next to the ledger, as beancount hands it to a
        // plugin (#3482), in Python's `repr` (a backslash doubled). The
        // ledger is named relative to the working directory, which the OS
        // reports with its symlinks resolved (macOS's `/var`).
        let base = if cfg!(unix) {
            std::fs::canonicalize(dir.path()).unwrap()
        } else {
            dir.path().to_path_buf()
        };
        let seen = base.join("statement.pdf").display().to_string();
        out.has(&format!(
            "passthrough saw ['{}']",
            seen.replace('\\', "\\\\")
        ))
        .lacks("plugin execution failed");
        assert_tags_kept(&out);
    }
}

// ---------------------------------------------------------------------------
// Tolerance options and interpolation marks (#2653)
// ---------------------------------------------------------------------------

/// A ledger setting every tolerance option, with a posting booking
/// interpolates in each way beancount marks `__automatic__`: elided units,
/// a bare-currency price, a bare-currency cost, an elided posting split
/// across two currencies; one interpolated from a zero residual (pruned, as
/// beancount prunes it) and a transaction written out in full. Titled for
/// the WASM guest to report what it receives.
const INPUTS_LEDGER: &str = "\
option \"title\" \"conformance inputs\"
option \"inferred_tolerance_default\" \"USD:0.003\"
option \"inferred_tolerance_default\" \"*:0.5\"
option \"tolerance_multiplier\" \"0.6\"
option \"infer_tolerance_from_cost\" \"TRUE\"
PLUGINS
2024-01-01 open Assets:Bank
2024-01-01 open Assets:Eur
2024-01-01 open Assets:Stock
2024-01-01 open Expenses:Food
2024-01-01 open Equity:Open

2024-01-02 * \"units\"
  Expenses:Food  3.00 USD
  Assets:Bank

2024-01-03 * \"price\"
  Assets:Eur  10.00 EUR @ USD
  Assets:Bank  -12.00 USD

2024-01-04 * \"cost\"
  Assets:Stock  3 AAA {USD}
  Assets:Bank  -30.00 USD

2024-01-05 * \"split\"
  Assets:Bank  10.00 USD
  Assets:Eur  5.00 EUR
  Equity:Open

2024-01-06 * \"zero\"
  Assets:Bank  5.00 USD
  Assets:Bank  -5.00 USD
  Equity:Open

2024-01-07 * \"written\"
  Assets:Bank  1.00 USD
  Equity:Open  -1.00 USD
";

/// The postings of [`INPUTS_LEDGER`] beancount marks `__automatic__`, as
/// `narration/account`, in its order (bean-check running [`INPUTS_PY`]).
const INTERPOLATED: &str =
    "units/Assets:Bank, price/Assets:Eur, cost/Assets:Stock, split/Equity:Open, split/Equity:Open";

/// A Python plugin reporting the options and marks it reads, in beancount's
/// shapes. Under bean-check (as module `inputs`) it reports
/// [`python_inputs_report`] with [`INTERPOLATED`] word for word.
const INPUTS_PY: &str = "\
import collections
from beancount.core.data import Transaction, new_metadata
Report = collections.namedtuple('Report', 'source message entry')
__plugins__ = ['inputs']
def inputs(entries, options_map):
    tol = options_map['inferred_tolerance_default']
    defaults = ', '.join(f'{c}={tol[c]!r}' for c in sorted(tol))
    marked = ', '.join(
        f'{e.narration}/{p.account}'
        for e in entries if isinstance(e, Transaction)
        for p in e.postings if p.meta and '__automatic__' in p.meta)
    msg = (f\"conformance: Python plugin options: tolerance defaults {type(tol).__name__} [{defaults}], \"
           f\"multiplier {options_map['tolerance_multiplier']!r}, \"
           f\"deprecated multiplier {options_map['inferred_tolerance_multiplier']!r}, \"
           f\"from cost {options_map['infer_tolerance_from_cost']!r}; interpolated: {marked}\")
    return entries, [Report(new_metadata('<inputs>', 0), msg, None)]
";

/// What [`INPUTS_PY`] reports, with `interpolated` as its list. beancount's
/// `options_map` holds `inferred_tolerance_default` as a dict of Decimals,
/// and keeps the deprecated `inferred_tolerance_multiplier` at its default
/// (setting it sets its alias `tolerance_multiplier`).
fn python_inputs_report(interpolated: &str) -> String {
    format!(
        "conformance: Python plugin options: tolerance defaults dict \
         [*=Decimal('0.5'), USD=Decimal('0.003')], multiplier Decimal('0.6'), \
         deprecated multiplier Decimal('0.5'), from cost True; interpolated: {interpolated}"
    )
}

/// What the WASM guest reports for [`INPUTS_LEDGER`], with `interpolated`
/// as its list: the options as `PluginOptions` carries them, the marks as
/// `PostingData::is_interpolated` reads them.
fn wasm_inputs_report(interpolated: &str) -> String {
    format!(
        "conformance: WASM plugin options: tolerance defaults [*=0.5, USD=0.003], \
         multiplier 0.6, from cost true; interpolated: {interpolated}"
    )
}

/// `dir/ledger.beancount` = [`INPUTS_LEDGER`] with `plugins` for its
/// plugin lines.
fn write_inputs_ledger(dir: &Path, plugins: &str) {
    std::fs::write(
        dir.join("ledger.beancount"),
        INPUTS_LEDGER.replace("PLUGINS", plugins),
    )
    .unwrap();
}

/// `check`, `query` and `report` on a ledger whose plugins (the WASM guest,
/// a Python plugin) report the tolerance options and interpolation marks
/// they receive: every command gives each kind the ledger's options and
/// booking's marks (#2653). Before, the options did not reach plugins at all
/// (a WASM guest and a Python plugin had beancount's defaults, or no key)
/// and no posting was marked.
///
/// `check --plugin x.wasm` runs its plugin on the finished ledger, after the
/// loader has removed the marks: it gets the options and sees no posting
/// interpolated, asserted here so a change to either is seen.
#[test]
fn plugin_inputs_carry_tolerance_options_and_interpolation_marks() {
    if let Some(guests) = guests() {
        let dir = tempfile::tempdir().unwrap();
        install_wasm_plugin(dir.path(), guests);
        write_inputs_ledger(dir.path(), "plugin \"conformance.wasm\"");
        for (cmd, out) in all_commands(dir.path()) {
            out.has(&wasm_inputs_report(INTERPOLATED))
                .lacks("plugin execution failed");
            assert_eq!(
                reported_list(&out, "conformance: WASM plugin options:"),
                INTERPOLATED,
                "{cmd}"
            );
        }
        write_inputs_ledger(dir.path(), "");
        let out = run(
            dir.path(),
            &["check", "--plugin", "conformance.wasm", "ledger.beancount"],
        );
        out.has(&wasm_inputs_report(""));
        // `has` matches a prefix, so compare the list itself: empty.
        assert_eq!(
            reported_list(&out, "conformance: WASM plugin options:"),
            "",
            "{}",
            out.text
        );
    }

    if python_ready() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("inputs.py"), INPUTS_PY).unwrap();
        write_inputs_ledger(dir.path(), "plugin \"inputs.py\"");
        for (cmd, out) in all_commands(dir.path()) {
            out.has(&python_inputs_report(INTERPOLATED));
            assert_eq!(
                reported_list(&out, "conformance: Python plugin options:"),
                INTERPOLATED,
                "{cmd}"
            );
        }
        write_inputs_ledger(dir.path(), "plugin \"python:./inputs.py\"");
        run(dir.path(), &["check", "ledger.beancount"]).has(&python_inputs_report(INTERPOLATED));
    }
}

/// The marks exist only while plugins run: a ledger whose plugins ran
/// prints no `__automatic__` key afterwards, whichever plugin kind ran, and
/// neither does a mark a plugin set itself (`split_expenses` marks the
/// postings it adds) (#2653).
#[test]
fn interpolation_marks_are_gone_after_the_plugins_ran() {
    let print = |dir: &Path| {
        run(
            dir,
            &["query", "ledger.beancount", "PRINT FROM year = 2024"],
        )
    };
    let dir = tempfile::tempdir().unwrap();
    write_inputs_ledger(dir.path(), "plugin \"beancount.plugins.sellgains\"");
    print(dir.path()).has("Equity:Open").lacks("__automatic__");

    std::fs::write(
        dir.path().join("ledger.beancount"),
        "plugin \"split_expenses\" \"Martin Caroline\"\n\
         2024-01-01 open Assets:Cash\n\
         2024-01-01 open Expenses:Food\n\
         2024-01-01 open Expenses:Food:Martin\n\
         2024-01-01 open Expenses:Food:Caroline\n\
         2024-01-02 * \"dinner\"\n  Expenses:Food  10.00 USD\n  Assets:Cash\n",
    )
    .unwrap();
    print(dir.path())
        .has("Expenses:Food:Caroline")
        .lacks("__automatic__");

    if let Some(guests) = guests() {
        install_wasm_plugin(dir.path(), guests);
        write_inputs_ledger(dir.path(), "plugin \"conformance.wasm\" \"rebuild\"");
        print(dir.path())
            .has(&wasm_inputs_report(INTERPOLATED))
            .lacks("__automatic__");
    }
    if python_ready() {
        std::fs::write(dir.path().join("inputs.py"), INPUTS_PY).unwrap();
        write_inputs_ledger(dir.path(), "plugin \"inputs.py\"");
        print(dir.path())
            .has(&python_inputs_report(INTERPOLATED))
            .lacks("__automatic__");
    }
}

// ---------------------------------------------------------------------------
// Errors carry message and location
// ---------------------------------------------------------------------------

/// beancount plugins report errors as namedtuples of their own
/// (`source message entry`); rledger shows the message at the entry's
/// location, as bean-check does (`file:line: message`).
#[test]
fn python_plugin_errors_are_located() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"flag.py\"");
    std::fs::write(
        dir.path().join("flag.py"),
        "import collections\n\
         from beancount.core import data\n\
         FlagError = collections.namedtuple('FlagError', 'source message entry')\n\
         __plugins__ = ['flag']\n\
         def flag(entries, options_map):\n    \
             return entries, [FlagError(e.meta, f'flagged: {e.narration}', e)\n                     \
                              for e in data.filter_txns(entries)]\n",
    )
    .unwrap();
    run(dir.path(), &["check", "ledger.beancount"])
        .has(&format!(
            "ledger.beancount:{SNACK_LINE}:1: error[PLUGIN]: flagged: Snack"
        ))
        .lacks("FlagError(");

    // An exception names the plugin, the function and the exception.
    let dir = ledger("plugin \"boom.py\"");
    std::fs::write(
        dir.path().join("boom.py"),
        "__plugins__ = ['explode']\ndef explode(entries, options_map):\n    raise ValueError('kaboom')\n",
    )
    .unwrap();
    run(dir.path(), &["check", "ledger.beancount"])
        .has("Error applying plugin \"boom.py\" (explode): ValueError: kaboom");
}

/// The `check --format json` diagnostic whose message contains `needle`:
/// its file name (the path's last component) and line.
#[track_caller]
fn json_diagnostic_at(dir: &Path, args: &[&str], needle: &str) -> (String, u64) {
    let output = Command::new(bin())
        .args(args)
        .current_dir(dir)
        .env("RLEDGER_CONFIG_DIR", dir)
        .env("PROGRAMDATA", dir)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let json: serde_json::Value =
        serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("not JSON ({e}):\n{stdout}"));
    let found = json["diagnostics"]
        .as_array()
        .into_iter()
        .flatten()
        .find(|d| d["message"].as_str().is_some_and(|m| m.contains(needle)))
        .unwrap_or_else(|| panic!("no diagnostic with {needle:?} in:\n{stdout}"));
    let file = found["file"].as_str().unwrap_or_default();
    let name = file.rsplit(['/', '\\']).next().unwrap_or(file).to_string();
    (name, found["line"].as_u64().unwrap_or_default())
}

/// A plugin that cannot be found, loaded or run is reported at the `plugin`
/// directive that declared it, as beancount's `plugin` line is where the
/// user fixes it; they printed as `<unknown>:` (#3624). Asserted on
/// `--format json`'s file and line, so the check does not depend on how the
/// text snippet wraps the message. Each declaration is on a second line:
/// JSON gives an unlocated diagnostic the main file's line 1. A declaration
/// in an included file is located there.
#[test]
fn plugin_load_and_run_errors_are_located_at_the_declaration() {
    let traps = wat::parse_str(
        r#"(module
        (memory (export "memory") 1)
        (func (export "alloc") (param i32) (result i32) i32.const 0)
        (func (export "__rustledger_abi_version") (result i32) i32.const 4)
        (func (export "process") (param i32 i32) (result i64) unreachable))"#,
    )
    .expect("WAT parses");
    let check = ["check", "--format", "json", "ledger.beancount"];
    let cases: [(&str, &str); 4] = [
        // Resolution: no such plugin (E8001), a Python module name (E8004).
        ("no_such_plugin", "Plugin not found: \"no_such_plugin\""),
        (
            "python:my_company.plugins.tagger",
            "is not supported by module name",
        ),
        // Load: not a WebAssembly module.
        ("garbage.wasm", "WASM plugin"),
        // Run: the guest traps.
        ("traps.wasm", "execution failed"),
    ];
    for (name, needle) in cases {
        let dir = ledger(&format!("; plugins\nplugin \"{name}\""));
        std::fs::write(dir.path().join("garbage.wasm"), "not wasm").unwrap();
        std::fs::write(dir.path().join("traps.wasm"), &traps).unwrap();
        assert_eq!(
            json_diagnostic_at(dir.path(), &check, needle),
            ("ledger.beancount".to_string(), 2),
            "{name}"
        );
        // Declared in an included file, on its second line.
        std::fs::write(
            dir.path().join("plugins.beancount"),
            format!("; plugins\nplugin \"{name}\"\n"),
        )
        .unwrap();
        std::fs::write(
            dir.path().join("ledger.beancount"),
            format!("include \"plugins.beancount\"\n\n{BODY}"),
        )
        .unwrap();
        assert_eq!(
            json_diagnostic_at(dir.path(), &check, needle),
            ("plugins.beancount".to_string(), 2),
            "{name}, included"
        );
    }
    if !python_ready() {
        return;
    }
    let dir = ledger("; plugins\nplugin \"boom.py\"");
    std::fs::write(
        dir.path().join("boom.py"),
        "__plugins__ = ['explode']\ndef explode(entries, options_map):\n    raise ValueError('kaboom')\n",
    )
    .unwrap();
    assert_eq!(
        json_diagnostic_at(dir.path(), &check, "ValueError: kaboom"),
        ("ledger.beancount".to_string(), 2)
    );
}

/// Entries a Python plugin returns keep their source location, so a later
/// diagnostic (here a failing balance assertion, and the next plugin's
/// error) still points at its line, even after the plugin rebuilt them
/// (`tag_plugin` replaces each food transaction).
#[test]
fn python_plugin_output_keeps_source_locations() {
    if !python_ready() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    install_python_fixtures(dir.path());
    let text = format!(
        "plugin \"tag_plugin.py\"\nplugin \"error_plugin.py\"\n\n{BODY}\n\
         2024-01-04 balance Assets:Bank  999 USD\n"
    );
    std::fs::write(dir.path().join("ledger.beancount"), &text).unwrap();
    let balance_line = text.lines().count();
    run(dir.path(), &["check", "ledger.beancount"])
        .has(&format!(
            "ledger.beancount:{}:1: error[PLUGIN]: Transaction on 2024-01-03 has no payee",
            SNACK_LINE + 1
        ))
        .has(&format!("ledger.beancount:{balance_line}:1]"));
}

/// A plugin's metadata reaches Python, and comes back with the plugin's
/// additions, typed (#2500 review: the compat layer read a key the wire
/// never has, so plugins saw no metadata and every round trip dropped it).
#[test]
fn python_plugin_metadata_round_trip() {
    if !python_ready() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("meta.py"),
        "from decimal import Decimal\n\
         __plugins__ = ['stamp']\n\
         def stamp(entries, options_map):\n    \
             out = []\n    \
             for e in entries:\n        \
                 if isinstance(e, Transaction):\n            \
                     meta = dict(e.meta)\n            \
                     meta['seen_invoice'] = e.meta.get('invoice', 'none') + '/' + e.postings[0].meta.get('pm', 'none')\n            \
                     meta['score'] = Decimal('1.50')\n            \
                     e = e._replace(meta=meta)\n        \
                 out.append(e)\n    \
             return out, []\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("ledger.beancount"),
        "plugin \"meta.py\"\n\
         2024-01-01 open Assets:Bank USD\n\
         2024-01-01 open Expenses:Food USD\n\
         2024-01-02 * \"Shop\" \"Lunch\"\n  \
           invoice: \"INV-1\"\n  \
           Assets:Bank  -10 USD\n    \
             pm: \"p1\"\n  \
           Expenses:Food\n",
    )
    .unwrap();
    run(
        dir.path(),
        &[
            "query",
            "ledger.beancount",
            "SELECT entry_meta('invoice'), entry_meta('seen_invoice'), entry_meta('score') + 1, meta('pm')",
        ],
    )
    .has("INV-1")
    .has("INV-1/p1")
    .has("2.50")
    .has("p1");
}

/// A plugin cannot use its output to exhaust host memory: stdout is
/// capped, and a plugin past the cap is stopped with a message saying so.
#[test]
fn python_plugin_output_is_capped() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"flood.py\"");
    std::fs::write(
        dir.path().join("flood.py"),
        "import os\n\
         __plugins__ = ['flood']\n\
         def flood(entries, options_map):\n    \
             chunk = b'x' * (1 << 20)\n    \
             for _ in range(80):\n        \
                 os.write(1, chunk)\n    \
             return entries, []\n",
    )
    .unwrap();
    run(dir.path(), &["check", "ledger.beancount"])
        .failed_cleanly()
        .has("the plugin's output exceeded its");
}

// ---------------------------------------------------------------------------
// Limits: a host-set memory cap (#2500 second review)
// ---------------------------------------------------------------------------

/// Run `f` with a 1024 MiB cap set by the flag, then by the config file.
fn both_memory_sources(dir: &Path, f: impl Fn(&[&str]) -> Out) {
    f(&["--plugin-max-memory-mb", "1024"]);
    std::fs::write(dir.join("config.toml"), "[plugins]\nmax_memory_mb = 1024\n").unwrap();
    f(&[]);
    std::fs::remove_file(dir.join("config.toml")).unwrap();
}

/// A plugin that needs more than the default 256 MiB runs once the host
/// raises the cap, by flag or config, for each sandboxed kind.
#[test]
fn wasm_plugin_memory_cap_is_host_configurable() {
    let Some(guests) = guests() else { return };
    let dir = ledger("plugin \"conformance.wasm\" \"alloc\"");
    install_wasm_plugin(dir.path(), guests);
    both_memory_sources(dir.path(), |flags| {
        let mut args = flags.to_vec();
        args.extend(["check", "ledger.beancount"]);
        let out = run(dir.path(), &args);
        out.has("conformance: WASM plugin ran over 5 directives")
            .lacks("ran out");
        out
    });
}

#[test]
fn python_plugin_memory_cap_is_host_configurable() {
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"hog.py\"");
    std::fs::write(
        dir.path().join("hog.py"),
        "__plugins__ = ['hog']\n\
         def hog(entries, options_map):\n    \
             held = bytearray(300 << 20)\n    \
             return entries, [ValidationError(None, f'held {len(held) >> 20} MiB', None)]\n",
    )
    .unwrap();
    both_memory_sources(dir.path(), |flags| {
        let mut args = flags.to_vec();
        args.extend(["check", "ledger.beancount"]);
        let out = run(dir.path(), &args);
        out.has("held 300 MiB").lacks("MemoryError");
        out
    });
}

#[test]
fn wasm_importer_memory_cap_is_host_configurable() {
    let Some(guests) = guests() else { return };
    let dir = tempfile::tempdir().unwrap();
    both_memory_sources(dir.path(), |flags| {
        let out = extract(dir.path(), guests, "alloc", flags);
        out.has("2024-01-15 * \"conformance import\"")
            .lacks("ran out");
        out
    });
}

/// Out-of-range caps are refused, from the flag and from the config file.
#[test]
fn memory_cap_range_is_checked() {
    let dir = ledger("");
    for mb in ["0", "4097"] {
        let out = run(
            dir.path(),
            &["--plugin-max-memory-mb", mb, "check", "ledger.beancount"],
        );
        assert_eq!(out.code, Some(2), "{}", out.text);
        std::fs::write(
            dir.path().join("config.toml"),
            format!("[plugins]\nmax_memory_mb = {mb}\n"),
        )
        .unwrap();
        run(dir.path(), &["check", "ledger.beancount"])
            .has("max_memory_mb must be between 1 and 4096");
    }
}

// ---------------------------------------------------------------------------
// Limits: a hostile Python plugin (#2500 second review)
// ---------------------------------------------------------------------------

/// A temp dir with `ledger.beancount` running `name.py` = `source`.
fn python_plugin(name: &str, source: &str) -> tempfile::TempDir {
    let dir = ledger(&format!("plugin \"{name}.py\""));
    std::fs::write(dir.path().join(format!("{name}.py")), source).unwrap();
    dir
}

/// Waiting burns no fuel, so before the wall-clock deadline a plugin that
/// slept hung the host for as long as it liked.
#[test]
fn python_plugin_sleep_is_stopped_by_the_budget() {
    if !python_ready() {
        return;
    }
    let dir = python_plugin(
        "nap",
        "import time\n__plugins__ = ['nap']\ndef nap(entries, options_map):\n    \
         time.sleep(90)\n    return entries, []\n",
    );
    let start = std::time::Instant::now();
    run(
        dir.path(),
        &["--plugin-max-time-secs", "2", "check", "ledger.beancount"],
    )
    .failed_cleanly()
    .has(&budget(2))
    .has("time spent waiting or sleeping counts");
    assert!(
        start.elapsed() < std::time::Duration::from_secs(60),
        "took {:?}",
        start.elapsed()
    );
}

/// A runaway recursion is contained: it ends in the guest (out of stack
/// or memory, whichever comes first) and rledger reports it. Before, the
/// guest ran on the host thread's stack, smaller than the guest's, and
/// the host aborted with a stack overflow (SIGABRT, no diagnostics).
#[test]
fn python_plugin_deep_recursion_is_contained() {
    if !python_ready() {
        return;
    }
    let dir = python_plugin(
        "deep",
        "import sys\nsys.setrecursionlimit(10**8)\n__plugins__ = ['deep']\n\
         def down(n):\n    return down(n + 1) + 1\n\
         def deep(entries, options_map):\n    down(0)\n    return entries, []\n",
    );
    let out = run(dir.path(), &["check", "ledger.beancount"]);
    out.failed_cleanly();
    assert!(
        out.count("the plugin recursed past the sandbox's call stack") > 0
            || out.count(OUT_OF_MEMORY) > 0,
        "{}",
        out.text
    );
}

/// Each open file is a host descriptor; a plugin that opens without
/// closing is stopped before it exhausts the host's (it reached the
/// 1024 `ulimit -n` before).
#[test]
fn python_plugin_open_files_are_capped() {
    if !python_ready() {
        return;
    }
    let dir = python_plugin(
        "hoard",
        "__plugins__ = ['hoard']\ndef hoard(entries, options_map):\n    \
         held = []\n    while True:\n        held.append(open('/lib/os.py', 'rb'))\n",
    );
    run(dir.path(), &["check", "ledger.beancount"])
        .failed_cleanly()
        .has("the plugin held more than 256 open files and pending polls at once");
}

/// What a plugin writes to its result stream itself is checked, not
/// trusted: output cut short, bytes that are not UTF-8, and an entry that
/// is not valid are each reported, and the load goes on (an invalid
/// entry used to abort it with `processing pipeline failed`, exit 2).
#[test]
fn python_plugin_crafted_output_is_rejected() {
    if !python_ready() {
        return;
    }
    let forge = |payload: &str| {
        format!(
            "import os\n__plugins__ = ['forge']\ndef forge(entries, options_map):\n    \
             os.write(1, {payload})\n    os._exit(0)\n"
        )
    };
    let entry =
        r#"{"date": "2024-01-01", "type": "close", "account": "Assets:Bank", "metadata": []}"#;
    let cut_short = format!("b'{{\"insert\": {entry}}}\\n'");
    run(
        python_plugin("forge", &forge(&cut_short)).path(),
        &["check", "ledger.beancount"],
    )
    .failed_cleanly()
    .has("the plugin's output ends before its result");
    run(
        python_plugin(
            "forge",
            &forge(r#"b'\xff\xfe\n{"ran": true, "errors": []}\n'"#),
        )
        .path(),
        &["check", "ledger.beancount"],
    )
    .failed_cleanly()
    .has("plugin output is not UTF-8");
    let bad_date = format!(
        "b'{{\"insert\": {}}}\\n{{\"ran\": true, \"errors\": []}}\\n'",
        entry.replace("2024-01-01", "9999-99-99")
    );
    run(python_plugin("forge", &forge(&bad_date)).path(), &["check", "ledger.beancount"])
        .failed_cleanly()
        .has("plugin returned an entry that is not valid (invalid date format: 9999-99-99); its changes were discarded")
        .lacks("processing pipeline failed");
}

/// Native `leafonly` counts an account as a parent when a child is only
/// opened, as bean-check does (`Assets:Bank:Sub` is never posted to).
#[test]
fn native_leafonly_counts_opened_children() {
    let dir = ledger("plugin \"leafonly\"");
    run(dir.path(), &["check", "ledger.beancount"])
        .has("ledger.beancount:3:1: error[PLUGIN]: Non-leaf account 'Assets:Bank' has postings on it")
        .lacks("Python");
}

// ---------------------------------------------------------------------------
// Plugin text is escaped (#2500 third review)
// ---------------------------------------------------------------------------

/// `ESC [2J` (clear screen) and an OSC title sequence, as escaped.
const ANSI_ESCAPED: &str = "\\u{1b}[2J\\u{1b}]0;pwned\\u{7}";

#[track_caller]
fn no_raw_controls(out: &Out) {
    assert!(
        !out.text.contains('\u{1b}') && !out.text.contains('\u{7}'),
        "a raw control character reached the output:\n{:?}",
        out.text
    );
}

/// What a plugin or importer says reaches the user's terminal; its control
/// characters are escaped, in every place one can put them: a Python
/// plugin's message, claimed file, exception and prints, a WASM plugin's
/// message (as a directive and through `check --plugin`), and a WASM
/// importer's warning.
#[test]
fn plugin_text_control_characters_are_escaped() {
    if python_ready() {
        let dir = python_plugin(
            "loud",
            "import sys\n__plugins__ = ['loud']\n\
             def loud(entries, options_map):\n    \
                 print('\\x1b[2J\\x1b]0;pwned\\x07 printed')\n    \
                 return entries, [ValidationError({'filename': 'f\\x1b[2J\\x1b]0;pwned\\x07', 'lineno': 3},\n                     \
                 'said \\x1b[2J\\x1b]0;pwned\\x07', None)]\n",
        );
        let out = run(dir.path(), &["check", "ledger.beancount"]);
        out.has(&format!("said {ANSI_ESCAPED}"))
            .has(&format!("f{ANSI_ESCAPED}:3"))
            .has(&format!("{ANSI_ESCAPED} printed"));
        no_raw_controls(&out);
        let dir = python_plugin(
            "raise",
            "__plugins__ = ['raise']\nraise ValueError('\\x1b[2J\\x1b]0;pwned\\x07')\n",
        );
        let out = run(dir.path(), &["check", "ledger.beancount"]);
        out.has(ANSI_ESCAPED);
        no_raw_controls(&out);
    }
    let Some(guests) = guests() else { return };
    let dir = ledger("plugin \"conformance.wasm\" \"ansi\"");
    install_wasm_plugin(dir.path(), guests);
    let out = run(dir.path(), &["check", "ledger.beancount"]);
    out.has(&format!("ran over 5 directives {ANSI_ESCAPED}"));
    no_raw_controls(&out);
    let dir = tempfile::tempdir().unwrap();
    let out = extract(dir.path(), guests, "ansi", &[]);
    out.has(&format!("conformance: WASM importer ran {ANSI_ESCAPED}"));
    no_raw_controls(&out);
}

// ---------------------------------------------------------------------------
// Lifecycle (#2500 third review)
// ---------------------------------------------------------------------------

/// Python plugins back to back, two of them stopped at the deadline
/// mid-sleep: each is reported, the next one still runs, the process ends
/// promptly (no guest thread or runtime outlives its call), and nothing
/// is left in the temp directory.
///
/// The budget is wall-clock and applies to every plugin, so it has to be
/// long enough for `error_plugin.py` to finish on a loaded machine
/// (#2879): with a 2-second budget it timed out too at a load average of
/// about 40, and with 64 CPU hogs on 16 cores (load 75 to 100) a
/// 6-second budget still timed it out once in three, so 15 seconds
/// leaves about twice the worst seen. The naps sleep far past any budget,
/// so they still time out, and ending in less than one nap's sleep still
/// shows nothing waited for one.
#[test]
fn python_plugins_back_to_back_after_a_timeout() {
    const LOADED_BUDGET_SECS: u64 = 15;
    const NAP_SECS: u64 = 600;
    // The two naps' budgets, plus a minute for a loaded machine to start
    // rledger and run `error_plugin.py`: well short of one nap's sleep.
    const BOUND_SECS: u64 = 2 * LOADED_BUDGET_SECS + 60;
    const _: () = assert!(BOUND_SECS < NAP_SECS);
    if !python_ready() {
        return;
    }
    let dir = ledger("plugin \"nap.py\"\nplugin \"nap.py\"\nplugin \"error_plugin.py\"");
    install_python_fixtures(dir.path());
    std::fs::write(
        dir.path().join("nap.py"),
        format!(
            "import time\n__plugins__ = ['nap']\ndef nap(entries, options_map):\n    \
             time.sleep({NAP_SECS})\n    return entries, []\n"
        ),
    )
    .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let start = std::time::Instant::now();
    let out = run_env(
        dir.path(),
        &[
            "--plugin-max-time-secs",
            &LOADED_BUDGET_SECS.to_string(),
            "check",
            "ledger.beancount",
        ],
        &[("TMPDIR", tmp.path())],
    );
    out.failed_cleanly()
        .has("Transaction on 2024-01-03 has no payee");
    assert_eq!(out.count(&budget(LOADED_BUDGET_SECS)), 2, "{}", out.text);
    assert!(
        start.elapsed() < std::time::Duration::from_secs(BOUND_SECS),
        "took {:?}",
        start.elapsed()
    );
    let left: Vec<_> = std::fs::read_dir(tmp.path()).unwrap().collect();
    assert!(left.is_empty(), "temp files left behind: {left:?}");
}

/// The entries arrive on the guest's stdin, but a plugin reading
/// `sys.stdin` (an `input()` left in, say) gets end of file, as before
/// #2551, and does not take the entries from the plugin runner.
#[test]
fn python_plugin_stdin_reads_nothing() {
    if !python_ready() {
        return;
    }
    let dir = python_plugin(
        "reader",
        "import sys\nTAKEN = sys.stdin.read()\n__plugins__ = ['reader']\n\
         def reader(entries, options_map):\n    \
         return entries, [ValidationError(None, f'took {len(TAKEN)} saw {len(entries)}', None)]\n",
    );
    run(dir.path(), &["check", "ledger.beancount"]).has("took 0 saw 5");
}

/// A Python plugin's inputs (the ledger's entries) reach it from memory,
/// so a Ctrl-C leaves nothing on disk, whenever it comes. Before #2551
/// they sat in a temp directory, which rledger, killed by the signal, left
/// behind.
///
/// Ctrl-C comes twice: as soon as the guest's thread exists (the runtime
/// still starting the interpreter), and once the plugin itself is asleep.
/// The plugin says it is by holding `/lib/this.py` open just before its
/// sleep: the sandbox lets it write nowhere, but a file it opens is a host
/// descriptor, seen in `/proc/<pid>/fd`, and nothing else opens that
/// module. The fixed 2-second wait this replaces said nothing about where
/// the plugin was.
///
/// Linux only: the guest's thread (`rledger-python-plugin`, its name cut
/// to 15 bytes in `/proc`) and the descriptor are read from `/proc`.
#[cfg(target_os = "linux")]
#[test]
fn python_plugin_leaves_nothing_on_disk_after_sigint() {
    if !python_ready() {
        return;
    }
    let dir = python_plugin(
        "slow",
        "import time\n__plugins__ = ['slow']\ndef slow(entries, options_map):\n    \
         held = open('/lib/this.py', 'rb')\n    time.sleep(60)\n    return entries, []\n",
    );
    sigint_leaves_nothing(dir.path(), "the guest thread started", guest_thread_running);
    sigint_leaves_nothing(dir.path(), "the plugin was asleep", |pid| {
        guest_thread_running(pid) && holds_open(pid, Path::new("lib/this.py"))
    });
}

/// Whether process `pid` has its Python guest thread.
#[cfg(target_os = "linux")]
fn guest_thread_running(pid: u32) -> bool {
    std::fs::read_dir(format!("/proc/{pid}/task"))
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .any(|task| {
            std::fs::read_to_string(task.path().join("comm"))
                .is_ok_and(|name| name.starts_with("rledger-python"))
        })
}

/// Whether process `pid` holds open a file whose path ends in `tail`.
#[cfg(target_os = "linux")]
fn holds_open(pid: u32, tail: &Path) -> bool {
    std::fs::read_dir(format!("/proc/{pid}/fd"))
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .any(|fd| std::fs::read_link(fd.path()).is_ok_and(|target| target.ends_with(tail)))
}

/// Run `rledger check` on `dir`'s ledger with a fresh `$TMPDIR`, send it
/// SIGINT as soon as `reached` holds for its pid, and assert that the
/// signal killed it and `$TMPDIR` is empty.
#[cfg(target_os = "linux")]
fn sigint_leaves_nothing(dir: &Path, moment: &str, reached: impl Fn(u32) -> bool) {
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    let tmp = tempfile::tempdir().unwrap();
    let mut command = Command::new(bin());
    command
        .args(["check", "ledger.beancount"])
        .current_dir(dir)
        .env("RLEDGER_CONFIG_DIR", dir)
        .env("PROGRAMDATA", dir)
        .env("TMPDIR", tmp.path())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    // A Ctrl-C at a terminal finds SIGINT at its default action. A test
    // run started in the background (`nohup cargo test &`, or `&` in any
    // shell without job control) has SIGINT ignored, and rledger would
    // inherit that: the signal would do nothing, and rledger would run
    // on to the time budget and exit 1. So reset it in the child.
    #[allow(unsafe_code)]
    // SAFETY: the closure runs between fork and exec, where only
    // async-signal-safe functions may be called. `signal` is one (POSIX),
    // and the closure allocates nothing and touches no shared state.
    unsafe {
        command.pre_exec(|| {
            if libc::signal(libc::SIGINT, libc::SIG_DFL) == libc::SIG_ERR {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut child = command.spawn().unwrap();
    // The child stays unreaped until `wait` below, so no other process
    // can take its pid meanwhile.
    let pid = child.id();
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(60);
    while !reached(pid) {
        if let Some(status) = child.try_wait().unwrap() {
            panic!("rledger ended before {moment}: {status:?}");
        }
        assert!(
            std::time::Instant::now() < deadline,
            "a minute passed and still not {moment}"
        );
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let sent = Command::new("kill")
        .args(["-INT", &pid.to_string()])
        .status()
        .unwrap();
    assert!(sent.success());
    let status = child.wait().unwrap();
    assert_eq!(
        status.signal(),
        Some(2),
        "rledger, sent SIGINT once {moment}, was not stopped by it: {status:?}"
    );
    let left: Vec<_> = std::fs::read_dir(tmp.path())
        .unwrap()
        .filter_map(Result::ok)
        .map(|e| e.path())
        .collect();
    assert!(
        left.is_empty(),
        "left in $TMPDIR after Ctrl-C once {moment}: {left:?}"
    );
}

/// A module's own text in a load error (here its import names) is escaped
/// on every path that reports one: `check --plugin`, a `plugin`
/// directive, `extract --wasm-importer` and an importer directory scan.
#[test]
fn wasm_module_text_in_load_errors_is_escaped() {
    let wat = r#"(module
        (import "m\1b[2J\1b]0;pwned\07" "f" (func))
        (memory (export "memory") 1)
        (func (export "alloc") (param i32) (result i32) i32.const 0)
        (func (export "__rustledger_abi_version") (result i32) i32.const 4)
        (func (export "process") (param i32 i32) (result i64) i64.const 0)
        (func (export "identify") (param i32 i32) (result i64) i64.const 0)
        (func (export "extract") (param i32 i32) (result i64) i64.const 0)
        (func (export "extract_enriched") (param i32 i32) (result i64) i64.const 0)
        (func (export "metadata") (result i64) i64.const 0))"#;
    let dir = ledger("plugin \"evil.wasm\"");
    let bytes = wat::parse_str(wat).expect("WAT parses");
    std::fs::write(dir.path().join("evil.wasm"), &bytes).unwrap();
    std::fs::create_dir(dir.path().join("importers")).unwrap();
    std::fs::write(dir.path().join("importers/evil.wasm"), &bytes).unwrap();
    std::fs::write(dir.path().join("plain.beancount"), BODY).unwrap();
    std::fs::write(dir.path().join("statement.conformance"), "x").unwrap();
    let cases: [&[&str]; 4] = [
        &["check", "--plugin", "evil.wasm", "plain.beancount"],
        &["check", "ledger.beancount"],
        &[
            "extract",
            "--wasm-importer",
            "evil.wasm",
            "--account",
            "Assets:Bank",
            "statement.conformance",
        ],
        &[
            "extract",
            "--wasm-importer-dir",
            "importers",
            "--account",
            "Assets:Bank",
            "statement.conformance",
        ],
    ];
    for args in cases {
        let out = run(dir.path(), args);
        out.has("forbidden import")
            .has("m\\u{1b}[2J\\u{1b}]0;pwned\\u{7}");
        no_raw_controls(&out);
    }
}

/// The two importer errors that quote a module's own text after load: a
/// runtime trap (its backtrace names the function, from the module's
/// `name` section) and a decode error (serde quotes an unknown variant
/// with `Display`). Both are escaped.
#[test]
fn wasm_importer_trap_and_decode_text_is_escaped() {
    // `metadata` traps; its name in the `name` section carries controls.
    let trap = r#"(module
        (memory (export "memory") 1)
        (func (export "alloc") (param i32) (result i32) i32.const 1024)
        (func (export "__rustledger_abi_version") (result i32) i32.const 4)
        (func (export "identify") (param i32 i32) (result i64) i64.const 0)
        (func (export "extract") (param i32 i32) (result i64) i64.const 0)
        (func (export "extract_enriched") (param i32 i32) (result i64) i64.const 0)
        (func $"\1b[2J\1b]0;pwned\07" (export "metadata") (result i64) unreachable))"#;
    // `extract` returns a directive whose `type` is an unknown variant
    // carrying controls (hand-built MessagePack).
    let decode = r#"(module
  (memory (export "memory") 1)
  (data (i32.const 16) "\82\a4\6e\61\6d\65\a4\65\76\69\6c\ab\64\65\73\63\72\69\70\74\69\6f\6e\a1\64")
  (data (i32.const 256) "\81\a7\6d\61\74\63\68\65\73\c3")
  (data (i32.const 512) "\83\aa\64\69\72\65\63\74\69\76\65\73\91\82\a4\64\61\74\65\aa\32\30\32\34\2d\30\31\2d\30\31\a4\74\79\70\65\ae\1b\5b\32\4a\1b\5d\30\3b\70\77\6e\65\64\07\a8\77\61\72\6e\69\6e\67\73\90\a6\65\72\72\6f\72\73\90")
  (func (export "alloc") (param i32) (result i32) i32.const 4096)
  (func (export "__rustledger_abi_version") (result i32) i32.const 4)
  (func (export "identify") (param i32 i32) (result i64) i64.const 1099511627786)
  (func (export "extract") (param i32 i32) (result i64) i64.const 2199023255620)
  (func (export "extract_enriched") (param i32 i32) (result i64) i64.const 2199023255620)
  (func (export "metadata") (result i64) i64.const 68719476761))"#;
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("statement.conformance"), "x").unwrap();
    for (name, wat, says) in [
        ("trap.wasm", trap, "WASM importer runtime error"),
        ("decode.wasm", decode, "unknown variant"),
    ] {
        std::fs::write(
            dir.path().join(name),
            wat::parse_str(wat).expect("WAT parses"),
        )
        .unwrap();
        let out = run(
            dir.path(),
            &[
                "extract",
                "--wasm-importer",
                name,
                "--account",
                "Assets:Bank",
                "statement.conformance",
            ],
        );
        out.has(says).has("\\u{1b}[2J\\u{1b}]0;pwned\\u{7}");
        no_raw_controls(&out);
    }
}

/// An invalid entry's value quoted in the "not valid" error (here a date
/// carrying controls) is escaped.
#[test]
fn invalid_plugin_entry_value_is_escaped() {
    if !python_ready() {
        return;
    }
    let dir = python_plugin(
        "forge",
        "import os\n__plugins__ = ['forge']\ndef forge(entries, options_map):\n    \
         os.write(1, b'{\"insert\": {\"date\": \"\\\\u001b[2J\", \"type\": \"close\", \
         \"account\": \"Assets:Bank\", \"metadata\": []}}\\n{\"ran\": true, \"errors\": []}\\n')\n    \
         os._exit(0)\n",
    );
    let out = run(dir.path(), &["check", "ledger.beancount"]);
    out.failed_cleanly()
        .has("plugin returned an entry that is not valid")
        .has("\\u{1b}[2J");
    no_raw_controls(&out);
}
