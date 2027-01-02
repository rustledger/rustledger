//! End-to-end coverage for Python plugins run through the CPython-on-WASI
//! runtime (#2500): `rledger check` / `rledger query` on a ledger whose
//! `plugin "x.py"` directive names a real plugin file.
//!
//! Before #2500 no test ran a Python plugin through `PythonRuntime`; the
//! other Python tests run the compat layer under the host's `python3`. So
//! plugins could not run at all on main (a fuel budget too small for
//! `CPython` to start, and entry points looked up by the literal name
//! `plugin` instead of `__plugins__`) while CI stayed green.
//!
//! These tests need the `CPython` WASI runtime, which `rledger` downloads
//! and caches on first use (`python/download.rs`). Where it cannot be
//! fetched (the offline nix build sandbox) they skip with
//! `common::PYTHON_WASI_SKIP_MARKER`; the `python-gated-cargo-tests` CI job sets
//! `RLEDGER_REQUIRE_PYTHON_WASI=1`, which turns the skip into a failure,
//! and greps its log for the marker as well, so they cannot skip there.
#![cfg(feature = "python-plugin-wasm")]

mod common;

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

const PASSTHROUGH: &str = "__plugins__ = ['passthrough']\n\
    def passthrough(entries, options_map):\n    return entries, []\n";

/// How long one `rledger` run may take before [`run`] kills it and fails
/// the test. A working build ends every run here well within it (the
/// longest is bounded by the default 30-second plugin budget), so it fires
/// only when a budget is broken and a plugin that never returns would
/// otherwise hang the test.
const WATCHDOG: Duration = Duration::from_secs(120);

struct Run {
    out: String,
    /// What it printed on stdout alone (a `--format json` document).
    stdout: String,
    success: bool,
    status: ExitStatus,
}

impl Run {
    /// The exit status and everything the run printed, for an assertion
    /// message.
    fn report(&self) -> String {
        format!("{}\n{}", self.status, self.out)
    }
}

/// Run `rledger <args>` in `dir`, with `dir` as the only config source.
///
/// A run still going after [`WATCHDOG`] is killed, and the test fails with
/// what it had printed.
fn run(bin: &Path, dir: &Path, args: &[&str]) -> Run {
    // Each pipe drains on a thread of its own, so a run that prints a lot
    // cannot block on a full pipe while this thread waits for it to exit.
    fn drain(mut pipe: impl Read + Send + 'static) -> std::thread::JoinHandle<Vec<u8>> {
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            pipe.read_to_end(&mut bytes).expect("read rledger output");
            bytes
        })
    }
    let mut child = Command::new(bin)
        .args(args)
        .current_dir(dir)
        .env("RLEDGER_CONFIG_DIR", dir)
        .env("PROGRAMDATA", dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run rledger");
    let stdout = drain(child.stdout.take().expect("piped stdout"));
    let stderr = drain(child.stderr.take().expect("piped stderr"));
    let started = Instant::now();
    let (status, timed_out) = loop {
        if let Some(status) = child.try_wait().expect("wait for rledger") {
            break (status, false);
        }
        if started.elapsed() > WATCHDOG {
            child.kill().expect("kill rledger");
            break (child.wait().expect("reap rledger"), true);
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let stdout = String::from_utf8_lossy(&stdout.join().expect("stdout reader")).into_owned();
    let out = format!(
        "{stdout}{}",
        String::from_utf8_lossy(&stderr.join().expect("stderr reader"))
    );
    assert!(
        !timed_out,
        "rledger {args:?} was still running after {WATCHDOG:?} and was killed:\n{out}"
    );
    Run {
        out,
        stdout,
        success: status.success(),
        status,
    }
}

/// Write `plugin.py` and a ledger that loads it into a fresh temp dir.
/// `directive` is the `plugin` line.
fn setup(plugin: &str, directive: &str) -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("plugin.py"), plugin).unwrap();
    let ledger = dir.path().join("ledger.beancount");
    std::fs::write(
        &ledger,
        format!(
            "{directive}\n\n\
             2024-01-01 open Assets:Bank USD\n\
             2024-01-01 open Income:Salary USD\n\n\
             2024-01-02 * \"Pay\" \"Salary \\\"quoted\\\" back\\\\slash\"\n  \
               Assets:Bank   10 USD\n  \
               Income:Salary\n"
        ),
    )
    .unwrap();
    (dir, ledger)
}

/// The `rledger` binary, or `None` when the `CPython` runtime cannot be
/// made available (see [`common::python_wasi_ready`]).
fn rledger_with_python() -> Option<PathBuf> {
    let bin = common::rledger_binary();
    common::python_wasi_ready(&bin).then_some(bin)
}

/// `rledger query <ledger> <q>` output.
fn query(bin: &Path, dir: &Path, ledger: &Path, q: &str) -> Run {
    run(bin, dir, &["query", ledger.to_str().unwrap(), q])
}

#[test]
fn passthrough_plugin_runs() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let (dir, ledger) = setup(PASSTHROUGH, "plugin \"plugin.py\"");
    let r = run(&bin, dir.path(), &["check", ledger.to_str().unwrap()]);
    assert!(r.success, "{}", r.out);
    assert!(r.out.contains("No errors found"), "{}", r.out);
    // A narration with a quote and a backslash survives the round trip.
    let q = query(&bin, dir.path(), &ledger, "SELECT narration");
    assert!(q.success, "{}", q.out);
    assert!(q.out.contains(r#"Salary "quoted" back\slash"#), "{}", q.out);
}

#[test]
fn plugin_modifies_an_entry() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let plugin = "\
__plugins__ = ['shout']

def shout(entries, options_map):
    out = []
    for entry in entries:
        if isinstance(entry, Transaction):
            entry = entry._replace(narration=entry.narration.upper())
        out.append(entry)
    return out, []
";
    let (dir, ledger) = setup(plugin, "plugin \"plugin.py\"");
    let q = query(&bin, dir.path(), &ledger, "SELECT narration");
    assert!(q.success, "{}", q.out);
    assert!(q.out.contains(r#"SALARY "QUOTED" BACK\SLASH"#), "{}", q.out);
}

/// #2825: an entry a Python plugin creates is located where its `meta`
/// says, as `bean-query` reports it (`<myplug>`, 7). It was NULL.
#[test]
fn a_created_entry_is_located_at_its_meta() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let plugin = "\
__plugins__ = ['add_open']

def add_open(entries, options_map):
    new = Open(new_metadata('<myplug>', 7), entries[0].date, 'Assets:Other', None, None)
    return entries + [new], []
";
    let (dir, ledger) = setup(plugin, "plugin \"plugin.py\"");
    let q = query(
        &bin,
        dir.path(),
        &ledger,
        "SELECT type, filename, lineno FROM #entries",
    );
    assert!(q.success, "{}", q.out);
    assert!(
        q.out.lines().any(|l| {
            let cols: Vec<&str> = l.split_whitespace().collect();
            cols == ["open", "<myplug>", "7"]
        }),
        "{}",
        q.out
    );
}

/// #2686: a transaction a plugin deletes is not validated, as in beancount,
/// which validates only what its plugins return. Its unopened account was
/// reported anyway, from the early phase's held judgment, which was meant
/// only for transactions booking refuses. A refused one keeps its account
/// error (decided on #2683).
#[test]
fn a_transaction_a_plugin_deletes_is_not_validated() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let plugin = "\
__plugins__ = ['drop_tagged']

def drop_tagged(entries, options_map):
    return [e for e in entries if 'drop' not in getattr(e, 'tags', ())], []
";
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("plugin.py"), plugin).unwrap();
    let ledger = dir.path().join("ledger.beancount");
    std::fs::write(
        &ledger,
        "plugin \"plugin.py\"\n\n\
         2024-01-01 open Assets:Bank USD\n\
         2024-01-01 open Assets:Stock\n\n\
         2024-01-02 * \"Dropped\" #drop\n  \
           Assets:Bank   -10 USD\n  \
           Expenses:Deleted   10 USD\n\n\
         2024-01-03 * \"Buy\"\n  \
           Assets:Stock   1 HOOL {10 USD}\n  \
           Assets:Bank   -10 USD\n\n\
         2024-01-04 * \"Refused: no lot at 20\"\n  \
           Assets:Stock   -1 HOOL {20 USD}\n  \
           Expenses:Refused   20 USD\n",
    )
    .unwrap();
    let r = run(&bin, dir.path(), &["check", ledger.to_str().unwrap()]);
    assert!(
        !r.out.contains("Expenses:Deleted"),
        "the deleted transaction was validated:\n{}",
        r.out
    );
    assert!(
        r.out.contains("Expenses:Refused"),
        "the refused transaction keeps its account error:\n{}",
        r.out
    );
}

/// Every item of `__plugins__` runs, in order, each on the previous one's
/// output; a string names a function, anything else is the callable.
#[test]
fn plugins_list_runs_in_order() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let plugin = "\
def _append(entries, suffix):
    return [e._replace(narration=e.narration + suffix) if isinstance(e, Transaction) else e
            for e in entries]

def first(entries, options_map):
    return _append(entries, ' -first'), []

def second(entries, options_map):
    return _append(entries, ' -second'), []

__plugins__ = ['first', second]
";
    let (dir, ledger) = setup(plugin, "plugin \"plugin.py\"");
    let q = query(&bin, dir.path(), &ledger, "SELECT narration");
    assert!(q.success, "{}", q.out);
    assert!(q.out.contains("back\\slash -first -second"), "{}", q.out);
}

/// The directive's config string is the third argument; without one, the
/// function gets two (beancount's `args = () if config is None`).
#[test]
fn config_string_is_passed_through() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let plugin = "\
__plugins__ = ['configured']

def configured(entries, options_map, config='<no config>'):
    return [e._replace(narration=config) if isinstance(e, Transaction) else e
            for e in entries], []
";
    let (dir, ledger) = setup(plugin, r#"plugin "plugin.py" "it's \"set\"""#);
    let q = query(&bin, dir.path(), &ledger, "SELECT narration");
    assert!(q.success, "{}", q.out);
    assert!(q.out.contains(r#"it's "set""#), "{}", q.out);

    let (dir, ledger) = setup(plugin, "plugin \"plugin.py\"");
    let q = query(&bin, dir.path(), &ledger, "SELECT narration");
    assert!(q.success, "{}", q.out);
    assert!(q.out.contains("<no config>"), "{}", q.out);
}

/// No `__plugins__`: nothing runs (as in beancount, which skips the module
/// silently), and rledger says so with a warning. A function named
/// `plugin` is not an entry point.
#[test]
fn missing_plugins_list_runs_nothing_and_warns() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let plugin = "\
def plugin(entries, options_map):
    raise RuntimeError('must not run')
";
    let (dir, ledger) = setup(plugin, "plugin \"plugin.py\"");
    let r = run(&bin, dir.path(), &["check", ledger.to_str().unwrap()]);
    assert!(r.success, "a warning must not fail the check:\n{}", r.out);
    assert!(
        r.out
            .contains(r#"warning[PLUGIN]: Python plugin "plugin.py" has no __plugins__"#),
        "{}",
        r.out
    );
    assert!(!r.out.contains("must not run"), "{}", r.out);
}

/// A listed name the module does not define is an error naming it, and
/// nothing in the module runs (beancount aborts the load with an
/// `AttributeError`).
#[test]
fn listed_but_undefined_name_is_an_error() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let plugin = "\
__plugins__ = ['shout', 'missing']

def shout(entries, options_map):
    return [e._replace(narration='SHOUTED') if isinstance(e, Transaction) else e
            for e in entries], []
";
    let (dir, ledger) = setup(plugin, "plugin \"plugin.py\"");
    // JSON: the error is located at the `plugin` line (#3624), and as a text
    // snippet its message would wrap at a width that depends on the path.
    let r = run(
        &bin,
        dir.path(),
        &["check", "--format", "json", ledger.to_str().unwrap()],
    );
    assert!(!r.success, "{}", r.out);
    let json: serde_json::Value = serde_json::from_str(&r.stdout).expect("JSON");
    let reported: Vec<_> = json["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .map(|d| {
            (
                d["code"].clone(),
                d["line"].clone(),
                d["end_column"].clone(),
                d["message"].clone(),
            )
        })
        .collect();
    assert_eq!(
        reported,
        [(
            "PLUGIN".into(),
            1.into(),
            // The end of `plugin "plugin.py"`: an unlocated error is put at
            // line 1, column 1 to 1.
            19.into(),
            r#"__plugins__ of Python plugin "plugin.py" lists "missing", which the plugin does not define"#.into()
        )],
        "{}",
        r.out
    );
    let q = query(&bin, dir.path(), &ledger, "SELECT narration");
    assert!(!q.out.contains("SHOUTED"), "{}", q.out);
}

/// The host's time budget governs Python plugins, from the command line
/// and from the config file.
///
/// The plugin that must be stopped never returns on its own (`while True`),
/// so a working budget always stops it (#2791), whichever of its two
/// enforcements fires first: fuel (deterministic, `N * FUEL_PER_SECOND`)
/// or the wall-clock deadline (N seconds, which on a contended runner can
/// win). Both say "the plugin exceeded its N-second time budget", asserted
/// for either path. A broken budget would hang instead, which [`WATCHDOG`]
/// turns into a failure.
///
/// The plugin prints a marker before looping. When the fuel trap fired, the
/// marker is required: 3G fuel is more than `CPython`'s ~1.24G startup, so
/// a fuel stop must come after the plugin started, and the budget stopped
/// the plugin's own loop rather than the interpreter's startup. A deadline
/// stop says nothing about how far startup got (the deadline covers it too,
/// and a contended runner can spend all 3 seconds there), so the marker is
/// not required then. A 1-second budget (1G fuel) could not show this: it
/// stops every Python plugin during startup.
///
/// The plugin that must fit does a small, fixed amount of work, far under
/// the default 30-second budget's fuel and deadline.
#[test]
fn host_time_budget_applies_to_python_plugins() {
    let Some(bin) = rledger_with_python() else {
        return;
    };

    // The default budget covers a plugin doing a little work.
    let small = "\
__plugins__ = ['small']

def small(entries, options_map):
    n = 0
    for i in range(1_000):
        n += i
    return entries, []
";
    let (dir, ledger) = setup(small, "plugin \"plugin.py\"");
    let fits = run(&bin, dir.path(), &["check", ledger.to_str().unwrap()]);
    assert!(
        fits.success && fits.out.contains("No errors found"),
        "the default budget must cover a small plugin:\n{}",
        fits.report()
    );

    // A plugin that never returns is stopped by a 3-second budget.
    let spin = "\
import sys

__plugins__ = ['spin']

def spin(entries, options_map):
    print('spin: started', file=sys.stderr, flush=True)
    while True:
        pass
";
    let (dir, ledger) = setup(spin, "plugin \"plugin.py\"");
    let ledger = ledger.to_str().unwrap();
    let stopped = |r: &Run, source: &str| {
        assert!(
            !r.success,
            "a never-ending plugin must fail under {source}:\n{}",
            r.report()
        );
        assert!(
            r.out
                .contains("the plugin exceeded its 3-second time budget"),
            "the failure must be {source}'s 3-second budget running out:\n{}",
            r.report()
        );
        // The fuel trap (wasmtime's "all fuel consumed by WebAssembly") or
        // the wall-clock deadline (`run_python` in rustledger-plugin's
        // python/runtime.rs).
        let by_fuel = r.out.contains("all fuel consumed");
        assert!(
            by_fuel || r.out.contains("time spent waiting or sleeping counts"),
            "{source}'s budget must stop the plugin by fuel or by its deadline:\n{}",
            r.report()
        );
        if by_fuel {
            assert!(
                r.out.contains("spin: started"),
                "a fuel stop under {source} comes after CPython's startup, \
                 so the plugin must have started:\n{}",
                r.report()
            );
        }
    };

    let flag = run(
        &bin,
        dir.path(),
        &["--plugin-max-time-secs", "3", "check", ledger],
    );
    stopped(&flag, "--plugin-max-time-secs 3");

    // The config file sets it too.
    std::fs::write(
        dir.path().join("config.toml"),
        "[plugins]\nmax_time_secs = 3\n",
    )
    .unwrap();
    let configured = run(&bin, dir.path(), &["check", ledger]);
    stopped(&configured, "[plugins] max_time_secs = 3");
}

/// `ag-rledger <args>` in `dir`, with `env` set: the envelope and what the
/// process wrote to stderr.
#[cfg(feature = "ag-rledger")]
fn ag_rledger(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> (serde_json::Value, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_ag-rledger"))
        .args(args)
        .envs(env.iter().copied())
        .current_dir(dir)
        .env("RLEDGER_CONFIG_DIR", dir)
        .env("PROGRAMDATA", dir)
        .output()
        .expect("run ag-rledger");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let envelope = serde_json::from_str(stdout.trim())
        .unwrap_or_else(|e| panic!("envelope is not JSON ({e}): {stdout}"));
    (
        envelope,
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// The `(code, message)` of each of the envelope's `warnings`.
#[cfg(feature = "ag-rledger")]
fn warnings(envelope: &serde_json::Value) -> Vec<(String, String)> {
    envelope["result"]["warnings"]
        .as_array()
        .or_else(|| envelope["data"]["warnings"].as_array())
        .into_iter()
        .flatten()
        .map(|w| {
            (
                w["code"].as_str().unwrap_or_default().to_string(),
                w["message"].as_str().unwrap_or_default().to_string(),
            )
        })
        .collect()
}

/// #2566: what a Python plugin prints, and the runtime's notice that it is
/// loading, went to the process's stderr, which `ag-rledger`'s envelope does
/// not carry. They are `warnings` now, the plugin's text escaped (#2525),
/// and nothing reaches the process's stderr.
#[cfg(feature = "ag-rledger")]
#[test]
fn ag_rledger_carries_python_plugin_output_in_its_envelope() {
    if rledger_with_python().is_none() {
        return;
    }
    let plugin = "import sys\n\
        __plugins__ = ['noisy']\n\
        def noisy(entries, options_map):\n    \
            print('hello \\x1b[2J from the plugin', file=sys.stderr)\n    \
            return entries, []\n";
    let (dir, ledger) = setup(plugin, "plugin \"plugin.py\"");
    let (envelope, stderr) = ag_rledger(dir.path(), &["check", ledger.to_str().unwrap()], &[]);
    assert!(stderr.is_empty(), "ag-rledger wrote to stderr: {stderr}");
    let warnings = warnings(&envelope);
    assert!(
        warnings
            .iter()
            .any(|(code, _)| code == "PYTHON_RUNTIME_LOADING"),
        "{envelope}"
    );
    let printed: Vec<&String> = warnings
        .iter()
        .filter(|(code, _)| code == "PLUGIN_STDERR")
        .map(|(_, message)| message)
        .collect();
    assert_eq!(
        printed,
        ["hello \\u{1b}[2J from the plugin"],
        "the plugin's output, escaped: {envelope}"
    );
}

/// #2566: the one-time `CPython` download and compile notices. A fresh cache
/// directory (`XDG_CACHE_HOME`, which `dirs` reads on Linux) makes this run
/// download and compile the runtime, and both are `warnings`, not stderr.
#[cfg(all(feature = "ag-rledger", target_os = "linux"))]
#[test]
fn ag_rledger_carries_the_runtime_download_and_compile_notices() {
    if rledger_with_python().is_none() {
        return;
    }
    let (dir, ledger) = setup(PASSTHROUGH, "plugin \"plugin.py\"");
    let cache = dir.path().join("cache");
    let (envelope, stderr) = ag_rledger(
        dir.path(),
        &["check", ledger.to_str().unwrap()],
        &[("XDG_CACHE_HOME", cache.to_str().unwrap())],
    );
    assert!(stderr.is_empty(), "ag-rledger wrote to stderr: {stderr}");
    assert!(
        cache.join("rustledger/python-wasi/python.wasm").exists(),
        "the runtime was not downloaded into the fresh cache: {envelope}"
    );
    let codes: Vec<String> = warnings(&envelope).into_iter().map(|(c, _)| c).collect();
    for expected in ["PYTHON_RUNTIME_DOWNLOAD", "PYTHON_RUNTIME_COMPILE"] {
        assert!(
            codes.iter().any(|c| c == expected),
            "{expected} missing: {envelope}"
        );
    }
    // For the CI log: the python-gated job caches the runtime for every
    // other test, so this is the run's one download.
    eprintln!("fresh XDG_CACHE_HOME: downloaded and compiled the CPython runtime ({codes:?})");
}

/// #2713: a plugin sees the placeholder location an earlier plugin gave a
/// directive, as beancount's next plugin sees its meta: `check_closing`'s
/// balance check is at `<check_closing>`, line 0.
#[test]
fn a_later_plugin_sees_a_placeholder_location() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let plugin = "\
__plugins__ = ['where']

def where(entries, options_map):
    errors = [
        ValidationError(None, 'balance at %s:%s' % (e.meta.get('filename'), e.meta.get('lineno')), None)
        for e in entries
        if isinstance(e, Balance)
    ]
    return entries, errors
";
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("plugin.py"), plugin).unwrap();
    let ledger = dir.path().join("ledger.beancount");
    std::fs::write(
        &ledger,
        "plugin \"beancount.plugins.check_closing\"\n\
         plugin \"plugin.py\"\n\n\
         2024-01-01 open Assets:Bank\n\
         2024-01-01 open Assets:Brokerage\n\n\
         2024-01-15 * \"close out\"\n  \
           Assets:Brokerage  -5 USD\n    \
             closing: TRUE\n  \
           Assets:Bank  5 USD\n",
    )
    .unwrap();
    let r = run(&bin, dir.path(), &["check", ledger.to_str().unwrap()]);
    assert!(r.out.contains("balance at <check_closing>:0"), "{}", r.out);
}

/// #3591: a whole-number metadata value reaches a Python plugin as the
/// `Decimal` beancount 3.2.3 loads (`type(meta['nn']).__name__` is
/// `Decimal` there), and comes back from it a decimal, so BQL's `repr` is
/// bean-query's `Decimal('12')`. While the parser read `nn: 12` as an
/// integer, the plugin wire already carried it as a number string, so this
/// held then too; it pins the bridge now that the parser agrees with it.
/// (A `custom` value is not checked here: the compat layer hands a plugin
/// the wire's dicts for `Custom.values`, not beancount's `ValueType`.)
#[test]
fn a_whole_number_metadata_value_is_a_decimal_to_a_python_plugin() {
    let Some(bin) = rledger_with_python() else {
        return;
    };
    let plugin = "\
__plugins__ = ['types']

def types(entries, options_map):
    errors = [
        ValidationError(e.meta, 'meta %s' % ' '.join(
            '%s=%s:%r' % (k, type(e.meta[k]).__name__, e.meta[k]) for k in ('nn', 'pk', 'ar')
            if k in e.meta), None)
        for e in entries
        if isinstance(e, Transaction)
    ]
    return entries, errors
";
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("plugin.py"), plugin).unwrap();
    let ledger = dir.path().join("ledger.beancount");
    std::fs::write(
        &ledger,
        "plugin \"plugin.py\"\n\n\
         2024-01-01 open Assets:Bank\n\
         2024-01-01 open Income:Job\n\n\
         2024-01-02 * \"pay\"\n  \
           nn: 12\n  \
           ar: 2 * 3\n  \
           Assets:Bank  10 USD\n  \
           Income:Job\n",
    )
    .unwrap();
    let r = run(&bin, dir.path(), &["check", ledger.to_str().unwrap()]);
    assert!(
        r.out
            .contains("meta nn=Decimal:Decimal('12') ar=Decimal:Decimal('6')"),
        "{}",
        r.out
    );
    // Returned by the plugin, the value is still a decimal.
    let q = query(
        &bin,
        dir.path(),
        &ledger,
        "SELECT repr(entry_meta('nn')), repr(entry_meta('ar')) WHERE account = 'Assets:Bank'",
    );
    assert!(q.success, "{}", q.out);
    assert!(q.out.contains("Decimal('12')"), "{}", q.out);
    assert!(q.out.contains("Decimal('6')"), "{}", q.out);
}
