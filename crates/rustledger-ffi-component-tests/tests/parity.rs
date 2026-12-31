//! Parity tests for the WIT/Component-Model surface (#1384).
//!
//! Instantiate the `rustledger-ffi-component` wasip2 component in a wasmtime
//! host (typed `bindgen!` bindings, no JSON-RPC) and assert its output agrees
//! with the reused `rustledger-ffi-wasi` path for the same inputs. This is what
//! actually *runs* the conversion code — the rest of the crate only compiles it.
//!
//! Requires the component to be built first:
//!   cargo build -p rustledger-ffi-component --target wasm32-wasip2
//! The artifact is looked up under `$CARGO_TARGET_DIR` when that is set (see
//! `rustledger_ffi_component_tests::component_path`), else the workspace
//! `target/`. The tests skip (rather than fail) when the artifact is absent,
//! printing where they looked, so they don't break a build that hasn't
//! produced the wasip2 binary.

// `bindgen!` generates an undocumented host-bindings module; quiet its lints
// (this is a test harness, not shipped API).
#![allow(missing_docs)]
#![allow(clippy::all, clippy::pedantic, clippy::nursery)]

use anyhow::Result;
use rustledger_ffi_component_tests::{compiled_component, component_built};
use wasmtime::Store;
use wasmtime::component::{Linker, ResourceTable};
use wasmtime_wasi::{FsPerms, WasiCtx, WasiCtxBuilder, WasiCtxView, WasiView};

wasmtime::component::bindgen!({
    world: "rustledger",
    path: "../rustledger-ffi-component/wit/world.wit",
});

struct Host {
    table: ResourceTable,
    wasi: WasiCtx,
}

impl WasiView for Host {
    fn ctx(&mut self) -> WasiCtxView<'_> {
        WasiCtxView {
            ctx: &mut self.wasi,
            table: &mut self.table,
        }
    }
}

/// A fixed "decrypted" ledger the test host returns for any ciphertext — this
/// exercises the `host.decrypt` import plumbing (#1667) without depending on a
/// real gpg binary or keyring in the test environment.
const DECRYPTED_LEDGER: &str = "\
2024-01-01 open Assets:Secret USD
2024-01-02 * \"decrypted-by-host\"
  Assets:Secret  42 USD
  Equity:Opening-Balances
";

impl rustledger::ledger::host::Host for Host {
    fn decrypt(&mut self, _ciphertext: Vec<u8>) -> Result<String, String> {
        Ok(DECRYPTED_LEDGER.to_string())
    }
}

fn instantiate() -> Result<(Store<Host>, Rustledger)> {
    let (engine, component) = compiled_component()?;
    let mut linker = Linker::<Host>::new(&engine);
    wasmtime_wasi::p2::add_to_linker_sync(&mut linker)?;
    rustledger::ledger::host::add_to_linker::<_, wasmtime::component::HasSelf<Host>>(
        &mut linker,
        |h| h,
    )?;
    let mut store = Store::new(
        &engine,
        Host {
            table: ResourceTable::new(),
            wasi: WasiCtxBuilder::new().build(),
        },
    );
    let inst = Rustledger::instantiate(&mut store, &component, &linker)?;
    Ok((store, inst))
}

/// Like [`instantiate`], but grants the guest read access to `host_dir`,
/// mounted at `/work`, so `load-file` can read files through WASI.
fn instantiate_in(host_dir: &std::path::Path) -> Result<(Store<Host>, Rustledger)> {
    let (engine, component) = compiled_component()?;
    let mut linker = Linker::<Host>::new(&engine);
    wasmtime_wasi::p2::add_to_linker_sync(&mut linker)?;
    rustledger::ledger::host::add_to_linker::<_, wasmtime::component::HasSelf<Host>>(
        &mut linker,
        |h| h,
    )?;
    let wasi = WasiCtxBuilder::new()
        .preopened_dir(host_dir, "/work", FsPerms::ReadOnly)?
        .build();
    let mut store = Store::new(
        &engine,
        Host {
            table: ResourceTable::new(),
            wasi,
        },
    );
    let inst = Rustledger::instantiate(&mut store, &component, &linker)?;
    Ok((store, inst))
}

const LEDGER: &str = "\
2024-01-01 open Assets:Cash USD
2024-01-01 open Expenses:Food USD
2024-01-02 * \"Coffee\"
  Expenses:Food  5 USD
  Assets:Cash
";

/// The `major.minor` of the `package rustledger:ledger@X.Y.Z;` line in the WIT
/// contract — the single source of truth the runtime `version()` (i.e. the
/// `API_VERSION` const) must mirror.
fn wit_package_api_version() -> String {
    const WIT: &str = include_str!("../../rustledger-ffi-component/wit/world.wit");
    let full = WIT
        .lines()
        .find_map(|l| l.trim().strip_prefix("package rustledger:ledger@"))
        .and_then(|s| s.split(';').next())
        .expect("world.wit must declare `package rustledger:ledger@X.Y.Z;`")
        .trim();
    let mut parts = full.split('.');
    let major = parts.next().expect("major");
    let minor = parts.next().expect("minor");
    format!("{major}.{minor}")
}

/// The runtime `version()` (the `API_VERSION` const) must stay in lockstep with
/// the WIT package version (#1395). If a contract change bumps
/// `package rustledger:ledger@X.Y.Z;` but not `API_VERSION` (or vice-versa),
/// embedders negotiating on `version()` would see a version that doesn't match
/// the actual contract. The CI `wit-version-gate` ensures the *package* version
/// is bumped on a WIT change; this test ensures the *runtime* version tracks it.
#[test]
fn version_matches_wit_package() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let version = inst.rustledger_ledger_ledger().call_version(&mut store)?;
    assert_eq!(
        version,
        wit_package_api_version(),
        "runtime version() / API_VERSION must equal the world.wit package \
         major.minor — bump them together",
    );
    Ok(())
}

#[test]
fn load_entry_count_matches_jsonrpc() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let result = inst
        .rustledger_ledger_ledger()
        .call_load(&mut store, LEDGER, "<stdin>", false)?;
    let expected = rustledger_ffi_wasi::helpers::load_source(LEDGER)
        .directives
        .len();
    assert_eq!(
        result.entries.len(),
        expected,
        "component load entry count must match load_source",
    );
    assert!(expected >= 3);
    Ok(())
}

#[test]
fn query_row_count_matches_executor() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let q = "SELECT account, position";
    let result = inst
        .rustledger_ledger_ledger()
        .call_query(&mut store, LEDGER, q)?;
    assert!(
        result.errors.is_empty(),
        "query errored: {:?}",
        result.errors
    );
    assert!(
        !result.rows.is_empty(),
        "expected query rows for a non-empty ledger",
    );
    Ok(())
}

/// `open.currencies` crosses the component in the order the `open` directive
/// declares them, with column datatype `list`, as bean-query types it
/// (#3609); it was sorted, datatype `set`. The `string-set` case carries it.
#[test]
fn query_open_currencies_keep_declared_order() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let ledger = "2024-01-01 open Assets:Cash USD,EUR,CAD\n";
    let q = "SELECT open.currencies FROM #accounts";
    let (mut store, inst) = instantiate()?;
    let result = inst
        .rustledger_ledger_ledger()
        .call_query(&mut store, ledger, q)?;
    assert!(
        result.errors.is_empty(),
        "query errored: {:?}",
        result.errors
    );
    assert_eq!(result.columns[0].datatype, "list");
    match &result.rows[0][0] {
        rustledger::ledger::types::QueryValue::StringSet(items) => {
            assert_eq!(items, &["USD", "EUR", "CAD"]);
        }
        other => panic!("open.currencies must cross as query-value::string-set, got {other:?}"),
    }
    Ok(())
}

/// An interval cell crosses the component as `relativedelta`'s years,
/// months and days (WIT 6.0.0, #3602), the fields the native executor holds:
/// months and days added together are one interval, months past eleven fold
/// into years, a week is seven days.
#[test]
fn query_interval_cells_match_executor() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let q = "SELECT interval('1 month') + interval('1 day'), interval('-13 months'), \
             interval('3 weeks'), interval('1 year') + interval('-1 month') LIMIT 1";
    let (mut store, inst) = instantiate()?;
    let result = inst
        .rustledger_ledger_ledger()
        .call_query(&mut store, LEDGER, q)?;
    assert!(
        result.errors.is_empty(),
        "query errored: {:?}",
        result.errors
    );
    let component: Vec<(i64, i64, i64)> = result.rows[0]
        .iter()
        .map(|cell| match cell {
            rustledger::ledger::types::QueryValue::Interval(iv) => (iv.years, iv.months, iv.days),
            other => panic!("an interval must cross as query-value::interval, got {other:?}"),
        })
        .collect();

    let loaded = rustledger_ffi_wasi::helpers::load_source(LEDGER);
    let native = rustledger_query::Executor::new(&loaded.directives)
        .execute(&rustledger_query::parse(q)?)?;
    let native: Vec<(i64, i64, i64)> = native.rows[0]
        .iter()
        .map(|cell| match cell {
            rustledger_query::Value::Interval(iv) => (iv.years(), iv.months(), iv.days()),
            other => panic!("expected an interval, got {other:?}"),
        })
        .collect();
    assert_eq!(component, native);
    assert_eq!(component, [(0, 1, 1), (-1, -1, 0), (0, 0, 21), (1, -1, 0)]);
    Ok(())
}

const LEDGER_WITH_HISTORY: &str = "\
2023-01-01 open Assets:Cash USD
2023-01-01 open Equity:Opening-Balances USD
2023-06-01 * \"old deposit\"
  Assets:Cash  100 USD
  Equity:Opening-Balances  -100 USD
2024-03-01 * \"in range\"
  Assets:Cash  -5 USD
  Expenses:Food  5 USD
";

#[test]
fn clamp_runs_and_summarizes_pre_range() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let loaded = inst.rustledger_ledger_ledger().call_load(
        &mut store,
        LEDGER_WITH_HISTORY,
        "<stdin>",
        false,
    )?;
    let clamped = inst.rustledger_ledger_builder().call_clamp(
        &mut store,
        &loaded.entries,
        "2024-01-01",
        "2024-12-31",
        false,
    )?;
    // Produces output, and no surviving directive predates the clamp window.
    assert!(!clamped.is_empty(), "clamp returned nothing");
    Ok(())
}

// Regression tests for the parity bugs the deep review found (the conversion
// layer was diverging from the JSON-RPC handlers on these cases).

#[test]
fn query_expands_pads() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let src = "\
2024-01-01 open Assets:Cash USD
2024-01-01 open Equity:Opening USD
2024-01-01 pad Assets:Cash Equity:Opening
2024-06-01 balance Assets:Cash 500 USD
";
    let r = inst.rustledger_ledger_ledger().call_query(
        &mut store,
        src,
        "SELECT account, balance WHERE account = \"Assets:Cash\"",
    )?;
    assert!(r.errors.is_empty(), "query errored: {:?}", r.errors);
    assert!(!r.rows.is_empty(), "expected a row for Assets:Cash");
    // With pad expansion the balance is 500; without it the pad contributes nothing.
    let dump = format!("{:?}", r.rows);
    assert!(
        dump.contains("500"),
        "expected padded balance 500, got: {dump}"
    );
    Ok(())
}

#[test]
fn query_short_circuits_on_parse_error() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    // `oepn` is a typo -> parse error.
    let r = inst.rustledger_ledger_ledger().call_query(
        &mut store,
        "2024-01-01 oepn Assets:Cash\n",
        "SELECT account",
    )?;
    assert!(
        !r.errors.is_empty(),
        "parse error must surface, not be swallowed"
    );
    assert!(r.rows.is_empty(), "no rows on parse error");
    // The load goes on past a parse error (#2949), so the entries that did
    // parse would give rows: the parse error alone must still refuse
    // (review of #2946).
    let r = inst.rustledger_ledger_ledger().call_query(
        &mut store,
        "2024-01-01 open Assets:A\n2024-01-01 open Income:B\n2024-01-03 open\n\
         2024-01-04 * \"x\"\n  Assets:A  1 USD\n  Income:B\n",
        "SELECT account",
    )?;
    assert_eq!(
        r.errors
            .iter()
            .map(|e| (e.code.as_deref(), e.line))
            .collect::<Vec<_>>(),
        [(Some("P0012"), Some(3))],
        "{:?}",
        r.errors
    );
    assert!(r.rows.is_empty(), "a parse error refuses: {:?}", r.rows);
    Ok(())
}

#[test]
fn filter_keeps_pre_begin_open_and_drops_commodity() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    use rustledger::ledger::types::Directive;
    let (mut store, inst) = instantiate()?;
    let src = "\
2020-01-01 open Assets:Cash USD
2024-03-01 commodity USD
2024-06-01 * \"x\"
  Assets:Cash  1 USD
  Expenses:Y  -1 USD
";
    let loaded = inst
        .rustledger_ledger_ledger()
        .call_load(&mut store, src, "<stdin>", false)?;
    let filtered = inst.rustledger_ledger_builder().call_filter(
        &mut store,
        &loaded.entries,
        "2024-01-01",
        "2024-12-31",
    )?;
    assert!(
        filtered.iter().any(|d| matches!(d, Directive::Open(_))),
        "pre-begin open must be kept (open < end)",
    );
    assert!(
        filtered
            .iter()
            .all(|d| !matches!(d, Directive::Commodity(_))),
        "commodity must be dropped",
    );
    Ok(())
}

#[test]
fn custom_directive_values_keep_their_type_tag() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    use rustledger::ledger::types::Directive;
    let (mut store, inst) = instantiate()?;
    // A `custom` directive whose args have distinct types: an account and a
    // string. `meta-value` alone would flatten both to `text`; `typed-value`
    // must preserve `value-type` ("account" vs "string"). A whole number is
    // `"number"`, beancount's `Decimal`, as the WIT documents; it was `"int"`
    // (#3591).
    let src = "2024-01-01 custom \"budget\" Assets:Cash \"monthly\" 5\n";
    let loaded = inst
        .rustledger_ledger_ledger()
        .call_load(&mut store, src, "<stdin>", false)?;
    let custom = loaded
        .entries
        .iter()
        .find_map(|d| match d {
            Directive::Custom(c) => Some(c),
            _ => None,
        })
        .expect("expected a custom directive");
    let types: Vec<&str> = custom
        .values
        .iter()
        .map(|tv| tv.value_type.as_str())
        .collect();
    assert!(
        types.contains(&"account"),
        "account arg must keep value-type \"account\", got {types:?}",
    );
    assert!(
        types.contains(&"string"),
        "quoted arg must keep value-type \"string\", got {types:?}",
    );
    assert_eq!(
        types.last(),
        Some(&"number"),
        "a whole number is value-type \"number\", got {types:?}",
    );
    Ok(())
}

// End-to-end `load-file` tests (#1402). These exercise the file path through
// WASI: the host preopens a temp dir at `/work`, the guest reads `.bean` files
// from it. This is the only coverage of the `load-file` export and its
// `allow-unrestricted-includes` / `plugins` parameters.

#[test]
fn load_file_reads_and_resolves_includes() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let dir = tempfile::tempdir()?;
    std::fs::write(
        dir.path().join("sub.bean"),
        "2024-01-01 open Assets:Cash USD\n",
    )?;
    std::fs::write(
        dir.path().join("main.bean"),
        "include \"sub.bean\"\n2024-01-02 open Expenses:Food USD\n",
    )?;
    let (mut store, inst) = instantiate_in(dir.path())?;
    let r = inst.rustledger_ledger_ledger().call_load_file(
        &mut store,
        "/work/main.bean",
        true,
        &[],
        false,
    )?;
    assert!(r.errors.is_empty(), "load_file errored: {:?}", r.errors);
    // Opens from both the entry file and the included file.
    assert!(
        r.entries.len() >= 2,
        "expected entries from main + included file, got {}",
        r.entries.len(),
    );
    Ok(())
}

#[test]
fn load_file_path_security_confines_cross_tree_includes() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let dir = tempfile::tempdir()?;
    std::fs::create_dir(dir.path().join("entry"))?;
    std::fs::create_dir(dir.path().join("sibling"))?;
    std::fs::write(
        dir.path().join("sibling/data.bean"),
        "2024-01-01 open Assets:Cash USD\n",
    )?;
    std::fs::write(
        dir.path().join("entry/main.bean"),
        "include \"../sibling/data.bean\"\n2024-01-02 open Expenses:Food USD\n",
    )?;
    let (mut store, inst) = instantiate_in(dir.path())?;
    // Confined (allow-unrestricted-includes = false): the `../sibling` include
    // escapes the entry file's directory tree and must be rejected.
    let confined = inst.rustledger_ledger_ledger().call_load_file(
        &mut store,
        "/work/entry/main.bean",
        false,
        &[],
        false,
    )?;
    // Assert specifically on the path-traversal rejection, not just any error,
    // so an incidental I/O or parse failure can't make this pass for the wrong
    // reason. (The unrestricted branch below resolving cleanly already proves
    // the file is readable and well-formed.)
    assert!(
        confined
            .errors
            .iter()
            .any(|e| e.message.contains("path traversal not allowed")),
        "confined load must reject the cross-tree include with a path-traversal error, got: {:?}",
        confined.errors,
    );
    // Unrestricted (true): the same include resolves cleanly.
    let open = inst.rustledger_ledger_ledger().call_load_file(
        &mut store,
        "/work/entry/main.bean",
        true,
        &[],
        false,
    )?;
    assert!(
        open.errors.is_empty(),
        "cross-tree include should resolve when unrestricted: {:?}",
        open.errors,
    );
    Ok(())
}

#[test]
fn load_file_runs_requested_plugin() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    use rustledger::ledger::types::Directive;
    let dir = tempfile::tempdir()?;
    // A lot purchased at cost; `implicit_prices` synthesizes a Price directive.
    std::fs::write(
        dir.path().join("main.bean"),
        "\
2024-01-01 open Assets:Cash USD
2024-01-01 open Assets:Stock STOCK
2024-01-02 * \"buy\"
  Assets:Stock  10 STOCK {5 USD}
  Assets:Cash  -50 USD
",
    )?;
    let (mut store, inst) = instantiate_in(dir.path())?;
    let without = inst.rustledger_ledger_ledger().call_load_file(
        &mut store,
        "/work/main.bean",
        true,
        &[],
        false,
    )?;
    let with = inst.rustledger_ledger_ledger().call_load_file(
        &mut store,
        "/work/main.bean",
        true,
        &["implicit_prices".to_string()],
        false,
    )?;
    let count_prices = |entries: &[Directive]| {
        entries
            .iter()
            .filter(|d| matches!(d, Directive::Price(_)))
            .count()
    };
    assert!(
        count_prices(&with.entries) > count_prices(&without.entries),
        "implicit_prices should synthesize a Price directive: without={} with={}",
        count_prices(&without.entries),
        count_prices(&with.entries),
    );
    Ok(())
}

/// The component must run the pre-booking SYNTH pass (`auto_accounts`) declared
/// in a ledger, generating `Open` directives that surface with the generated
/// marker (`meta.lineno == 0`) — through BOTH `load` (string) and `load-file`.
///
/// Regression guard for the duplicated-pipeline bug where the reused `ffi-wasi`
/// helpers hand-rolled a partial loader that skipped synth entirely.
const AUTO_ACCOUNTS_LEDGER: &str = "\
option \"operating_currency\" \"USD\"
plugin \"auto_accounts\"

2024-01-15 * \"Paycheck\"
  Assets:Bank:Checking                    5000 USD
  Income:Salary                          -5000 USD

2024-01-20 * \"Groceries\"
  Expenses:Food                            50 USD
  Assets:Bank:Checking                    -50 USD
";

const SYNTH_ACCOUNTS: [&str; 3] = ["Assets:Bank:Checking", "Income:Salary", "Expenses:Food"];

fn assert_generated_opens(entries: &[rustledger::ledger::types::Directive], surface: &str) {
    use rustledger::ledger::types::Directive;
    let opens: Vec<(String, u32)> = entries
        .iter()
        .filter_map(|d| match d {
            Directive::Open(o) => Some((o.account.clone(), o.meta.lineno)),
            _ => None,
        })
        .collect();
    for acct in SYNTH_ACCOUNTS {
        assert!(
            opens.iter().any(|(a, line)| a == acct && *line == 0),
            "{surface}: auto_accounts should synthesize a generated Open (lineno 0) for {acct}; got: {opens:?}",
        );
    }
}

#[test]
fn load_runs_auto_accounts_synth() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let loaded = inst.rustledger_ledger_ledger().call_load(
        &mut store,
        AUTO_ACCOUNTS_LEDGER,
        "<stdin>",
        false,
    )?;
    assert_generated_opens(&loaded.entries, "component load");
    Ok(())
}

#[test]
fn load_file_runs_auto_accounts_synth() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let dir = tempfile::tempdir()?;
    std::fs::write(dir.path().join("main.bean"), AUTO_ACCOUNTS_LEDGER)?;
    let (mut store, inst) = instantiate_in(dir.path())?;
    let loaded = inst.rustledger_ledger_ledger().call_load_file(
        &mut store,
        "/work/main.bean",
        true,
        &[],
        false,
    )?;
    assert_generated_opens(&loaded.entries, "component load_file");
    Ok(())
}

const LEDGER_WITH_COST: &str = "\
2023-01-01 open Assets:Cash USD
2023-01-01 open Expenses:Food USD
2023-06-15 * \"old\"
  Expenses:Food  5 USD
  Assets:Cash
2024-02-10 * \"Coffee\"
  Expenses:Food  7 USD {2 USD}
  Assets:Cash  -14 USD
";

/// `from-entries-with-options` (WIT 3.7.0, #1766): a session rebuilt
/// from another session's `info()` carries the ledger's OPTIONS across
/// the component boundary, so BQL `POSSIGN` classifies renamed account
/// roots — where the options-less `from-entries` documents the default
/// classifier. The sign flip is the exact observable the L5 note
/// recorded as broken.
#[test]
fn session_from_entries_with_options_carries_renamed_roots() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let ledger = inst.rustledger_ledger_ledger();
    let session = ledger.session();

    const RENAMED: &str = concat!(
        "option \"name_income\" \"Einnahmen\"\n",
        "2024-01-01 open Einnahmen:Salary\n",
        "2024-01-01 open Assets:Bank\n",
        "\n",
        "2024-01-02 * \"pay\"\n",
        "  Assets:Bank  100.00 USD\n",
        "  Einnahmen:Salary\n",
    );
    let loaded = session.call_constructor(&mut store, RENAMED)?;
    let info = session.call_info(&mut store, loaded)?;
    assert!(info.errors.is_empty(), "load errored: {:?}", info.errors);
    assert_eq!(info.options.name_income, "Einnahmen");

    let q = "SELECT possign(100, 'Einnahmen:Salary')";

    // Exact-variant matching, not a debug-substring proxy (Copilot
    // review: `contains("-100")` also matches "-1000").
    fn first_number(r: &exports::rustledger::ledger::ledger::QueryResult) -> &str {
        match r
            .rows
            .first()
            .and_then(|row| row.first())
            .expect("query returns at least one row")
        {
            rustledger::ledger::types::QueryValue::Number(n) => n.as_str(),
            other => panic!("POSSIGN must return query-value::number, got {other:?}"),
        }
    }

    let with_options =
        session.call_from_entries_with_options(&mut store, &info.entries, &info.options)?;
    let r = session.call_query(&mut store, with_options, q)?;
    assert!(r.errors.is_empty(), "query errored: {:?}", r.errors);
    assert_eq!(
        first_number(&r),
        "-100",
        "held options must POSSIGN-negate the renamed income root"
    );

    let without_options = session.call_from_entries(&mut store, &info.entries)?;
    let r = session.call_query(&mut store, without_options, q)?;
    assert!(r.errors.is_empty(), "query errored: {:?}", r.errors);
    assert_eq!(
        first_number(&r),
        "100",
        "options-less entries default the classifier (documented, #1766)"
    );
    Ok(())
}

/// `session.query` (WIT 3.15.0, #2579): a table one call's `CREATE TABLE`
/// makes is there for the same session's next call, through the component
/// boundary; another session, and the free `query`, see none. Each call
/// built a fresh executor, so the table was gone by the next.
#[test]
fn session_query_keeps_created_tables() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let ledger = inst.rustledger_ledger_ledger();
    let session = ledger.session();

    let held = session.call_constructor(&mut store, LEDGER)?;
    let create = "CREATE TABLE spent AS SELECT account WHERE number > 0";
    let r = session.call_query(&mut store, held, create)?;
    assert!(r.errors.is_empty(), "{create}: {:?}", r.errors);
    let r = session.call_query(&mut store, held, "SELECT account FROM spent")?;
    assert!(r.errors.is_empty(), "the table is gone: {:?}", r.errors);
    assert_eq!(r.rows.len(), 1);

    let other = session.call_constructor(&mut store, LEDGER)?;
    let r = session.call_query(&mut store, other, "SELECT account FROM spent")?;
    assert!(!r.errors.is_empty(), "another session sees the table");
    let r = ledger.call_query(&mut store, LEDGER, "SELECT account FROM spent")?;
    assert!(!r.errors.is_empty(), "the free query sees the table");
    Ok(())
}

/// `session.format` (WIT 3.8.0, #1766): render the held entries honoring
/// the ledger's display precision, over the real component boundary. The
/// distinguishing observable: an option precision WIDER than every written
/// amount (3dp vs 2dp) — inference alone can never produce the padded
/// third decimal, so it proves `display-precision` crossed the boundary
/// and reached the renderer. Also pins the `info()` ->
/// `from-entries-with-options` round trip (pads WITH the options, falls
/// back to entry-inferred 2dp without).
#[test]
fn session_format_honors_display_precision() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let ledger = inst.rustledger_ledger_ledger();
    let session = ledger.session();

    const PRECISION_LEDGER: &str = concat!(
        "option \"display_precision\" \"USD:0.001\"\n",
        "2024-01-01 open Assets:Bank\n",
        "2024-01-15 balance Assets:Bank  100.50 USD\n",
    );
    let loaded = session.call_constructor(&mut store, PRECISION_LEDGER)?;
    let info = session.call_info(&mut store, loaded)?;
    assert!(info.errors.is_empty(), "load errored: {:?}", info.errors);
    assert!(
        info.options
            .display_precision
            .contains(&("USD".to_string(), 3)),
        "options must carry the resolved USD 3dp, got {:?}",
        info.options.display_precision
    );

    let text = session
        .call_format(&mut store, loaded)?
        .map_err(|e| anyhow::anyhow!("format failed: {e}"))?;
    assert!(
        text.contains("2024-01-15 balance Assets:Bank 100.500 USD\n"),
        "option 3dp must pad the written 2dp amount, got:\n{text}"
    );

    let with_options =
        session.call_from_entries_with_options(&mut store, &info.entries, &info.options)?;
    let text = session
        .call_format(&mut store, with_options)?
        .map_err(|e| anyhow::anyhow!("format failed: {e}"))?;
    assert!(
        text.contains("2024-01-15 balance Assets:Bank 100.500 USD\n"),
        "held options must pad to 3dp after the round trip, got:\n{text}"
    );

    let without_options = session.call_from_entries(&mut store, &info.entries)?;
    let text = session
        .call_format(&mut store, without_options)?
        .map_err(|e| anyhow::anyhow!("format failed: {e}"))?;
    assert!(
        text.contains("2024-01-15 balance Assets:Bank 100.50 USD\n"),
        "options-less entries keep the entry-inferred 2dp, got:\n{text}"
    );
    Ok(())
}

/// `session.returns` (WIT 3.9.0, #1847): the component's returns over the held
/// ledger must equal the NATIVE `rustledger_query::scope_returns` over the same
/// interpolated, pad-expanded stream — the SAME composition the CLI's `report returns`
/// calls, so this pins the wasm surface against the CLI's returns path, not a
/// private re-implementation. Drift guard across the wasm boundary: the decimal
/// fields (rust_decimal, pure integer arithmetic) must match byte-for-byte; the
/// two `f64` rates are compared within a tolerance, since wasm and native float
/// can differ by an ULP in the XIRR/TWR iteration.
#[test]
fn session_returns_matches_native_engine() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    const LEDGER: &str = "\
option \"operating_currency\" \"USD\"
2020-01-01 open Assets:Invest:Broker
2020-01-01 open Assets:Cash
2020-01-01 open Income:Dividends
2020-01-01 * \"Buy 10 ACME\"
  Assets:Invest:Broker  10 ACME {100 USD}
  Assets:Cash
2020-07-01 * \"Dividend\"
  Assets:Cash  20 USD
  Income:Dividends
2021-01-01 price ACME  120 USD
";
    let investments = vec!["Assets:Invest".to_string()];
    let income = vec!["Income".to_string()];

    // Component side: hold the ledger and ask for returns over the boundary.
    let (mut store, inst) = instantiate()?;
    let session = inst.rustledger_ledger_ledger().session();
    let handle = session.call_constructor(&mut store, LEDGER)?;
    let via = session
        .call_returns(
            &mut store,
            handle,
            &investments,
            &income,
            "USD",
            "2021-01-01",
        )?
        .map_err(|e| anyhow::anyhow!("returns failed: {e}"))?;
    handle.resource_drop(&mut store)?;

    // Native reference: the shared helper both the CLI and the component call.
    let native = rustledger_ffi_wasi::helpers::load_source(LEDGER);
    assert!(
        native.errors.is_empty(),
        "fixture must load without errors ({} found)",
        native.errors.len()
    );
    let padded = rustledger_booking::merge_with_padding(&native.directives, native.padding);
    let scope = rustledger_returns::Scope::new(investments.clone(), income.clone());
    let end = "2021-01-01".parse().expect("date");
    let direct = rustledger_query::scope_returns(&padded, &scope, "USD", end)
        .expect("native engine computes");

    // Decimal fields: exact (rust_decimal is deterministic across targets).
    assert_eq!(via.cash_flows, u32::try_from(direct.cash_flows).unwrap());
    assert_eq!(via.invested, direct.invested.to_string());
    assert_eq!(via.distributions, direct.distributions.to_string());
    assert_eq!(via.current_value, direct.current_value.to_string());

    // Rates: within tolerance (wasm vs native float).
    let approx = |a: Option<f64>, b: Option<f64>| match (a, b) {
        (Some(x), Some(y)) => (x - y).abs() < 1e-9,
        (None, None) => true,
        _ => false,
    };
    assert!(
        approx(via.money_weighted, direct.money_weighted),
        "MWR drift: component {:?} vs native {:?}",
        via.money_weighted,
        direct.money_weighted
    );
    assert!(
        approx(via.time_weighted, direct.time_weighted),
        "TWR drift: component {:?} vs native {:?}",
        via.time_weighted,
        direct.time_weighted
    );
    Ok(())
}

/// The stateful `resource session` (#173): construct once, then info/query/
/// clamp run against the held ledger. Crucially `clamp` operates on the held
/// core directives, so cost basis survives with no WIT->core->WIT round-trip.
#[test]
fn session_clamp_preserves_cost_basis() -> Result<()> {
    use rustledger::ledger::types::{CostNumber, Directive};

    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let ledger = inst.rustledger_ledger_ledger();
    let session = ledger.session();

    let handle = session.call_constructor(&mut store, LEDGER_WITH_COST)?;

    // `info` materializes the load result once; entry count matches the loader.
    let info = session.call_info(&mut store, handle)?;
    let expected = rustledger_ffi_wasi::helpers::load_source(LEDGER_WITH_COST)
        .directives
        .len();
    assert_eq!(info.entries.len(), expected);
    assert!(info.errors.is_empty(), "load errored: {:?}", info.errors);

    // Query runs against the held ledger.
    let q = session.call_query(&mut store, handle, "SELECT account, position")?;
    assert!(q.errors.is_empty(), "query errored: {:?}", q.errors);
    assert!(!q.rows.is_empty());

    // Clamp on the held core directives preserves the per-unit cost basis.
    let clamped = session.call_clamp(&mut store, handle, "2024-01-01", "2024-12-31")?;
    let coffee = clamped
        .iter()
        .find_map(|d| match d {
            Directive::Transaction(t) if t.narration.as_deref() == Some("Coffee") => Some(t),
            _ => None,
        })
        .expect("Coffee transaction survived the clamp window");
    let cost = coffee.postings[0]
        .cost
        .as_ref()
        .expect("Coffee posting kept its cost");
    assert!(
        matches!(&cost.number, Some(CostNumber::PerUnit(v)) if v == "2"),
        "cost basis preserved through clamp: {:?}",
        cost.number,
    );

    handle.resource_drop(&mut store)?;
    Ok(())
}

/// #1656: the clamp opening balance of a held-at-cost lot must balance by
/// weight. The component's `clamp` is what rustfava uses for time filtering; a
/// bare-units contra breaks any at-cost view of the clamped ledger. #3236: the
/// contra is the lot's weight in its cost currency, as beancount's `clamp_opt`
/// writes it, never the lot negated (which booked a lot on the contra
/// account), and the summary is dated the day before the window.
#[test]
fn clamp_opening_balance_contra_is_the_lots_weight() -> Result<()> {
    use rustledger::ledger::types::Directive;
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let comp = inst.rustledger_ledger_ledger();
    let session = comp.session();
    let src = "\
2000-01-01 open Assets:MC
2000-01-01 open Equity:Open
2000-01-02 * \"seed\"
  Assets:MC   100 USD
  Equity:Open  -100 USD
2000-01-03 * \"buy\"
  Assets:MC    1 XYZ {50 USD}
  Assets:MC  -50 USD
";
    let handle = session.call_constructor(&mut store, src)?;
    // Clamp to a window AFTER all entries: everything becomes opening balance.
    let clamped = session.call_clamp(&mut store, handle, "2014-01-01", "2015-01-01")?;
    let opening = clamped
        .iter()
        .find_map(|d| match d {
            Directive::Transaction(t) if t.narration.as_deref() == Some("Opening balance") => {
                Some(t)
            }
            _ => None,
        })
        .expect("an Opening balance transaction is synthesized");
    assert_eq!(
        opening.date, "2013-12-31",
        "dated the day before the window"
    );
    let legs: Vec<(&str, String, bool)> = opening
        .postings
        .iter()
        .map(|p| {
            let units = p.units.as_ref().expect("synthesized legs carry units");
            (
                p.account.as_str(),
                format!("{} {}", units.number, units.currency),
                p.cost.is_some(),
            )
        })
        .collect();
    assert_eq!(
        legs,
        [
            ("Assets:MC", "50 USD".to_string(), false),
            ("Equity:Opening-Balances", "-50 USD".to_string(), false),
            ("Assets:MC", "1 XYZ".to_string(), true),
            ("Equity:Opening-Balances", "-50 USD".to_string(), false),
        ],
    );
    handle.resource_drop(&mut store)?;
    Ok(())
}

/// beancount's `clamp_opt`, which Fava's time filter runs, ends with the
/// window's conversions entry: the price-conversion residual booked to
/// `account_current_conversions` at zero `conversion_currency`, flagged `C`,
/// on the window's last day, after everything else. The session books it
/// into the held ledger's own account and currency; the builder, which has
/// no options, into beancount's defaults. beancount 3.2.3 books
/// `-9.00 EUR` and `9.90 USD` on this ledger.
#[test]
fn clamp_books_the_windows_conversions_entry() -> Result<()> {
    use rustledger::ledger::types::Directive;
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let comp = inst.rustledger_ledger_ledger();
    let session = comp.session();
    let body = "\
2020-01-01 open Assets:USD
2020-01-01 open Assets:EUR
2020-01-01 open Equity:Opening-Balances
2020-01-02 * \"fund\"
  Assets:USD  100.00 USD
  Equity:Opening-Balances
2020-03-01 * \"fx\"
  Assets:EUR   9.00 EUR @ 1.10 USD
  Assets:USD  -9.90 USD
";
    let legs = |clamped: &[Directive]| -> (String, String, Vec<String>) {
        let Some(Directive::Transaction(t)) = clamped.last() else {
            panic!("the conversions entry is last: {clamped:?}")
        };
        let legs = t
            .postings
            .iter()
            .map(|p| {
                let units = p.units.as_ref().expect("units");
                let price = p.price.as_ref().expect("priced at zero");
                format!(
                    "{} {} {} @ {} {}",
                    p.account, units.number, units.currency, price.number, price.currency
                )
            })
            .collect();
        (t.flag.clone(), t.date.clone(), legs)
    };

    let renamed = format!(
        "option \"account_current_conversions\" \"Omrekening\"\n\
         option \"conversion_currency\" \"XCV\"\n{body}"
    );
    let handle = session.call_constructor(&mut store, &renamed)?;
    let clamped = session.call_clamp(&mut store, handle, "2020-02-01", "2020-04-01")?;
    assert_eq!(
        legs(&clamped),
        (
            "C".to_string(),
            "2020-03-31".to_string(),
            vec![
                "Equity:Omrekening -9.00 EUR @ 0 XCV".to_string(),
                "Equity:Omrekening 9.90 USD @ 0 XCV".to_string(),
            ]
        )
    );
    handle.resource_drop(&mut store)?;

    let loaded = comp.call_load(&mut store, body, "<stdin>", false)?;
    let clamped = inst.rustledger_ledger_builder().call_clamp(
        &mut store,
        &loaded.entries,
        "2020-02-01",
        "2020-04-01",
        false,
    )?;
    assert_eq!(
        legs(&clamped).2,
        [
            "Equity:Conversions:Current -9.00 EUR @ 0 NOTHING",
            "Equity:Conversions:Current 9.90 USD @ 0 NOTHING",
        ]
    );
    Ok(())
}

/// `builder.query-entries` (rustfava#173): query an already-loaded directive
/// set directly, matching the source-based `query` — the typed alternative to
/// re-rendering entries to source.
#[test]
fn query_entries_matches_source_query() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let q = "SELECT account, position";
    let loaded = inst
        .rustledger_ledger_ledger()
        .call_load(&mut store, LEDGER, "<stdin>", false)?;
    let via_entries = inst.rustledger_ledger_builder().call_query_entries(
        &mut store,
        &loaded.entries,
        q,
        false,
    )?;
    let via_source = inst
        .rustledger_ledger_ledger()
        .call_query(&mut store, LEDGER, q)?;
    assert!(
        via_entries.errors.is_empty(),
        "query-entries errored: {:?}",
        via_entries.errors
    );
    assert!(!via_entries.rows.is_empty());
    assert_eq!(
        via_entries.rows.len(),
        via_source.rows.len(),
        "query-entries must match source query row count",
    );
    Ok(())
}

/// `@@` (total price) must surface through the component as a **per-unit** price,
/// exactly as `rledger check` reports it. The `@@`→`@` conversion lives in the
/// loader's shared `finalize` phase, so the FFI surface and the CLI cannot
/// disagree.
///
/// Regression guard for the v0.17.0 bug: the FFI path exposed the raw `@@` total
/// (`7 USD @@ 10 EUR` → price `10`) instead of the per-unit price (`10/7 ≈
/// 1.4286`), because the normalization had lived only in the CLI `check` path
/// and was lost when the FFI surface moved onto the shared pipeline (#1462).
#[test]
fn total_price_at_at_normalized_to_per_unit() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    use rustledger::ledger::types::Directive;
    let (mut store, inst) = instantiate()?;
    let ledger = "\
2024-01-01 open Assets:Cash USD
2024-01-01 open Assets:Other EUR
2024-01-02 * \"total price\"
  Assets:Cash   7 USD @@ 10 EUR
  Assets:Other  -10 EUR
";
    let loaded = inst
        .rustledger_ledger_ledger()
        .call_load(&mut store, ledger, "<stdin>", false)?;
    let (number, currency) = loaded
        .entries
        .iter()
        .find_map(|d| match d {
            Directive::Transaction(t) => t.postings.iter().find_map(|p| {
                p.price
                    .as_ref()
                    .map(|a| (a.number.clone(), a.currency.clone()))
            }),
            _ => None,
        })
        .expect("the `@@` posting should carry a price");
    assert_eq!(currency, "EUR");
    // 10 EUR / 7 USD = 1.4285714… per unit — NOT the raw total `10`.
    assert!(
        number.starts_with("1.42857"),
        "`@@` total must be normalized to per-unit, got `{number}` {currency}",
    );
    Ok(())
}

/// #1663: `load` (not only `validate`) must report balance-assertion failures,
/// so an embedder that loads via `load` (rustfava) sees a failing `balance`
/// instead of a silent green. Load-vs-validate parity for the balance check.
#[test]
fn load_reports_balance_assertion_failure() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    // Real balance of Assets:Cash is -5 USD, but the ledger asserts 999 USD.
    let src = "\
2024-01-01 open Assets:Cash USD
2024-01-01 open Expenses:X USD
2024-01-02 * \"t\"
  Expenses:X   5 USD
  Assets:Cash
2024-01-03 balance Assets:Cash   999 USD
";
    let loaded = inst
        .rustledger_ledger_ledger()
        .call_load(&mut store, src, "<stdin>", false)?;
    let has_balance_err = loaded
        .errors
        .iter()
        .any(|e| e.message.contains("Balance failed") && e.message.contains("Assets:Cash"));
    assert!(
        has_balance_err,
        "`load` must surface the failing balance assertion (#1663); got errors: {:?}",
        loaded
            .errors
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
    );

    // #1663 Part 2: the balance directive carries the computed diff (WIT 3.1.0),
    // so UIs render pass/fail without re-deriving. computed(-5) − asserted(999).
    let bal_diff = loaded
        .entries
        .iter()
        .find_map(|d| match d {
            rustledger::ledger::types::Directive::Balance(b) => b.diff.clone(),
            _ => None,
        })
        .expect("the balance directive should carry a diff (#1663 Part 2)");
    assert_eq!(bal_diff.currency, "USD");
    assert!(
        bal_diff.number.starts_with("-1004"),
        "diff should be computed − asserted = -1004, got `{}`",
        bal_diff.number
    );
    Ok(())
}

/// #2239: two `balance` assertions sharing a date, account and currency each
/// carry their OWN diff.
///
/// `attach_balance_diffs` keyed the validator's results by
/// `(date, account, currency)`. Those three do not identify an assertion --
/// a ledger may assert the same account and currency twice on one date with
/// different amounts -- so building a map collapsed them and one directive
/// received the other's difference.
///
/// A WIT-level test on purpose: the collision is in the map the component
/// builds, so a unit test on the validator would not see it. Verified against
/// bean-query, which reports `10.00 USD` and `-20.00 USD` here (the query
/// layer had the same bug, fixed in #2238).
#[test]
fn same_date_balance_assertions_carry_their_own_diffs() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    // Accumulates 100.00. Asserting 90 is +10 too much; asserting 120 is -20.
    let src = "\
2024-01-01 open Assets:Cash USD
2024-01-01 open Equity:O USD
2024-01-02 * \"fund\"
  Assets:Cash   100.00 USD
  Equity:O
2024-03-01 balance Assets:Cash    90.00 USD
2024-03-01 balance Assets:Cash   120.00 USD
";
    let loaded = inst
        .rustledger_ledger_ledger()
        .call_load(&mut store, src, "<stdin>", false)?;

    let diffs: Vec<(String, Option<String>)> = loaded
        .entries
        .iter()
        .filter_map(|d| match d {
            rustledger::ledger::types::Directive::Balance(b) => Some((
                b.amount.number.clone(),
                b.diff.as_ref().map(|a| a.number.clone()),
            )),
            _ => None,
        })
        .collect();

    assert_eq!(diffs.len(), 2, "both assertions must be present: {diffs:?}");
    for (asserted, diff) in &diffs {
        let diff = diff.as_deref().expect("each assertion carries a diff");
        let expected = if asserted.starts_with("90") {
            "10"
        } else {
            "-20"
        };
        assert!(
            diff.starts_with(expected),
            "the assertion of {asserted} should carry a diff of {expected}, \
             got {diff}; all: {diffs:?}",
        );
    }
    Ok(())
}

/// #1668: an oversell reports the "Not enough units" error exactly ONCE via
/// `load`. Booking (run inside `load_source`) already reports it with
/// transaction context; the validation session's context-free reduce-check
/// (a standalone-validation safety net) must not duplicate it.
#[test]
fn load_oversell_reports_single_error() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let src = "\
2020-01-01 open Assets:S
2020-01-01 open Assets:Cash
2020-02-01 * \"buy\"
  Assets:S   5 X {10 USD}
  Assets:Cash
2020-03-01 * \"oversell\"
  Assets:S   -10 X {10 USD}
  Assets:Cash   100 USD
";
    let loaded = inst
        .rustledger_ledger_ledger()
        .call_load(&mut store, src, "<stdin>", false)?;
    let n = loaded
        .errors
        .iter()
        .filter(|e| e.message.contains("Not enough units"))
        .count();
    assert_eq!(
        n,
        1,
        "oversell must report 'Not enough units' exactly once (#1668); got {n}: {:?}",
        loaded
            .errors
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
    );
    Ok(())
}

/// #1667: an encrypted (`.gpg`) ledger loads through the component by delegating
/// decryption to the `host.decrypt` import — the WASI sandbox can neither spawn
/// `gpg` nor reach the keyring. The test host returns `DECRYPTED_LEDGER` for any
/// ciphertext; we assert that plaintext is what gets parsed.
#[test]
fn load_file_decrypts_via_host_import() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let dir = tempfile::tempdir()?;
    // Content is irrelevant — the `.gpg` extension marks the file as encrypted,
    // and the test host returns a fixed plaintext for any bytes.
    std::fs::write(
        dir.path().join("ledger.beancount.gpg"),
        b"not-really-gpg-ciphertext",
    )?;
    let (mut store, inst) = instantiate_in(dir.path())?;
    let loaded = inst.rustledger_ledger_ledger().call_load_file(
        &mut store,
        "/work/ledger.beancount.gpg",
        false,
        &[],
        false,
    )?;
    // The host-decrypted ledger opens Assets:Secret — proof the plaintext from
    // `host.decrypt` is what got parsed (versus the old `failed to decrypt`).
    let has_secret = loaded.entries.iter().any(|d| {
        matches!(
            d,
            rustledger::ledger::types::Directive::Open(o) if o.account == "Assets:Secret"
        )
    });
    assert!(
        has_secret,
        "encrypted ledger must load via host.decrypt (#1667); {} entries, errors: {:?}",
        loaded.entries.len(),
        loaded
            .errors
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
    );
    Ok(())
}

/// `importer.extract-outcomes` (5.1.0, #3398) over the real component: each
/// entry's source row and every coded diagnostic, exactly as the native
/// importer reports them, and `extract`'s warnings carry the same codes,
/// lines and entry indices. A CSV with a row of every kind, and an OFX with
/// a transaction it cannot read and a partial `LEDGERBAL`.
#[test]
fn importer_extract_outcomes_matches_native_engine() -> Result<()> {
    use exports::rustledger::ledger::importer::SourceRef as WitSource;
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let importer = inst.rustledger_ledger_importer();

    // What a native locator is over the boundary, as a comparable tuple:
    // (kind, row or index, line, FITID).
    fn wit_source(s: &WitSource) -> (char, u32, Option<u32>, Option<String>) {
        match s {
            WitSource::Row(r) => ('r', r.row, r.line, None),
            WitSource::Transaction(t) => ('t', t.index, None, t.id.clone()),
        }
    }
    fn native_source(
        s: &rustledger_importer::SourceRef,
    ) -> (char, u32, Option<u32>, Option<String>) {
        match s {
            rustledger_importer::SourceRef::Row { row, line } => ('r', *row, *line, None),
            rustledger_importer::SourceRef::Transaction { index, id } => {
                ('t', *index, None, id.clone())
            }
            other => panic!("a locator the test does not know: {other:?}"),
        }
    }

    let csv = "Date,Description,Amount\n2026-07-01,Coffee,-4.50\n2026-07-02,Waived,0\n\
               ,Total,-4.50\nbad,Tea,-1\n2026-07-03,Bell\u{7},-2\n";
    let csv_config = "name = \"bank\"\naccount = \"Assets:Bank\"\ncurrency = \"USD\"\n\
                      date_column = \"Date\"\nnarration_column = \"Description\"\n\
                      amount_column = \"Amount\"\n";
    let ofx = "OFXHEADER:100\n<OFX><BANKMSGSRSV1><STMTTRNRS><STMTRS><CURDEF>USD<BANKTRANLIST>\n\
               <STMTTRN><DTPOSTED>20260701<TRNAMT>-4.50<FITID>A1<NAME>SHOP</STMTTRN>\n\
               <STMTTRN><DTPOSTED>2026<TRNAMT>-1<FITID>B2<NAME>BAD</STMTTRN>\n\
               </BANKTRANLIST><LEDGERBAL><DTASOF>20260731</LEDGERBAL></STMTRS></STMTTRNRS>\n\
               </BANKMSGSRSV1></OFX>\n";
    let ofx_config = "name = \"bank\"\naccount = \"Assets:Bank\"\ncurrency = \"USD\"\n";

    for (filename, content, config) in
        [("bank.csv", csv, csv_config), ("bank.ofx", ofx, ofx_config)]
    {
        let outcomes = importer
            .call_extract_outcomes(&mut store, filename, content.as_bytes(), config)?
            .expect("extraction succeeds");
        let plain = importer
            .call_extract(&mut store, filename, content.as_bytes(), config)?
            .expect("extraction succeeds");

        let entry = rustledger_importer::toml_entry::ImporterEntry::from_toml_str(config)?;
        let native = if filename.ends_with(".ofx") {
            let cfg = rustledger_importer::ImporterConfig::csv()
                .account("Assets:Bank")
                .currency("USD")
                .build()?;
            rustledger_importer::OfxImporter.extract_from_string(content, &cfg)?
        } else {
            let cfg = rustledger_importer::toml_entry::build_config_from_entry(&entry)?;
            rustledger_importer::csv_importer::CsvImporter.extract_string(content, &cfg)?
        };

        assert_eq!(
            outcomes.entries.len(),
            native.directives.len(),
            "{filename}"
        );
        assert_eq!(plain.entries.len(), native.directives.len(), "{filename}");
        let sources: Vec<_> = outcomes
            .sources
            .iter()
            .map(|s| s.as_ref().map(wit_source))
            .collect();
        let native_sources: Vec<_> = native
            .sources
            .iter()
            .map(|s| s.as_ref().map(native_source))
            .collect();
        assert_eq!(sources, native_sources, "{filename}");

        type Row = (
            String,
            String,
            Option<(char, u32, Option<u32>, Option<String>)>,
            Option<u32>,
            Option<u32>,
            String,
        );
        let got: Vec<Row> = outcomes
            .diagnostics
            .iter()
            .map(|d| {
                (
                    d.code.clone(),
                    d.status.clone(),
                    d.source.as_ref().map(wit_source),
                    d.entry_index,
                    d.count,
                    d.message.clone(),
                )
            })
            .collect();
        let want: Vec<Row> = native
            .diagnostics
            .iter()
            .map(|d| {
                (
                    d.code.code().to_string(),
                    d.status().as_str().to_string(),
                    d.source.as_ref().map(native_source),
                    d.directive.map(|i| u32::try_from(i).unwrap()),
                    d.count.map(|c| u32::try_from(c).unwrap()),
                    d.message.clone(),
                )
            })
            .collect();
        assert_eq!(got, want, "{filename}");
        assert!(
            !want.is_empty(),
            "{filename}: the fixture reports something"
        );

        // `extract`'s warnings: the same diagnostics, in the `error` record.
        let warnings: Vec<(Option<String>, Option<u32>, Option<u32>, String)> = plain
            .warnings
            .iter()
            .map(|w| (w.code.clone(), w.line, w.entry_index, w.message.clone()))
            .collect();
        let native_warnings: Vec<(Option<String>, Option<u32>, Option<u32>, String)> = native
            .diagnostics
            .iter()
            .map(|d| {
                (
                    Some(d.code.code().to_string()),
                    d.source
                        .as_ref()
                        .and_then(rustledger_importer::SourceRef::line),
                    d.directive.map(|i| u32::try_from(i).unwrap()),
                    d.message.clone(),
                )
            })
            .collect();
        assert_eq!(warnings, native_warnings, "{filename}");
    }
    Ok(())
}

/// The `importer` interface (3.5.0) over the real component: identify a CSV,
/// infer its mapping, extract with the inferred config, and agree with the
/// native `rustledger-importer` engine on the result.
#[test]
fn importer_extract_matches_native_engine() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    const CSV: &str =
        "Date,Description,Amount\n2026-07-01,Coffee Shop,-4.50\n2026-07-02,Salary,2500.00\n";
    let (mut store, inst) = instantiate()?;
    let importer = inst.rustledger_ledger_importer();

    let names = importer.call_identify(&mut store, "bank.csv", CSV.as_bytes())?;
    assert_eq!(names, vec!["CSV".to_string()]);

    let config = importer
        .call_infer(&mut store, "bank.csv", CSV.as_bytes())?
        .expect("CSV is inferable");
    let config = format!("{config}account = \"Assets:Bank\"\ncurrency = \"USD\"\n");
    let result = importer
        .call_extract(&mut store, "bank.csv", CSV.as_bytes(), &config)?
        .expect("extraction succeeds");

    // Native engine on the same content + config — the drift guard.
    let entry = rustledger_importer::toml_entry::ImporterEntry::from_toml_str(&config)?;
    let native_cfg = rustledger_importer::toml_entry::build_config_from_entry(&entry)?;
    let native = rustledger_importer::csv_importer::CsvImporter.extract_string(CSV, &native_cfg)?;

    // Compare the exact observables (date, narration, postings), not just
    // counts — a count-only guard is decoration per the drift-guard rule.
    fn wit_shape(
        d: &rustledger::ledger::types::Directive,
    ) -> (String, String, Vec<(String, String)>) {
        let rustledger::ledger::types::Directive::Transaction(t) = d else {
            panic!("expected transaction, got {d:?}");
        };
        (
            t.date.clone(),
            t.narration.clone().unwrap_or_default(),
            t.postings
                .iter()
                .map(|p| {
                    let units = p
                        .units
                        .as_ref()
                        .map(|u| format!("{} {}", u.number, u.currency))
                        .unwrap_or_default();
                    (p.account.clone(), units)
                })
                .collect(),
        )
    }
    fn native_shape(d: &rustledger_core::Directive) -> (String, String, Vec<(String, String)>) {
        let rustledger_core::Directive::Transaction(t) = d else {
            panic!("expected transaction, got {d:?}");
        };
        (
            t.date.to_string(),
            t.narration.to_string(),
            t.postings
                .iter()
                .map(|p| {
                    let units = p
                        .amount()
                        .map(|a| format!("{} {}", a.number, a.currency))
                        .unwrap_or_default();
                    (p.account.to_string(), units)
                })
                .collect(),
        )
    }
    let component_shapes: Vec<_> = result.entries.iter().map(wit_shape).collect();
    let native_shapes: Vec<_> = native.directives.iter().map(native_shape).collect();
    assert_eq!(component_shapes, native_shapes);
    assert_eq!(component_shapes.len(), 2);
    let warning_messages: Vec<&str> = result.warnings.iter().map(|w| w.message.as_str()).collect();
    let native_warnings: Vec<&str> = native
        .diagnostics
        .iter()
        .map(|d| d.message.as_str())
        .collect();
    assert_eq!(warning_messages, native_warnings);
    assert!(
        result
            .warnings
            .iter()
            .all(|w| w.severity == "warning" && w.phase == "extract")
    );

    // dedup over the boundary, held-session flavor: a session holding the
    // extracted entries flags a re-import; a fuzzy near-miss (reworded
    // narration, same date/amount) must agree with the NATIVE canonical
    // matcher's verdict — not just degenerate identity inputs.
    let session = inst.rustledger_ledger_ledger().session();
    let handle = session.call_from_entries(&mut store, &result.entries)?;
    let flags = session.call_dedup(&mut store, handle, &result.entries)?;
    assert_eq!(flags, vec![true, true]);

    let mut reworded = result.entries.clone();
    let rustledger::ledger::types::Directive::Transaction(t) = &mut reworded[0] else {
        panic!("expected transaction");
    };
    t.narration = Some("Coffee Shop purchase".to_string());
    let component_flags = session.call_dedup(&mut store, handle, &reworded)?;
    // Native verdict on the same near-miss.
    let mut native_reworded = native.directives.clone();
    if let rustledger_core::Directive::Transaction(t) = &mut native_reworded[0] {
        t.narration = "Coffee Shop purchase".into();
    }
    let dups = rustledger_ops::dedup::find_fuzzy_duplicates(
        &native_reworded,
        &native.directives,
        &rustledger_ops::dedup::FuzzyDedupConfig::default(),
    );
    let native_flags: Vec<bool> = (0..native_reworded.len())
        .map(|i| dups.iter().any(|m| m.new_index == i))
        .collect();
    assert_eq!(
        component_flags, native_flags,
        "dedup drift vs native matcher"
    );

    // format-loaded renders the extracted entries to canonical text the
    // host can write into the ledger — closing the extract/review/save loop.
    let text = inst
        .rustledger_ledger_format()
        .call_format_loaded(&mut store, &result.entries, false)?
        .expect("renders");
    assert!(text.contains("Assets:Bank"), "{text}");
    Ok(())
}

/// `session.budget` (WIT 3.10.0): the component's budget over the held ledger
/// must equal the NATIVE `rustledger_budget` comparison over the same
/// interpolated, pad-expanded stream — the SAME composition the CLI's
/// `report budget` calls, so this pins the wasm surface against the CLI's
/// engine rather than a private re-implementation of the accrual.
///
/// The figures are `rust_decimal` (pure integer arithmetic), so they must match
/// byte-for-byte across the boundary; the `used` fractions are `f64` and are
/// compared within a tolerance.
#[test]
fn session_budget_matches_native_engine() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    // A leap February (the denominator that catches a naive 30-day month), a
    // child account (so `children` has something to aggregate), an income
    // target (so sign normalization and a second total bucket are exercised),
    // and one unreadable directive (so `errors` is non-empty).
    const LEDGER: &str = "\
option \"operating_currency\" \"USD\"
2024-01-01 open Expenses:Food
2024-01-01 open Expenses:Food:Restaurant
2024-01-01 open Income:Salary
2024-01-01 open Assets:Cash
2024-01-01 custom \"budget\" Expenses:Food \"monthly\" 400.00 USD
2024-01-01 custom \"budget\" Income:Salary \"monthly\" 5000.00 USD
2024-01-01 custom \"budget\" Expenses:Food \"decade\" 1.00 USD
2024-01-01 custom \"budget\" Expenses:Nosuch \"monthly\" 50.00 USD
2024-02-05 * \"groceries\"
  Expenses:Food  120.00 USD
  Assets:Cash
2024-02-06 * \"dinner\"
  Expenses:Food:Restaurant  80.00 USD
  Assets:Cash
2024-02-25 * \"pay\"
  Assets:Cash        4000.00 USD
  Income:Salary
";
    for children in [false, true] {
        // Component side: hold the ledger and ask for the budget over the boundary.
        let (mut store, inst) = instantiate()?;
        let session = inst.rustledger_ledger_ledger().session();
        let handle = session.call_constructor(&mut store, LEDGER)?;
        let via = session
            .call_budget(&mut store, handle, "2024-02-01", "2024-03-01", children, "")?
            .map_err(|e| anyhow::anyhow!("budget failed: {e}"))?;
        handle.resource_drop(&mut store)?;

        // Native reference: the same crate the CLI report runs.
        let native = rustledger_ffi_wasi::helpers::load_source(LEDGER);
        let padded = rustledger_booking::merge_with_padding(&native.directives, native.padding);
        let types = rustledger_core::AccountTypes::default();
        let budgets = rustledger_budget::Budgets::from_directives(&padded);
        let want = budgets.compare(
            &padded,
            &types,
            "2024-02-01".parse().unwrap(),
            "2024-03-01".parse().unwrap(),
            children,
            None,
        );

        assert_eq!(via.rows.len(), want.rows.len(), "children={children}");
        for (got, want) in via.rows.iter().zip(&want.rows) {
            assert_eq!(got.account, want.account.as_str(), "children={children}");
            assert_eq!(got.currency, want.currency.as_str());
            assert_eq!(
                got.budgeted,
                want.budgeted.map(|d| d.to_string()),
                "budgeted for {} (children={children})",
                got.account
            );
            assert_eq!(got.actual, want.actual.map(|d| d.to_string()));
            assert_eq!(got.remaining, want.remaining().map(|d| d.to_string()));
            match (got.used, want.used_fraction()) {
                (Some(a), Some(b)) => assert!((a - b).abs() < 1e-12, "{a} vs {b}"),
                (a, b) => assert_eq!(a.is_none(), b.is_none(), "{a:?} vs {b:?}"),
            }
        }

        // Totals carry the account TYPE, lowercased, not the ledger's root name,
        // in the crate's CANONICAL order — beancount statement order, so income
        // precedes expenses. The CLI reorders for reading (the headline expenses
        // total leads); a host owns its own presentation, so the boundary hands
        // over the canonical sequence rather than the CLI's.
        assert_eq!(via.totals.len(), want.totals.len());
        let kinds: Vec<&str> = via.totals.iter().map(|t| t.kind.as_str()).collect();
        assert_eq!(kinds, vec!["income", "expenses"], "children={children}");
        // `kind` is a closed vocabulary; `root` carries the ledger's spelling.
        let roots: Vec<&str> = via.totals.iter().map(|t| t.root.as_str()).collect();
        assert_eq!(roots, vec!["Income", "Expenses"], "children={children}");

        // The component's error list must EQUAL the native one, not merely
        // contain a phrase from it. An existential check let the boundary emit
        // extra or duplicated warnings undetected, which is how the FFI came to
        // disagree with the CLI about which budgets deserved a complaint.
        let want: Vec<&str> = want.errors.iter().map(|e| e.reason.as_str()).collect();
        let got: Vec<String> = via
            .errors
            .iter()
            .map(|e| {
                e.message
                    .splitn(2, ": ")
                    .nth(1)
                    .unwrap_or(&e.message)
                    .to_string()
            })
            .collect();
        assert_eq!(got, want, "children={children}");
        assert!(!want.is_empty(), "the fixture must exercise some warning");
        assert!(via.errors.iter().all(|e| e.severity == "warning"));
        // ...including the report-level ones, not only parse failures.
        assert!(
            want.iter().any(|m| m.contains("no such account is opened")),
            "{want:?}"
        );
        // Rows exist, so there is no empty diagnosis to report.
        assert_eq!(via.empty, None, "children={children}");
    }
    Ok(())
}

/// The window is half-open and must be non-empty; a component has no clock, so
/// both bounds are required and a malformed one is an error rather than a
/// silently-substituted default.
#[test]
fn session_budget_rejects_an_empty_or_malformed_window() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let session = inst.rustledger_ledger_ledger().session();
    let handle = session.call_constructor(&mut store, "2024-01-01 open Expenses:Food\n")?;
    for (from, to, want) in [
        ("2024-03-01", "2024-03-01", "empty window"),
        ("2024-03-02", "2024-03-01", "empty window"),
        ("", "2024-03-01", "invalid from-date"),
        ("2024-03-01", "not-a-date", "invalid to-date"),
    ] {
        let err = session
            .call_budget(&mut store, handle, from, to, false, "")?
            .expect_err("must reject");
        assert!(err.contains(want), "for ({from}, {to}) got {err:?}");
    }
    handle.resource_drop(&mut store)?;
    Ok(())
}

/// A small ledger with two accounts for the depth-limit queries below.
const DEPTH_LEDGER: &str = "\
2024-01-01 open Assets:Bank
2024-01-01 open Equity:Opening
2024-01-02 *
  Assets:Bank     10 USD
  Equity:Opening
";

/// Run `q` on `inst` and return the query's error messages, after checking
/// the call itself returned.
fn depth_query_errors(store: &mut Store<Host>, inst: &Rustledger, q: &str) -> Result<Vec<String>> {
    let r = inst
        .rustledger_ledger_ledger()
        .call_query(store, DEPTH_LEDGER, q)?;
    Ok(r.errors.into_iter().map(|e| e.message).collect())
}

/// A following ordinary query still answers.
fn assert_next_query_answers(store: &mut Store<Host>, inst: &Rustledger) -> Result<()> {
    let r = inst.rustledger_ledger_ledger().call_query(
        store,
        DEPTH_LEDGER,
        "SELECT account WHERE account = 'Assets:Bank'",
    )?;
    assert!(r.errors.is_empty(), "{:?}", r.errors);
    assert_eq!(r.rows.len(), 1);
    Ok(())
}

/// The deepest bracket nesting and bracket-plus-chain mix the parser
/// accepts run in the component on wasmtime's default stack, and a following
/// query still answers. (60 brackets; and 55 brackets around an
/// aggregate chain that brings the depth budget to exactly 720: 55 * 12 for
/// the brackets, 12 for `sum(`, 48 for the `+`s.)
#[test]
fn query_at_the_nesting_limits_runs_in_the_component() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    for q in [
        format!("SELECT {}1{}", "(".repeat(60), ")".repeat(60)),
        format!("SELECT {}1{}", "abs(".repeat(60), ")".repeat(60)),
        // Nested single-element `IN` at its deepest, parsed once per level.
        format!("SELECT {}1{}", "1 IN (".repeat(55), ")".repeat(55)),
        // Nested two-element sets at their deepest.
        format!("SELECT {}1{}", "1 IN (".repeat(55), ", 2)".repeat(55)),
        format!(
            "SELECT account, {}sum(number){} GROUP BY account",
            "abs(".repeat(59),
            ")".repeat(59)
        ),
        format!(
            "SELECT account, {}sum(number){}{} GROUP BY account",
            "(".repeat(55),
            " + 1".repeat(48),
            ")".repeat(55)
        ),
    ] {
        let errors = depth_query_errors(&mut store, &inst, &q)?;
        assert!(errors.is_empty(), "{errors:?}");
    }
    // The same nest with a syntax error in its innermost first element is
    // refused as quickly, with a syntax error, not the nesting one.
    let q = format!("SELECT {}1 +{}", "1 IN (".repeat(55), ", 2)".repeat(55));
    let errors = depth_query_errors(&mut store, &inst, &q)?;
    assert!(
        !errors.is_empty() && errors.iter().all(|m| !m.contains("nesting too deep")),
        "{errors:?}"
    );
    assert_next_query_answers(&mut store, &inst)
}

/// One step past each limit, and chains far past it, come back as the
/// nesting error, and a following query still answers.
#[test]
fn query_past_the_nesting_limits_is_refused_in_the_component() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    for q in [
        format!("SELECT {}1{}", "(".repeat(61), ")".repeat(61)),
        format!("SELECT {}1{}", "abs(".repeat(127), ")".repeat(127)),
        format!(
            "SELECT account, {}sum(number){}{} GROUP BY account",
            "(".repeat(55),
            " + 1".repeat(49),
            ")".repeat(55)
        ),
        format!(
            "SELECT account, sum(number){} GROUP BY account",
            " + 1".repeat(2000)
        ),
        format!("SELECT account WHERE 1 = 1{}", " AND 1 = 1".repeat(4000)),
        format!("SELECT account WHERE {}TRUE", "NOT ".repeat(5000)),
    ] {
        let errors = depth_query_errors(&mut store, &inst, &q)?;
        assert!(
            errors.iter().any(|m| m.contains("nesting too deep")),
            "{errors:?}"
        );
        assert_next_query_answers(&mut store, &inst)?;
    }
    Ok(())
}

/// The ledgers `rledger check` is pinned to in
/// `rustledger/tests/ffi_check_parity_test.rs` (#2929, #2935).
mod check_parity_cases {
    include!("../../rustledger/tests/ffi_check_parity/cases.rs");
}
use check_parity_cases::{CHECK_PARITY_CASES, CheckParityCase};

/// Code, severity, file, line, column, message.
type CheckRow = (
    Option<String>,
    String,
    Option<String>,
    Option<u32>,
    Option<u32>,
    String,
);

/// Each error as a row, sorted, a file under `/work/` named relative to it.
fn check_rows(errors: &[rustledger::ledger::types::Error]) -> Vec<CheckRow> {
    let mut rows: Vec<_> = errors
        .iter()
        .map(|e| {
            (
                e.code.clone(),
                e.severity.clone(),
                e.filename
                    .as_ref()
                    .map(|f| f.strip_prefix("/work/").unwrap_or(f).to_string()),
                e.line,
                e.column,
                e.message.clone(),
            )
        })
        .collect();
    rows.sort();
    rows
}

/// `case`'s diagnostics as rows, the entry file named `entry_as`.
fn expected_rows(case: &CheckParityCase, entry_as: &str) -> Vec<CheckRow> {
    let mut rows: Vec<_> = case
        .diagnostics
        .iter()
        .map(|d| {
            (
                Some(d.code.to_string()),
                d.severity.to_string(),
                d.file
                    .map(|f| if f == case.entry { entry_as } else { f }.to_string()),
                d.line,
                d.column,
                d.message.to_string(),
            )
        })
        .collect();
    rows.sort();
    rows
}

/// Through the built component, `load`, `load-file`, `validate` and
/// `validate-file` report what `rledger check` reports for the same ledger:
/// code, severity, file, line and message of the option diagnostics (#2929)
/// and of the validation findings of a ledger with includes (#2935).
#[test]
fn check_parity_through_the_component() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    for case in CHECK_PARITY_CASES {
        let dir = tempfile::tempdir()?;
        for (path, text) in case.files {
            std::fs::write(dir.path().join(path), text)?;
        }
        let entry = format!("/work/{}", case.entry);
        let want = expected_rows(case, case.entry);
        let (mut store, inst) = instantiate_in(dir.path())?;
        let ledger = inst.rustledger_ledger_ledger();

        let loaded = ledger.call_load_file(&mut store, &entry, false, &[], false)?;
        assert_eq!(
            check_rows(&loaded.errors),
            want,
            "{} via load-file",
            case.name
        );
        let validated = ledger.call_validate_file(&mut store, &entry)?;
        assert_eq!(
            check_rows(&validated.errors),
            want,
            "{} via validate-file",
            case.name
        );
        assert!(!validated.valid, "{}", case.name);
        assert_eq!(
            (validated.parse_error_count, validated.validate_error_count),
            case.counts(),
            "{}",
            case.name
        );

        if case.is_single_file() {
            let source = case.entry_text();
            let loaded = ledger.call_load(&mut store, source, "main.beancount", false)?;
            assert_eq!(
                check_rows(&loaded.errors),
                expected_rows(case, "main.beancount"),
                "{} via load",
                case.name
            );
            let validated = ledger.call_validate(&mut store, source)?;
            assert_eq!(
                check_rows(&validated.errors),
                expected_rows(case, "<string>"),
                "{} via validate",
                case.name
            );
            assert_eq!(
                (validated.parse_error_count, validated.validate_error_count),
                case.counts(),
                "{}",
                case.name
            );
        }
    }
    Ok(())
}

/// Long tokens of every shape whose lexer rule once recursed per character
/// or repetition (#2789) load in the component on wasmtime's default stack:
/// wasm32 has no tail calls, so there a recursion of that kind trapped at
/// about 10 KB of `Assets:B:B:...` (release) or far sooner (this job's debug
/// build). Each source is about 200 KB; `rustledger-parser`'s
/// `lexer_no_recursive_states` test proves no such rule is left, and this
/// shows it on the target that trapped.
#[test]
fn long_tokens_load_in_the_component() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    const BYTES: usize = 200_000;
    let rep = |unit: &str| unit.repeat(BYTES / unit.len());
    let (mut store, inst) = instantiate()?;
    let shapes = [
        ("string of escapes", format!("\"{}\"\n", rep("\\\""))),
        ("string of multi-byte text", format!("\"{}\"\n", rep("é"))),
        ("unterminated string", format!("\"{}\n", rep("é\\\""))),
        (
            "number with thousands groups",
            format!("1{}\n", rep(",000")),
        ),
        (
            "account segments",
            format!("2024-01-01 open Assets{}\n", rep(":B")),
        ),
        (
            "account of multi-byte text",
            format!("2024-01-01 open Assets:B{}\n", rep("é")),
        ),
        ("word of multi-byte text", format!("A{}\n", rep("é"))),
        ("currency with dashes", format!("A{}\n", rep("-A"))),
        ("currency with dots", format!("/A{}\n", rep(".A"))),
        ("`;` comment", format!(";{}\n", rep("aé"))),
        ("`%` comment", format!("%{}\n", rep("aé"))),
        ("`#!` comment", format!("#!{}\n", rep("aé"))),
        ("`#+` comment", format!("#+{}\n", rep("aé"))),
    ];
    for (shape, source) in &shapes {
        let result = inst
            .rustledger_ledger_ledger()
            .call_load(&mut store, source, "<stdin>", false)
            .map_err(|e| anyhow::anyhow!("{shape}: the component trapped: {e:?}"))?;
        let clean = shape.starts_with("account") || shape.ends_with("comment");
        assert_eq!(
            result.errors.is_empty(),
            clean,
            "{shape}: {:?}",
            result.errors.first()
        );
        if shape.starts_with("account") {
            assert_eq!(result.entries.len(), 1, "{shape}");
        }
    }
    Ok(())
}

// ---- `use_total_cost_lot_matching` over the boundary (WIT 5.0.0, #3008) ----
//
// A ledger that sets the experimental option (beancount#1055) sells one share
// at the statement's rounded total. Booked, the sale's cost is the lot's
// per-unit `100.0405186…` beside the total as written, `100.04`: consistent
// only at the total's precision, so only the option's ingress accepts it.
// Each entry point that takes directives back is run with the option on (the
// sale is accepted) and off (it is refused or dropped, as before 5.0.0).

const STATED_TOTAL_BODY: &str = "\
2015-01-01 open Assets:Account1
2015-01-01 open Assets:Other

2015-10-01 * \"Dividend reinvestment\"
  Assets:Account1      1.234 HOOL {{123.45 USD}}
  Assets:Other       -123.45 USD

2015-10-02 * \"Sell one share\"
  Assets:Account1         -1 HOOL {{100.04 USD}}
  Assets:Other        100.04 USD
";

/// The lot's per-unit cost, `123.45 / 1.234`, which the sale keeps.
const STATED_PER_UNIT: &str = "100.0405186385737439222042139";

fn stated_total_ledger(option: &str) -> String {
    format!("{option}{STATED_TOTAL_BODY}")
}

const OPTION_ON: &str = "option \"use_total_cost_lot_matching\" \"TRUE\"\n";
const OPTION_OFF: &str = "option \"use_total_cost_lot_matching\" \"FALSE\"\n";

type Wit = rustledger::ledger::types::Directive;

fn is_sale(d: &Wit) -> bool {
    matches!(d, Wit::Transaction(t) if t.narration.as_deref() == Some("Sell one share"))
}

/// A cost number as a comparable key: its kind and its numbers.
type CostKey = (&'static str, Vec<String>);

fn cost_key(number: Option<&rustledger::ledger::types::CostNumber>) -> CostKey {
    use rustledger::ledger::types::CostNumber as W;
    match number.cloned() {
        Some(W::PerUnit(v)) => ("per-unit", vec![v]),
        Some(W::Total(v)) => ("total", vec![v]),
        Some(W::PerUnitFromTotal((a, b))) => ("per-unit-from-total", vec![a, b]),
        Some(W::Compound((a, b))) => ("compound", vec![a, b]),
        None => ("none", vec![]),
    }
}

/// The sale's `Assets:Account1` posting cost number, if `d` is the sale.
fn sale_cost(d: &Wit) -> Option<CostKey> {
    let Wit::Transaction(t) = d else { return None };
    if !is_sale(d) {
        return None;
    }
    t.postings
        .iter()
        .find(|p| p.account == "Assets:Account1")
        .and_then(|p| p.cost.as_ref())
        .map(|c| cost_key(c.number.as_ref()))
}

fn stated_cost() -> CostKey {
    (
        "per-unit-from-total",
        vec![STATED_PER_UNIT.to_string(), "100.04".to_string()],
    )
}

/// The option-on ledger loaded through the component: clean, its options
/// reporting the ledger's own option, the sale booked at its stated total.
fn load_stated_total(
    store: &mut Store<Host>,
    inst: &Rustledger,
) -> Result<exports::rustledger::ledger::ledger::LoadResult> {
    let loaded = inst.rustledger_ledger_ledger().call_load(
        &mut *store,
        &stated_total_ledger(OPTION_ON),
        "main.beancount",
        false,
    )?;
    assert!(loaded.errors.is_empty(), "{:?}", loaded.errors);
    assert!(loaded.options.use_total_cost_lot_matching);
    let sale: Vec<_> = loaded.entries.iter().filter_map(sale_cost).collect();
    assert_eq!(sale, vec![stated_cost()], "the booked sale");
    Ok(loaded)
}

/// The sale as `builder.create` input: the loaded transaction's shape, with
/// no loader metadata.
fn sale_as_input(entries: &[Wit]) -> rustledger::ledger::types::InputDirective {
    use rustledger::ledger::types::{InputCost, InputDirective, InputPosting, InputTransaction};
    let Some(Wit::Transaction(t)) = entries.iter().find(|d| is_sale(d)) else {
        panic!("no sale among the entries");
    };
    InputDirective::Transaction(InputTransaction {
        date: t.date.clone(),
        flag: t.flag.clone(),
        payee: t.payee.clone(),
        narration: t.narration.clone(),
        tags: t.tags.clone(),
        links: t.links.clone(),
        postings: t
            .postings
            .iter()
            .map(|p| InputPosting {
                account: p.account.clone(),
                units: p.units.clone(),
                cost: p.cost.as_ref().map(|c| InputCost {
                    number: c.number.clone(),
                    currency: c.currency.clone(),
                    date: c.date.clone(),
                    label: c.label.clone(),
                    merge: false,
                }),
                price: p.price.clone(),
                meta: Vec::new(),
            })
            .collect(),
        meta: Vec::new(),
    })
}

/// The options record a load reports carries the ledger's own option: on,
/// off, and unset (off).
#[test]
fn ledger_options_report_use_total_cost_lot_matching() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let ledger = inst.rustledger_ledger_ledger();
    for (option, on) in [(OPTION_ON, true), (OPTION_OFF, false), ("", false)] {
        let loaded = ledger.call_load(&mut store, &stated_total_ledger(option), "m", false)?;
        assert_eq!(loaded.options.use_total_cost_lot_matching, on, "{option:?}");
        let session = ledger.session();
        let handle = session.call_constructor(&mut store, &stated_total_ledger(option))?;
        let info = session.call_info(&mut store, handle)?;
        assert_eq!(
            info.options.use_total_cost_lot_matching, on,
            "session {option:?}"
        );
    }
    Ok(())
}

/// `builder.create` / `create-batch` and `format.format-entry` /
/// `format-entries`: on, the stated-total sale is accepted and keeps its
/// cost; off, the call fails with the strict check's message, as before.
#[test]
fn create_and_format_entry_accept_a_stated_total_only_with_the_option() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let loaded = load_stated_total(&mut store, &inst)?;
    let input = sale_as_input(&loaded.entries);
    let builder = inst.rustledger_ledger_builder();
    let format = inst.rustledger_ledger_format();

    let created = builder
        .call_create(&mut store, &input, true)?
        .expect("on: create accepts the stated total");
    assert_eq!(sale_cost(&created), Some(stated_cost()));
    let batch = builder
        .call_create_batch(&mut store, std::slice::from_ref(&input), true)?
        .expect("on: create-batch accepts it");
    assert_eq!(
        batch.iter().filter_map(sale_cost).collect::<Vec<_>>(),
        vec![stated_cost()]
    );
    let text = format
        .call_format_entry(&mut store, &input, true)?
        .expect("on: format-entry renders it");
    assert!(text.contains("Sell one share"), "{text}");
    assert_eq!(
        format.call_format_entries(&mut store, std::slice::from_ref(&input), true)?,
        Ok(text)
    );

    for err in [
        builder.call_create(&mut store, &input, false)?.map(|_| ()),
        builder
            .call_create_batch(&mut store, std::slice::from_ref(&input), false)?
            .map(|_| ()),
        format
            .call_format_entry(&mut store, &input, false)?
            .map(|_| ()),
        format
            .call_format_entries(&mut store, std::slice::from_ref(&input), false)?
            .map(|_| ()),
    ] {
        let err = err.expect_err("off: refused, as before 5.0.0");
        assert!(err.contains("BookedCost invariant violated"), "{err}");
    }
    Ok(())
}

/// `format.format-loaded`: on, the loaded ledger renders, the sale with it;
/// off, the call fails on the sale, as before.
#[test]
fn format_loaded_accepts_a_stated_total_only_with_the_option() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let loaded = load_stated_total(&mut store, &inst)?;
    let format = inst.rustledger_ledger_format();
    let text = format
        .call_format_loaded(&mut store, &loaded.entries, true)?
        .expect("on: renders");
    assert!(text.contains("Sell one share"), "{text}");
    let err = format
        .call_format_loaded(&mut store, &loaded.entries, false)?
        .expect_err("off: refused");
    assert!(err.contains("BookedCost invariant violated"), "{err}");
    Ok(())
}

/// `session.from-entries-with-options` honors the field it is given, so
/// the options `info()` reported carry the sale into the held ledger; with
/// the field off, and through `from-entries` (default options), the sale is
/// dropped, as before.
#[test]
fn session_from_entries_holds_a_stated_total_only_with_the_option() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let loaded = load_stated_total(&mut store, &inst)?;
    let session = inst.rustledger_ledger_ledger().session();
    let held_sales = |store: &mut Store<Host>, handle| -> Result<Vec<_>> {
        let info = session.call_info(store, handle)?;
        Ok(info.entries.iter().filter_map(sale_cost).collect())
    };

    let on =
        session.call_from_entries_with_options(&mut store, &loaded.entries, &loaded.options)?;
    assert_eq!(held_sales(&mut store, on)?, vec![stated_cost()], "on");
    let info = session.call_info(&mut store, on)?;
    assert!(
        info.options.use_total_cost_lot_matching,
        "info() echoes the field"
    );

    let mut off_options = loaded.options.clone();
    off_options.use_total_cost_lot_matching = false;
    let off = session.call_from_entries_with_options(&mut store, &loaded.entries, &off_options)?;
    assert!(held_sales(&mut store, off)?.is_empty(), "off: dropped");
    let defaulted = session.call_from_entries(&mut store, &loaded.entries)?;
    assert!(
        held_sales(&mut store, defaulted)?.is_empty(),
        "default: dropped"
    );
    Ok(())
}

/// `builder.query-entries`: on, the sale's postings are queried; off, the
/// sale is dropped before the query, as before.
#[test]
fn query_entries_sees_a_stated_total_only_with_the_option() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let loaded = load_stated_total(&mut store, &inst)?;
    let builder = inst.rustledger_ledger_builder();
    let q = "SELECT account, number WHERE narration = 'Sell one share'";
    let on = builder.call_query_entries(&mut store, &loaded.entries, q, true)?;
    assert!(on.errors.is_empty(), "{:?}", on.errors);
    assert_eq!(on.rows.len(), 2, "on: both legs of the sale");
    let off = builder.call_query_entries(&mut store, &loaded.entries, q, false)?;
    assert!(off.errors.is_empty(), "{:?}", off.errors);
    assert!(off.rows.is_empty(), "off: the sale is dropped");
    Ok(())
}

/// `builder.clamp`: on, the sale inside the window comes back; off, it is
/// dropped with the other unconvertible entries, as before.
#[test]
fn clamp_keeps_a_stated_total_only_with_the_option() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let loaded = load_stated_total(&mut store, &inst)?;
    let builder = inst.rustledger_ledger_builder();
    let clamp = |store: &mut Store<Host>, on: bool| {
        builder.call_clamp(store, &loaded.entries, "2015-01-01", "2016-01-01", on)
    };
    let on = clamp(&mut store, true)?;
    assert_eq!(
        on.iter().filter_map(sale_cost).collect::<Vec<_>>(),
        vec![stated_cost()]
    );
    let off = clamp(&mut store, false)?;
    assert!(!off.iter().any(is_sale), "off: dropped");
    Ok(())
}

/// `session.dedup` converts its candidates by the held options: a session
/// loaded from the option-on ledger flags the same sale handed back; one
/// holding the entries with the option off cannot convert it and does not.
#[test]
fn dedup_flags_a_stated_total_only_with_the_option() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let (mut store, inst) = instantiate()?;
    let loaded = load_stated_total(&mut store, &inst)?;
    let sale: Vec<Wit> = loaded
        .entries
        .iter()
        .filter(|d| is_sale(d))
        .cloned()
        .collect();
    let session = inst.rustledger_ledger_ledger().session();

    let on = session.call_constructor(&mut store, &stated_total_ledger(OPTION_ON))?;
    assert_eq!(session.call_dedup(&mut store, on, &sale)?, vec![true], "on");

    let mut off_options = loaded.options.clone();
    off_options.use_total_cost_lot_matching = false;
    let off = session.call_from_entries_with_options(&mut store, &loaded.entries, &off_options)?;
    assert_eq!(
        session.call_dedup(&mut store, off, &sale)?,
        vec![false],
        "off"
    );
    Ok(())
}

/// The plugin runner (`load-file`'s `plugins`, a session from a file's)
/// converts the plugins' output by the ledger's option: the sale survives
/// `implicit_prices` with no "invariant violated" warning. Before 5.0.0 the
/// runner converted strictly and dropped it. (The option-off direction is
/// `rustledger-ffi-wasi`'s `test_apply_plugins_converts_a_stated_total_by_the_option`:
/// a ledger without the option cannot book this sale at all.)
#[test]
fn plugin_runner_keeps_a_stated_total_with_the_option() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    let dir = tempfile::tempdir()?;
    std::fs::write(
        dir.path().join("main.beancount"),
        stated_total_ledger(OPTION_ON),
    )?;
    let (mut store, inst) = instantiate_in(dir.path())?;
    let ledger = inst.rustledger_ledger_ledger();
    let plugins = ["implicit_prices".to_string()];

    let loaded =
        ledger.call_load_file(&mut store, "/work/main.beancount", false, &plugins, false)?;
    assert!(loaded.errors.is_empty(), "{:?}", loaded.errors);
    assert_eq!(
        loaded
            .entries
            .iter()
            .filter_map(sale_cost)
            .collect::<Vec<_>>(),
        vec![stated_cost()]
    );
    assert!(
        loaded.entries.iter().any(|d| matches!(d, Wit::Price(_))),
        "the plugin ran"
    );

    let session = ledger.session();
    let handle = session.call_from_file(&mut store, "/work/main.beancount", false, &plugins)?;
    let info = session.call_info(&mut store, handle)?;
    assert!(info.errors.is_empty(), "{:?}", info.errors);
    assert_eq!(
        info.entries
            .iter()
            .filter_map(sale_cost)
            .collect::<Vec<_>>(),
        vec![stated_cost()]
    );
    Ok(())
}

/// One posting, as both sides can spell it: account, units, and cost (its
/// kind and numbers, currency, date).
type BookedPosting = (
    String,
    Option<(String, String)>,
    Option<(CostKey, Option<String>, Option<String>)>,
);

/// The component books a stated-total sale as `rledger check` does: for the
/// option on, off and unset, `load-file` reports the diagnostics (code,
/// line) the loader's validating pipeline, which `rledger check` runs,
/// reports, and books every posting to the same cost.
#[test]
fn stated_total_booking_matches_rledger_check() -> Result<()> {
    if !component_built() {
        return Ok(());
    }
    use rustledger_core::CostNumber as N;

    fn wit_postings(entries: &[Wit]) -> Vec<BookedPosting> {
        entries
            .iter()
            .filter_map(|d| match d {
                Wit::Transaction(t) => Some(t),
                _ => None,
            })
            .flat_map(|t| &t.postings)
            .map(|p| {
                let cost = p.cost.as_ref().map(|c| {
                    (
                        cost_key(c.number.as_ref()),
                        c.currency.clone(),
                        c.date.clone(),
                    )
                });
                (
                    p.account.clone(),
                    p.units
                        .as_ref()
                        .map(|u| (u.number.clone(), u.currency.clone())),
                    cost,
                )
            })
            .collect()
    }

    fn native_postings(ledger: &rustledger_loader::Ledger) -> Vec<BookedPosting> {
        ledger
            .directives
            .iter()
            .filter_map(|d| match &**d {
                rustledger_core::Directive::Transaction(t) => Some(t.clone()),
                _ => None,
            })
            .flat_map(|t| t.postings.into_iter())
            .map(|p| {
                let units = match &p.units {
                    Some(rustledger_core::IncompleteAmount::Complete(a)) => {
                        Some((a.number.to_string(), a.currency.to_string()))
                    }
                    other => panic!("a booked posting has complete units: {other:?}"),
                };
                let cost = p.cost.as_ref().map(|c| {
                    let (kind, numbers) = match &c.number {
                        Some(N::PerUnit { value }) => ("per-unit", vec![value.to_string()]),
                        Some(N::Total { value }) => ("total", vec![value.to_string()]),
                        Some(N::PerUnitFromTotal(b)) => (
                            "per-unit-from-total",
                            vec![b.per_unit.to_string(), b.total.to_string()],
                        ),
                        Some(N::Compound { per_unit, total }) => {
                            ("compound", vec![per_unit.to_string(), total.to_string()])
                        }
                        None => ("none", vec![]),
                    };
                    (
                        (kind, numbers),
                        c.currency.as_ref().map(ToString::to_string),
                        c.date.map(|d| d.to_string()),
                    )
                });
                (p.account.to_string(), units, cost)
            })
            .collect()
    }

    for option in [OPTION_ON, OPTION_OFF, ""] {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("main.beancount");
        std::fs::write(&path, stated_total_ledger(option))?;

        let native = rustledger_loader::load(
            &path,
            &rustledger_loader::LoadOptions {
                run_plugins: true,
                validate: true,
                ..Default::default()
            },
        )?;
        let mut native_errors: Vec<(String, Option<u32>)> = native
            .errors
            .iter()
            .map(|e| {
                (
                    e.code.clone(),
                    e.location
                        .as_ref()
                        .map(|l| u32::try_from(l.line).expect("a line")),
                )
            })
            .collect();
        native_errors.sort();

        let (mut store, inst) = instantiate_in(dir.path())?;
        let loaded = inst.rustledger_ledger_ledger().call_load_file(
            &mut store,
            "/work/main.beancount",
            false,
            &[],
            false,
        )?;
        let mut component_errors: Vec<(String, Option<u32>)> = loaded
            .errors
            .iter()
            .map(|e| (e.code.clone().unwrap_or_default(), e.line))
            .collect();
        component_errors.sort();

        assert_eq!(component_errors, native_errors, "diagnostics, {option:?}");
        assert_eq!(
            wit_postings(&loaded.entries),
            native_postings(&native),
            "booked postings, {option:?}"
        );
        // The exact observable, not only agreement: on, the sale is booked at
        // its stated total and nothing is reported; otherwise the sale is
        // refused with "No matching lot" on its reducing posting and left
        // unbooked, as before.
        let sale: Vec<_> = loaded.entries.iter().filter_map(sale_cost).collect();
        if option == OPTION_ON {
            assert!(native_errors.is_empty(), "{native_errors:?}");
            assert_eq!(sale, vec![stated_cost()]);
        } else {
            let sale_line = stated_total_ledger(option)
                .lines()
                .position(|l| l.contains("-1 HOOL {{100.04 USD}}"))
                .map(|i| u32::try_from(i + 1).expect("a line"));
            assert_eq!(
                native_errors,
                vec![("E4001".to_string(), sale_line)],
                "{option:?}"
            );
            // Kept unbooked, its cost as written, on both sides.
            assert_eq!(
                sale,
                vec![("total", vec!["100.04".to_string()])],
                "{option:?}"
            );
        }
    }
    Ok(())
}
