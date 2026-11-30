//! The FFI component (`rustledger:ledger@5.x`) through its typed WIT exports.

// `bindgen!` generates an undocumented host-bindings module; quiet its lints,
// as tests/parity.rs does.
#![allow(missing_docs)]
#![allow(clippy::all, clippy::pedantic, clippy::nursery)]

use crate::{BUDGET, Run, consumed, engine};
use anyhow::{Context, Result, bail};
use std::path::Path;
use std::time::Duration;
use wasmtime::Store;
use wasmtime::component::{Component, Linker, ResourceTable};
use wasmtime_wasi::random::Deterministic;
use wasmtime_wasi::{
    HostMonotonicClock, HostWallClock, WasiCtx, WasiCtxBuilder, WasiCtxView, WasiView,
};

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

impl rustledger::ledger::host::Host for Host {
    fn decrypt(&mut self, _ciphertext: Vec<u8>) -> Result<String, String> {
        // No workload is encrypted; a call means the workload changed.
        Err("fuel-bench: no decryption".into())
    }
}

/// 2026-01-01T00:00:00Z, whenever the guest asks.
struct FixedWallClock;
impl HostWallClock for FixedWallClock {
    fn resolution(&self) -> Duration {
        Duration::from_secs(1)
    }
    fn now(&self) -> Duration {
        Duration::from_secs(1_767_225_600)
    }
}

/// A monotonic clock that never advances.
struct FixedMonotonicClock;
impl HostMonotonicClock for FixedMonotonicClock {
    fn resolution(&self) -> u64 {
        1
    }
    fn now(&self) -> u64 {
        0
    }
}

fn store(engine: &wasmtime::Engine) -> Result<Store<Host>> {
    let wasi = WasiCtxBuilder::new()
        .wall_clock(FixedWallClock)
        .monotonic_clock(FixedMonotonicClock)
        .secure_random(Deterministic::new(vec![0x5a, 0x17, 0xc3, 0x80]))
        .insecure_random(Deterministic::new(vec![0x29, 0xe4, 0x0b, 0x76]))
        .insecure_random_seed(0x3104)
        .build();
    let mut store = Store::new(
        engine,
        Host {
            table: ResourceTable::new(),
            wasi,
        },
    );
    store.set_fuel(BUDGET)?;
    Ok(store)
}

pub fn measure(
    artifact: &Path,
    op: &str,
    source: &str,
    query: Option<&str>,
    runs: usize,
) -> Result<Vec<Run>> {
    if !matches!(op, "load" | "query" | "validate" | "format") {
        bail!("unknown ffi op {op:?} (load, query, validate, format)");
    }
    if (op == "query") != query.is_some() {
        bail!("ffi op {op:?}: a BQL argument is required for query and only for query");
    }
    let engine = engine()?;
    let component = Component::from_file(&engine, artifact)
        .map_err(anyhow::Error::from)
        .with_context(|| format!("compiling {}", artifact.display()))?;
    let mut linker = Linker::<Host>::new(&engine);
    wasmtime_wasi::p2::add_to_linker_sync(&mut linker)?;
    rustledger::ledger::host::add_to_linker::<_, wasmtime::component::HasSelf<Host>>(
        &mut linker,
        |h| h,
    )?;
    (0..runs)
        .map(|_| run_once(&engine, &component, &linker, op, source, query))
        .collect()
}

fn run_once(
    engine: &wasmtime::Engine,
    component: &Component,
    linker: &Linker<Host>,
    op: &str,
    source: &str,
    query: Option<&str>,
) -> Result<Run> {
    let mut store = store(engine)?;
    let inst = Rustledger::instantiate(&mut store, component, linker)?;
    let ledger = inst.rustledger_ledger_ledger();
    let errors_note = |n: usize, first: Option<&str>| {
        (n > 0).then(|| format!("{n} error(s), first: {}", first.unwrap_or("")))
    };
    let (unexpected, detail) = match op {
        "load" => {
            let r = ledger.call_load(&mut store, source, "<string>", false)?;
            let note = errors_note(r.errors.len(), r.errors.first().map(|e| e.message.as_str()));
            (
                note.or_else(|| r.entries.is_empty().then(|| "no entries".into())),
                format!("{} entries", r.entries.len()),
            )
        }
        "query" => {
            let q = query.context("query op without a query")?;
            let r = ledger.call_query(&mut store, source, q)?;
            let note = errors_note(r.errors.len(), r.errors.first().map(|e| e.message.as_str()));
            (
                note.or_else(|| r.rows.is_empty().then(|| "no rows".into())),
                format!("{} rows", r.rows.len()),
            )
        }
        "validate" => {
            let r = ledger.call_validate(&mut store, source)?;
            let note = errors_note(r.errors.len(), r.errors.first().map(|e| e.message.as_str()));
            (
                note.or_else(|| (!r.valid).then(|| "valid is false".into())),
                format!("valid={}", r.valid),
            )
        }
        "format" => {
            let s = inst
                .rustledger_ledger_format()
                .call_format_source(&mut store, source)?;
            (
                s.is_empty().then(|| "empty output".into()),
                format!("{} bytes formatted", s.len()),
            )
        }
        _ => unreachable!("checked in measure"),
    };
    Ok(Run {
        fuel: consumed(&store)?,
        unexpected,
        detail,
    })
}
