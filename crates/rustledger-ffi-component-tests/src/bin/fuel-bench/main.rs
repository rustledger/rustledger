//! `fuel-bench`: deterministic wasmtime fuel counts of the two embedding
//! surfaces, for `scripts/instr-bench.py` (#3104).
//!
//! ```text
//! fuel-bench ffi  <component.wasm> <load|query|validate|format> <ledger> [<bql>] [--runs N]
//! fuel-bench wasm <wasm-pack pkg dir> <validateSource|format|query> <ledger> [<bql>] [--runs N]
//! ```
//!
//! Prints one JSON object on stdout: `{"status", "fuel": [per run], "detail"}`.
//!
//! The count is wasmtime *fuel*: the number of WebAssembly operators the guest
//! executed, from instantiation to the end of the call. It is a property of
//! the `.wasm` bytes, the input and the wasmtime version, not of the host CPU
//! or of the machine code Cranelift happens to emit, so two runs of the same
//! artifact agree exactly. What it does not count is host work: wasmtime
//! lifting the component's results into Rust values, the WASI calls, and (for
//! the wasm-bindgen module) the JavaScript glue, which this harness plays in
//! Rust. A regression in the guest's own code, which is what these surfaces
//! ship, is counted; a regression in wasmtime or in V8 is not ours to measure.
//!
//! Both surfaces measure the artifact as shipped:
//!
//! * `ffi`: the wasip2 component `release-build.yml` attaches to a release
//!   (`cargo build --release --target wasm32-wasip2 -p rustledger-ffi-component`),
//!   through its typed WIT exports.
//! * `wasm`: the `rustledger_wasm_bg.wasm` that `wasm-pack build --release`
//!   emits (wasm-bindgen output after `wasm-opt -O3`), through the same raw
//!   exports its JS glue calls. See `wasm_bindgen_host.rs` for how the glue's
//!   imports are played.
//!
//! Each run is a fresh `Store` and instance (the module is compiled once), so
//! nothing a run leaves behind reaches the next. Every input the guest can
//! observe besides the ledger is fixed: no environment, no preopened
//! directory, a constant clock and a constant random stream (the guest's
//! `HashMap` seeds come from `wasi:random`, and a different seed means a
//! different probe sequence and so a different count).

mod component;
mod wasm_bindgen_host;

use anyhow::{Context, Result, bail};
use std::path::PathBuf;

/// Fuel given to every run. Far more than any workload uses; running out is
/// reported as an error, not as a count.
pub const BUDGET: u64 = 1 << 60;

/// What one run of a workload measured.
pub struct Run {
    /// Fuel consumed, instantiation to the end of the call.
    pub fuel: u64,
    /// Set when the call returned but not with the result a clean workload
    /// must give (an error in the result, an empty output). Still a count, but
    /// of a different program.
    pub unexpected: Option<String>,
    /// A short description of the result, for the report.
    pub detail: String,
}

struct Args {
    surface: String,
    artifact: PathBuf,
    op: String,
    ledger: PathBuf,
    query: Option<String>,
    runs: usize,
}

fn parse_args() -> Result<Args> {
    let mut pos = Vec::new();
    let mut runs = 3;
    let mut it = std::env::args().skip(1);
    while let Some(a) = it.next() {
        if a == "--runs" {
            runs = it
                .next()
                .context("--runs needs a value")?
                .parse()
                .context("--runs")?;
        } else {
            pos.push(a);
        }
    }
    if pos.len() < 4 || pos.len() > 5 || runs == 0 {
        bail!("usage: fuel-bench <ffi|wasm> <artifact> <op> <ledger> [<bql>] [--runs N]");
    }
    Ok(Args {
        surface: pos[0].clone(),
        artifact: PathBuf::from(&pos[1]),
        op: pos[2].clone(),
        ledger: PathBuf::from(&pos[3]),
        query: pos.get(4).cloned(),
        runs,
    })
}

fn measure(a: &Args) -> Result<Vec<Run>> {
    let source = std::fs::read_to_string(&a.ledger)
        .with_context(|| format!("reading {}", a.ledger.display()))?;
    match a.surface.as_str() {
        "ffi" => component::measure(&a.artifact, &a.op, &source, a.query.as_deref(), a.runs),
        "wasm" => {
            wasm_bindgen_host::measure(&a.artifact, &a.op, &source, a.query.as_deref(), a.runs)
        }
        s => bail!("unknown surface {s:?} (ffi or wasm)"),
    }
}

fn main() {
    let out = match parse_args().and_then(|a| measure(&a)) {
        Ok(runs) => {
            let fuel: Vec<u64> = runs.iter().map(|r| r.fuel).collect();
            let status = if fuel.iter().any(|f| *f != fuel[0]) {
                // The whole premise of the metric; never averaged over.
                "nondeterministic"
            } else if runs.iter().any(|r| r.unexpected.is_some()) {
                "unexpected-result"
            } else {
                "ok"
            };
            let detail = runs
                .iter()
                .find_map(|r| r.unexpected.clone())
                .unwrap_or_else(|| runs[0].detail.clone());
            serde_json::json!({"status": status, "fuel": fuel, "detail": detail})
        }
        Err(e) => serde_json::json!({"status": "error", "fuel": [], "detail": format!("{e:#}")}),
    };
    println!("{out}");
    if out["status"] == "error" {
        std::process::exit(2);
    }
}

/// The engine both surfaces run on: fuel on, everything else as default.
pub fn engine() -> Result<wasmtime::Engine> {
    let mut config = wasmtime::Config::new();
    config.consume_fuel(true);
    Ok(wasmtime::Engine::new(&config)?)
}

/// Fuel consumed since the store was given [`BUDGET`].
pub fn consumed<T>(store: &wasmtime::Store<T>) -> Result<u64> {
    Ok(BUDGET - store.get_fuel()?)
}
