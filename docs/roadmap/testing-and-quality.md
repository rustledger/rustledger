# Testing & Engineering Quality

> Part of the [rustledger roadmap](./index.md).

Forward-looking roadmap for rustledger's testing infrastructure and
engineering-quality gates. This file tracks only not-yet-done work; shipped
work lives in the changelog.

## Now / In progress

| Item | Notes |
|------|-------|
| Make `semver-plugin-types` a **required** check | The `cargo-semver-checks` gate on `rustledger-plugin-types` runs on every PR (`ci.yml`, #1233), but it is in neither the branch protection's required checks nor the `build` job's `needs`, so a breaking change to the published plugin DTOs can still merge. Until it is required, the plugin ABI is versioned with an advisory SemVer gate, not stable. |
| **unwrap/panic-in-lib cleanup** | `deny(clippy::unwrap_used, clippy::expect_used)` (outside tests) is on in `rustledger-parser`, `rustledger-loader` and `rustledger-wasm`. The library crates still without it: `rustledger-core`, `rustledger-booking`, `rustledger-validate`, `rustledger-query`, `rustledger-completion`, `rustledger-plugin`, `rustledger-plugin-types`, `rustledger-importer`, `rustledger-ops`, `rustledger-returns`, `rustledger-budget`, `rustledger-lsp`, `rustledger-ffi-wasi` and `rustledger-ffi-component`. Replace each site with `Result` / `?` (or an `expect` that names the invariant) and turn the lint on crate by crate. |
| **Error-message helpfulness suite** | What exists: `scripts/compat-parse-error-parity.py` checks that parse errors land on the same lines as Beancount 3.2.3's, and `crates/rustledger/tests/cli_snapshot_test.rs` pins CLI output. What doesn't: anything that checks a message is *helpful* (location, the offending value, an actionable hint). The approach is a curated set of known-bad ledgers with expected message properties. The user-facing side is in [Compatibility](./compatibility.md). |

## Next

| Item | Notes |
|------|-------|
| **Plugin-commutativity property** | Beancount runs plugins in declared order, and so does rustledger, so this is not a compatibility gap. It is the one deferred member of the #1235 pipeline-property family: assert that plugins marked commutative give the same result in either order. Needs a `COMMUTATIVE` marker on the plugin trait before the property can be written; a TLA+ model (below) would complement the existing `PluginCorrect.tla` ordering spec. |
| **SemVer gate tier 2 (core / parser)** | Extend `cargo-semver-checks` beyond the plugin DTOs to `rustledger-core` and `rustledger-parser`, the next crates third parties build against. Follow-up to #1233. |
| **`cargo-public-api` visibility** | Track the full public API surface with `cargo-public-api` so API changes show up in diffs, complementing the SemVer gate. Follow-up to #1233. |
| **Incremental test running in CI** | Locally, `just test-changed` tests only the crates with changes, and the pre-push hook checks only the changed crates and their dependents. CI still runs the full suite on every PR; run only the tests affected by the changed files there too (for example with a `cargo-nextest` file-to-test mapping). |

## Exploring / Later

Genuinely uncertain: pursued only if it earns its keep against the gates
already in place.

| Item | Notes |
|------|-------|
| **macOS core tests** | LSP tests run on Windows and macOS on every PR (`lsp-platform` in `ci.yml`); property tests run nightly on Windows (`property-nightly.yml`); the plugin conformance matrix (`plugin-platforms.yml`) and the release-install tests (`release-test.yml`, including native ARM runners) run on other platforms too. The remaining gap is the parser and booking core test suites on macOS (ARM64). |
| **OSS-Fuzz** | Applied for and withdrawn ([google/oss-fuzz#14851](https://github.com/google/oss-fuzz/pull/14851), closed 2026-11-15), to reapply once the project has more traction. Meanwhile the nightly `fuzz.yml` run and the `fuzz-corpus` branch fill the role: every PR replays a corpus that grows each night. |
| **dylint custom lints** | Project-specific lints for conventions clippy can't express. #1237 chose grep ratchets instead (`check-sync-primitives.sh`, `check-hot-path-collections.sh`) to avoid a nightly toolchain in CI. Revisit only if a convention can't be expressed as a ratchet. |
| **loom for concurrency** | Model-check concurrent code paths with `loom` for interleaving bugs Miri and the grep ratchets miss (deferred from #1237). Gated on there being enough hand-written concurrency to justify it; most parallelism today is structured rayon. |
| **TLA+ model for plugin commutativity** | See [Formal Verification](./formal-verification.md). |

---

Shipped: see [CHANGELOG](https://github.com/rustledger/rustledger/blob/main/CHANGELOG.md) for completed testing & quality work.
