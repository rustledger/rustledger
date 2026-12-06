# Formal Verification Roadmap

> Part of the [rustledger roadmap](./index.md).

Forward-looking plan for rustledger's formal-verification work: TLA+ specs
model-checked in CI, Kani proofs over the Rust core, and the tooling that ties
counterexamples back to executable tests. Items here are not yet done; shipped
work lives in the changelog.

This is part of the [substrate](./index.md#the-substrate-keep-raising-the-floor):
the value isn't proofs for their own sake. It's that the engine's core
invariants (balance, conservation, non-negative inventory) stay machine-checked
as the code evolves, and that every counterexample TLC finds becomes a pinned
Rust regression test. The bar for adding a spec is practical: it has to catch a
class of bug that property tests and types don't already rule out.

## Now / In progress

Nothing is in progress; the next items are below.

## Next

| Item | Notes |
|------|-------|
| Kani proofs: decimal scaling, rounding and overflow | `crates/rustledger-core/src/kani_proofs.rs` has two trivial decimal proofs (addition commutes, negation is involutive) over small integers. Missing: scaling (rescale and decimal places), rounding (the modes the pipeline uses), and overflow behavior at the edges of `rust_decimal`'s range. |
| Kani proofs: the real `Inventory::reduce` | The existing conservation, FIFO, LIFO and HIFO proofs model the inventory with plain decimals and small local structs, not the production type. Prove lot selection and quantity decrement against the real `Inventory::reduce`, checking the same invariants the TLA+ booking specs check: conservation and non-negative inventory. |

## Exploring / Later

| Item | Notes |
|------|-------|
| TLA+ model for plugin commutativity | *(Exploratory)* Model which plugin passes commute and which must stay sequenced. Complements the existing `PluginCorrect.tla` ordering spec and the plugin-commutativity property in [Testing & Quality](./testing-and-quality.md). |
| Further candidate specs | *(Exploratory)* Continue identifying directive and algorithm areas that benefit from a small, runnable spec, following the design principles below. |

## Design principles

New specs and proofs should stay practical and continue to follow the
established principles:

- **Actually run:** no unsupported operators (LAMBDA, FoldSeq, etc.).
- **Small state space:** small bounds (3–5) to avoid state explosion.
- **Simple models:** model the essence, not implementation details.
- **Testable invariants:** invariants that catch real bugs.
- **Counterexample-driven:** TLC traces convert into Rust test cases.

---

Shipped: see [CHANGELOG](https://github.com/rustledger/rustledger/blob/main/CHANGELOG.md) for completed formal-verification work.
