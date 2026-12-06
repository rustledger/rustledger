# Investments

> Part of the [rustledger roadmap](./index.md). This is
> [bet 3: investments](./index.md#_3-investments).

The intent is to make investments a primary strength of rustledger. hledger
2.0 ([release notes](https://hledger.org/relnotes.html), 2026-12-01) shipped lot
tracking with capital gains, a `holdings` report and query-based assert rules,
which raises the bar for every PTA tool.

**The investment model is being redesigned from scratch. A design document
will follow**, and the items below will be rewritten from it. Until then they
are the questions the redesign must answer, not specifications.

## Now / In progress

The redesign itself.

## Next

| Item | The question the redesign must answer |
|------|---------------------------------------|
| **Query-based assertions** | How does a ledger state a standing rule about its own data (for example, no `Assets` account below zero on any day) and have it checked like a balance assertion? Is it a `custom "assert"` directive evaluated with BQL, or something else? The same mechanism should give agents deterministic guardrails. |
| **Realized-gains report** | What does a per-lot realized-gains report need (short vs long term, Form 8949 shape) so that its numbers provably match what Python Beancount books? How does it relate to the existing `capgains` report? |
| **Per-period lot-selection policy** | How does a ledger say that its lot-selection method changes over time (per account and per period), not just per account as `booking_method` and `open` allow today, and how do booking and the reports honor it? |

## Exploring / Later

| Item | Open question |
|------|---------------|
| **Wash-sale detection** | Can wash sales be detected across accounts, offline, from the ledger alone? Only after the redesign settles how lots and disposals are modeled. |
