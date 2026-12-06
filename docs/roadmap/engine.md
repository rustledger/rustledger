# The Engine for Tools and Agents

> Part of the [rustledger roadmap](./index.md). This is
> [bet 4: the engine for tools and agents](./index.md#_4-the-engine-for-tools-and-agents).

rustledger should be the engine other tools build on: exact, fast, embeddable,
and safe to edit a ledger with. The surfaces exist (the CLI, the LSP, the
`@rustledger/wasm` package, the `rustledger:ledger` WIT component, the MCP
server, `ag-rledger` and the agent skill). This file tracks what makes them
something to build on rather than something to call.

GUIs are out of scope: web, desktop and mobile apps are third-party and build
on these surfaces.

## Now / In progress

Nothing is in progress; the next items are below.

## Next

| Item | Why it matters | Approach |
|------|----------------|----------|
| **Format-preserving edit API** | `rledger add`, `extract` and agents all need to change a ledger: add a transaction, fix a posting, set a metadata value. No API edits one entry and guarantees the rest of the file is untouched: `rledger add` appends, and an embedder or agent has to splice text itself. | Edits as operations over the lossless CST (insert, replace or remove an entry; set a field), returning a text edit and certified like the formatter ([ADR-0009](../reference/adr/0009-certified-formatter.md)): the rest of the file reads back byte for byte. Exposed in the CLI, in `rustledger-wasm` and in the WIT component, so every surface edits the same way. |
| **Embedding docs and examples** | The WASM package and the WIT component are the way to build on rustledger, but there is no guide for an app builder: which surface to pick, how to load a multi-file ledger, how to run a query, how to keep a session. | An embedding guide with runnable examples for the browser and Node (`@rustledger/wasm`) and for a component host (WIT), linked from the [playground](https://rustledger.github.io/playground.html). |
| **Agents write reusable import rules** | An agent that categorizes one statement by writing entries does the same work again next month. A rule it writes into `importers.toml` keeps working, and the user can review it. | Teach the skill and the MCP server to propose `importers.toml` rules (mappings, payee rewrites, account defaults) from a statement and the existing ledger, and to check them with a dry-run `extract`. |
| **Query assertions as agent guardrails** | An agent's edit should fail loudly when it breaks an invariant the user cares about, not only when the ledger stops balancing. | Use the query-based assertions from [Investments](./investments.md) as guardrails the skill tells agents to run after every edit. |
| **Skill evals per release** | The [skill evals](../development/skill-evals.md) run by hand. A release can regress the skill on one model without anyone noticing. | Run the evals for each release across models and publish the results with the release. |
| **"How we know it's correct" page** | People are sceptical of AI-written PTA tools, and rightly ask how correctness is established. The evidence exists but is spread over CI workflows and development docs. | A public page that lays out each layer with links: the compatibility corpus and its parity numbers, differential testing against Python Beancount, nightly fuzzing, property tests, mutation testing, TLA+ specs and Kani proofs, and the cross-surface drift guards. |

## Exploring / Later

| Item | Open question |
|------|---------------|
| **Incremental LSP reparse** | Re-parse and re-validate only what an edit touched. Closed as not planned in #1073; debounced diagnostics (#2941) mitigated the cost. Revisit when a user reports interactive lag on a real ledger, when profiling shows the full reload is the dominant per-keystroke cost, or when a feature needs a query graph anyway. |
| **Journal merge tool** | A three-way merge for ledgers edited on two devices (Syncthing and similar sync conflicts) that merges by entry, not by line. Different from `rledger merge`, which inlines a ledger's includes. Built on the edit API. |
| **Verifiable ledger statements** | Signed, selectively disclosable statements of computed balances. See [Verifiable Ledger Statements](./verifiable-statements.md). |
