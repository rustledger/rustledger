# Importing & Ingestion

> Part of the [rustledger roadmap](./index.md). This is the engine room of
> [bet 1: make ingestion painless](./index.md#_1-make-ingestion-painless), the
> top bet.

For plain-text accounting, the ledger format is the easy part. The friction is
getting bank data *in* and trusting that it's complete and correct. The shipped
baseline covers the mechanics: `rledger extract` with `importers.toml`
profiles (or importer metadata on `open` directives), sandboxed WASM
importers, rule-based and Naive-Bayes categorization, stable source ids for
dedup, and balance directives from OFX statements. What's left is making it
**work out of the box** for common cases and **earn trust** that nothing was
missed.

Guiding principles: **local-first** (no data leaves the machine unless the user
opts in), **declarative** (banks described by data, not code), and
**trust-building** (surface uncertainty rather than importing silently).

## Now / In progress

| Item | Why it matters | Approach |
|------|----------------|----------|
| **Wire the finished-but-unused ops into `extract`** | `rustledger-ops::reconcile()` (statement-vs-import comparison) is tested but has no consumer: the CLI only calls `create_balance_directive`. The transfer-pairing engine (`rustledger_ops::transfer`) is used by `rledger lint transfers` and `rledger check`, but the import flow never uses it, so extraction and dedup can't pair a transfer's two legs across sources. | Wire the reconciliation *comparison* into `extract` output, and reuse transfer pairing in import dedup and multi-source matching. This delivers part of the review-UX row below early. |
| **Statement balances from CSV (phase 2)** | `--balance` takes a hand-typed amount, so the assertion only catches *your* typos, not import gaps. OFX statements already yield a `balance` directive from `<LEDGERBAL>`; CSV statements don't. | An institution-profile field naming where a CSV statement carries its closing balance, fed to the same `reconcile()` path. This is what turns importing from "hope it's complete" into "proven complete". |
| **Merge on re-extract** | Stable source ids now exist (OFX `^ofx-`, CSV `^csv-`, WASM `^wasm-<importer>/` links; `extract --existing` matches on them, #2421, #2387, #2495). Re-importing a statement still can't carry the user's hand edits (renamed payees, recategorized postings) across a re-extract. | Use the id links as the identity to merge a re-extracted transaction into the existing one, keeping user edits. Needs a tracking issue. |
| **Declarative institution profiles, fixtures first** | Per-user CSV column mapping is the #1 setup friction. The repo ships no built-in profiles and has no real-institution statement fixtures (tests use synthetic CSV and OFX), so there is nothing to pin a profile against. Per-account importer settings on `open` directives (#2257) make a profile easy to attach, not easy to write. | (1) An anonymized per-institution statement-fixture corpus with snapshot tests, generated and anonymized in-house by the maintainer; for an importer, fixtures *are* the spec. (2) A profile catalog on top of the existing `importers.toml` loader (`--bank <name>`). (3) Only then the community registry, so a contributed profile is verifiably correct before others rely on it. |

## Next

Well-scoped, but sequenced behind the items above.

| Item | Why it matters | Approach |
|------|----------------|----------|
| **Online-learning categorization** | The model trains once on the existing ledger and never improves from use (`train()` / `predict()` only; no feedback path). | Feed accept and correct decisions back into the Naive-Bayes model so suggestions improve the more you import. Needs a decisions store. |
| **camt.053 native importer** | The ISO 20022 statement format is *the* EU bank-statement standard, and no reusable Beancount importer exists for it. The native parsers are CSV and OFX only (no QIF, MT940 or camt). | A native camt.053 reader alongside CSV and OFX. QIF is cheap legacy coverage to add opportunistically; MT940 stays WASM-importer territory. |
| **WASM importer config projection** | A WASM importer receives only part of its `importers.toml` entry: the column specs, `amount_locale` / `amount_format`, `mappings` / `regex_mappings` and `use_merchant_dict` are not projected across the boundary (see `project_csv_config_into_options` in `crates/rustledger-importer/src/wasm.rs`), so a WASM CSV importer has to re-implement column discovery. | Design an encoding for the deferred fields and project them. Institution-specific importers (an IBKR Flex reader, for example) belong in user WASM importers, with [`examples/wasm-importer-csv-example`](https://github.com/rustledger/rustledger/tree/main/examples/wasm-importer-csv-example) as the template, rather than as built-ins (#923). |
| **Import in the WASM package** | The WIT component exposes the engine through its `importer` interface (`identify` / `infer` / `extract`, plus `dedup`), so the CLI and the component share one config parser. The `@rustledger/wasm` npm package exposes no import or dedup at all. | Expose the same import surface in `rustledger-wasm`, so a browser or Node embedder gets what the CLI and the component get. |
| **Reconciliation / review UX** | Imports need a confirmation step, not blind trust. | A per-account, per-period view in the CLI and the embedding APIs: opening and closing balances, what each source agrees on, and a queue of mismatches to resolve before they hit the ledger. The `reconcile()` and transfer wiring above is its data source. |
| **Bank-API sync (SimpleFIN first)** | CSV and PDF are manual and lossy; an API is the difference between weekly chores and continuous. | Start with **SimpleFIN** (open protocol, low cost, no per-bank engineering). Plaid and Teller as optional, user-keyed backends behind the same interface later. Strictly opt-in. |
| **Recurring / expected-transaction detection** | Plain-text accounting silently *omits* what's missing; nobody notices a skipped paycheck import. | Let users declare expected recurring entries (rent, salary) and alert when one doesn't show up. Catches gaps a balance check can't. |
| **Multi-source matching** | Once there are two sources (CSV and API, or statement and export), naive dedup produces doubles or drops. | Match on amount plus a date window with field-level scoring and a confidence output, producing match *groups* rather than yes/no. Builds on transfer pairing; feeds the review queue rather than auto-resolving. |
| **Community importer registry** | Every user re-deriving the same bank profile is wasted effort. | A shareable registry of `importers.toml` profiles, tested against the fixture corpus so a contributed profile is verifiably correct before others rely on it. |
| **PDF statement extraction** | Many institutions only provide PDFs. Today a PDF goes through the `preprocess` hook (a user-specified command such as `pdftotext` whose stdout feeds the normal pipeline). | Phase 1: a native text-layer parser. `anydoc` was evaluated and not adopted (#2258): it merges separate transactions into one row on a common statement layout and doesn't build for `wasm32-wasip2`; the useful starting point is `pdf-inspector`'s positioned-text API with our own row and column assembly. Phase 2, demand-gated: local OCR with a declarative parser registry. |
| **Document filing (beangulp `archive` / `file` parity)** | Beancount users with beangulp document-filing workflows have no migration path: the `Importer` trait omits `account()` / `date()` / `filename()` and there are no `archive` / `file` verbs. | Decide deliberately: adopt a filing surface or document it as out of scope. The current silence is the only wrong option. |

## Exploring / Later

Genuinely uncertain: pursued only if the items above prove insufficient and
there's real demand.

| Item | Open question |
|------|---------------|
| **Opt-in cloud / LLM extraction fallback** | For PDF pages local extraction can't parse confidently, a user-chosen cloud Document-AI or vision-LLM pass. The point is local-first, so this stays strictly opt-in and per document. Is the accuracy gain worth a network dependency at all? |
| **LLM-assisted categorization** | The MCP server already has a `categorize_transaction` prompt (`packages/mcp-server/src/prompts.ts`) an assistant can use by hand. The open question is a built-in suggestion path in `extract` for what rules and ML leave uncategorized: only if it beats the free, local, private statistical model often enough to justify the dependency. |
| **Long-term source archive** | An append-only, content-hash-keyed store of original statements with extraction history, for audit and re-extraction. The design lives in [import-architecture.md](../development/import-architecture.md); it is not committed until there's a concrete user need. |

---

Shipped import features: see the
[CHANGELOG](https://github.com/rustledger/rustledger/blob/main/CHANGELOG.md).
Detailed design notes: [import-architecture.md](../development/import-architecture.md).
