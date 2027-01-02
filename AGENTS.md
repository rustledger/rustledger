# Rustledger Development Guidelines

This document provides context for AI assistants (Claude Code, opencode, pi, Copilot, …) when reviewing pull requests and assisting with development. It is the repository's single root `AGENTS.md`; per-crate notes live in `crates/*/AGENTS.md`.

## ⚠️ IMPORTANT: Always Use Worktrees

**All development work in this repository MUST use git worktrees.** This enables parallel development sessions and clean branch isolation.

### Quick Reference

```bash
# Check if you're in a worktree or main repo
if [ "$(git rev-parse --git-dir)" != "$(git rev-parse --git-common-dir)" ]; then
  echo "Already in a worktree - work here directly"
else
  echo "In main repo - create a worktree for your branch"
fi
```

### Workflow Rules

1. **Before starting any new work**, check if you're already in a worktree:

   - If YES → Work directly in this worktree (don't create another)
   - If NO → Create a worktree for your branch using `./scripts/worktree new <branch>`

1. **Never use `git checkout -b` in the main repo** - always use worktrees instead

1. **Each task/branch gets its own worktree** at `../<repo>-<branch-name>`

### Commands

| Command | Description |
|---------|-------------|
| `./scripts/worktree new <branch>` | Create worktree for new/existing branch |
| `./scripts/worktree list` | List all active worktrees |
| `./scripts/worktree remove <branch>` | Remove a worktree after PR merged |
| `./scripts/worktree clean` | Remove all worktrees except main |
| `./scripts/worktree cd <branch>` | Print path (use with `cd $(...)`) |

### Example Session

```bash
# Starting new work from main repo
./scripts/worktree new feature/add-csv-export
cd $(./scripts/worktree cd feature/add-csv-export)

# Now work in /home/user/.../rustledger-feature-add-csv-export
# Make changes, commit, push, create PR

# After PR is merged, clean up
cd /path/to/main/rustledger
./scripts/worktree remove feature/add-csv-export
```

### Why Worktrees?

- **Parallel sessions**: Run multiple AI assistant instances on different branches
- **No stashing**: Switch tasks without committing half-done work
- **Clean state**: Each worktree is isolated, no cross-contamination
- **Faster CI feedback**: Work on fixes while waiting for CI on another branch

### Long-lived reference branches — do NOT delete

A few remote branches are kept intentionally and are **not** cleanup targets,
even when they have no open PR. Run `git log origin/<branch>` for full context
before touching any of them (they are remote-only — a bare `<branch>` ref won't
resolve unless you've fetched it locally).

| Branch | Why it's kept |
|--------|---------------|
| `spike/ffi-wit-component` | WIT / Component-Model FFI design spike for #1384. Reference if the `rustledger:ledger` component contract (the typed WIT API) changes. |
| `spike/ledger-resource` | Stateful `resource session` "A+B boundary" redesign spike for #173. Reference for a future stateful embedding API. |
| `benchmarks`, `compatibility`, `profiling` | CI-managed data branches (nightly benchmark / compatibility results; `profiling` holds the deterministic instruction-count + heap trend history written by `profile.yml`). Written by automation — never hand-delete. |
| `fuzz-corpus` | CI-managed data branch holding the durable fuzz corpus (tens of thousands of inputs; the nightly commit message records the current count), written by the nightly `fuzz.yml` run and re-fetched by every later PR so each replays a corpus strictly stronger than the day before. Deleting it does not merely lose history: it silently resets every PR's fuzzing to cold, and nothing goes red to say so. Written by automation — never hand-delete. (Crash inputs are deliberately *not* kept here — they belong in-tree under `crates/<crate>/fuzz/regressions/<target>/`, committed alongside their fix, so losing this branch cannot resurrect a fixed bug.) |

When pruning merged/closed PR branches, skip the rows above.

None of these have an open PR, so any check of the form "no PR ⇒ stale" deletes
all of them. `git branch --merged` is no help either: this repo squash-merges,
so genuinely merged branches never appear in it. Classify by **PR state**
(`gh pr list --head <branch> --state all`), then subtract this table.

______________________________________________________________________

## Project Overview

rustledger is a pure Rust implementation of Beancount, the double-entry bookkeeping language. It is more than 50x faster than Python beancount on a first `check` (see `docs/reference/performance.md`), with full syntax compatibility.

## Architecture

The project is a Cargo workspace with 22 crates plus editor extensions:

| Crate | Purpose |
|-------|---------|
| `rustledger-core` | Core types (Amount, Position, Inventory, Directives) |
| `rustledger-parser` | Lexer and parser with error recovery |
| `rustledger-loader` | File loading, includes, options |
| `rustledger-booking` | Interpolation and booking engine (7 methods) |
| `rustledger-validate` | Validation with 30 error codes (`ErrorCode`) |
| `rustledger-query` | BQL query engine |
| `rustledger-completion` | Editor-agnostic completion logic (shared by LSP + WASM) |
| `rustledger-plugin` | Native and WASM plugin system (33 plugins) |
| `rustledger-plugin-types` | Shared plugin type definitions |
| `rustledger-importer` | Import framework for bank statements |
| `rustledger-ops` | Pure operations on directives — dedup, categorize, reconcile |
| `rustledger-returns` | Investment returns math — XIRR (money-weighted), time-weighted later |
| `rustledger-budget` | Budget model — Fava-compatible `custom "budget"` directives, calendar intervals, per-day accrual |
| `rustledger` | CLI tool (`rledger check`, `rledger query`, etc.) |
| `rustledger-wasm` | WebAssembly library target |
| `rustledger-lsp` | Language Server Protocol implementation |
| `rustledger-ffi-wasi` | Slimmed FFI-support helpers crate reused by `rustledger-ffi-component` (loader orchestration + WIT-input construction + `compute_directive_hash`). Phase 5 (#1419) is complete: the wasip1 JSON-RPC surface AND the Directive→JSON DTO are removed; the crate is deliberately retained (its survivors are FFI glue kept out of core `rustledger-loader`). |
| `rustledger-ffi-component` | FFI via WASI Preview 2 / Component Model (typed WIT contract, `rustledger:ledger@6.x`; the exact version is the `package` line of `wit/world.wit`): primary embedding surface, default in the rustfava embedder (#1384 Phase 4). rustledger owns this contract, not its embedders: a change that breaks an embedder built against the previous version needs a MAJOR bump of that `package` version, which `rustledger-wit-contract` enforces on PRs and at release, and the release notes list every breaking item (RELEASING.md, "WIT contract") |
| `rustledger-ffi-component-tests` | Parity tests for the WIT component surface (#1384) |
| `rustledger-proptest` | Dev-only: the `config!` every property test takes its `ProptestConfig` from (committed failure seeds, env-scaled case counts; see Property tests below) |
| `rustledger-surface-parity-tests` | Cross-surface drift guard: every ledger of the corpus through `rledger check`, WASM, the FFI component and the LSP, diagnostics compared exactly (allowlist with reasons in the test) |
| `rustledger-wit-contract` | Dev-only: `wit-contract-check` classifies WIT changes (the Component Model validator decides, an item diff explains), fails a breaking one without a major `package` bump, and writes the release-notes list |

| Package | Purpose |
|---------|---------|
| `packages/vscode` | VS Code extension (thin LSP client wrapper) |
| `packages/mcp-server` | MCP server exposing rustledger (validate, query, format) to AI assistants |

## Rust-Specific Patterns

### Error Handling Strategy

This project uses a layered error handling approach:

| Layer | Crate | Pattern |
|-------|-------|---------|
| Library crates | `rustledger-*` | `thiserror` with typed errors |
| CLI binaries | `rustledger` | `anyhow` for ergonomic error chains |
| Tests | All | `anyhow` or `.unwrap()` with clear context |

**Error type conventions:**

```rust
// In library code - use thiserror
#[derive(Debug, thiserror::Error)]
pub enum ParseError {
    #[error("unexpected token at {location}: expected {expected}, found {found}")]
    UnexpectedToken { location: Span, expected: String, found: String },

    #[error("invalid amount: {0}")]
    InvalidAmount(#[from] DecimalError),
}

// In CLI code - use anyhow
fn main() -> anyhow::Result<()> {
    let ledger = load_file(&path).context("failed to load ledger")?;
    Ok(())
}
```

**Rules:**

- Never use `.unwrap()` in library code unless mathematically impossible to fail
- Use `.expect("reason")` only when failure indicates a bug
- Propagate errors with `?`, add context with `.context()` or `.with_context()`
- User-facing errors must include file location (path, line, column)

### Async Runtime

This project is **synchronous** - no async runtime is used. Reasons:

- File I/O is the only blocking operation, and it's fast enough sync
- Simpler mental model for accounting calculations
- WASM target doesn't support async well

**If async is ever needed:**

- Use `tokio` (not async-std)
- Prefer `tokio::fs` over `std::fs` in async contexts
- Use `#[tokio::main]` for CLI, `#[tokio::test]` for async tests

### Memory Management Guidelines

| Type | When to Use |
|------|-------------|
| `&str` | Borrowed string, no ownership needed |
| `String` | Owned string, needs modification or storage |
| `Cow<'a, str>` | May or may not need to own (parsing, transformations) |
| `Arc<str>` | Shared ownership across threads (interned strings) |
| `Box<T>` | Single ownership of heap data, rare in this codebase |
| `Rc<T>` | **Avoid** - not thread-safe, use `Arc` instead |

**String interning:**
The project uses string interning for frequently repeated values:

- Account names (`Assets:Bank:Checking`)
- Currency codes (`USD`, `EUR`)
- Payee names

Interned strings are stored as `Arc<str>` in a global interner. Use `intern_string()` to intern.

**Allocation guidelines:**

- Prefer `SmallVec<[T; N]>` for small, bounded collections (e.g., posting legs)
- Use `Vec::with_capacity()` when size is known
- Avoid `clone()` in hot paths - prefer borrowing
- Use `Cow` for functions that sometimes need to modify strings

### Type-First Development

When implementing new features:

1. **Define types first** - structs, enums, traits
1. **Write trait bounds** - what capabilities are needed?
1. **Let the compiler guide you** - fix errors iteratively
1. **Implement logic last** - once types compile, logic is constrained

This approach works well with AI assistance because:

- Rust's compiler provides structured feedback
- Type errors are specific and actionable
- The AI can iterate quickly on compiler output

## Code Standards

### Rust Idioms

- Use `Result<T, E>` for fallible operations, not panics
- Prefer `?` operator over `.unwrap()` in production code
- Use `thiserror` for error types, `anyhow` in CLI/tests
- Prefer iterators over explicit loops where idiomatic
- Use `#[must_use]` on functions returning important values

### Performance

- Avoid unnecessary allocations (prefer `&str` over `String` when possible)
- Use `Cow<'a, str>` for potentially-owned strings
- Prefer `SmallVec` for small, stack-allocated collections
- Profile before optimizing - correctness first

### Testing

| Test Type | Location | Framework |
|-----------|----------|-----------|
| Unit tests | `#[cfg(test)]` in source files | `#[test]` |
| Integration tests | `crates/*/tests/*.rs` | `#[test]` |
| Snapshot tests | Parser output, error messages | `insta` |
| Property tests | Invariants, roundtrips | `proptest` |
| Fuzzing | Parser, untrusted input | `cargo-fuzz` (nightly) |

All public APIs must have tests.

Conventions that keep tests from failing on someone else's machine or run:

- A test that writes files writes them under its own `tempfile::TempDir`, never at a fixed path in the shared temp dir.
- Inject environment-dependent settings instead of reading or setting process env (the loader cache takes a `CacheEnv` value; see also the hermetic rule under Canonical-Function Discipline).
- A wall-clock "is linear" test compares a size with four times it, against a bound below the quadratic ratio (9x against 16x), and retries; it never asserts an absolute time.
- A test that asserts on a process-wide counter runs alone in a child process of its test binary (see `in_own_process` in `rustledger-parser/tests/streamed_parse_parity.rs`), so other tests' work cannot satisfy it.

**Property tests** take their config from `rustledger_proptest::config!(<default cases>)`
(`#![proptest_config(rustledger_proptest::config!(256))]`, or
`ProptestConfig { rng_seed: …, ..rustledger_proptest::config!(512) }`, or passed
to `ledger_gen::run_property`). A drift guard in `rustledger-proptest` fails on
any `proptest!` block or `TestRunner` that bypasses it. What that buys:

- **Failing seeds are committed.** A failure appends its seed to
  `crates/<crate>/proptest-regressions/<path>.txt` (`tests/foo.rs` →
  `proptest-regressions/tests/foo.txt`; `src/a/b.rs` → `proptest-regressions/a/b.txt`),
  and every run replays that file's seeds before any new case. **Commit the
  file in the PR that fixes the bug**, so the failing input keeps running on
  every machine from then on. The nightly deep run's issue quotes the line and
  its artifact carries the file.
- **Case counts scale.** `PROPTEST_CASES=<n>` sets every property's count;
  `RLEDGER_PROPTEST_MULTIPLIER=<m>` multiplies each one's own default (they
  range from 5 to 20,000, so that is the one to use for a deep run). A
  non-number or zero panics instead of running nothing. Deep local run of one
  crate: `RLEDGER_PROPTEST_MULTIPLIER=20 cargo test -p rustledger-parser --all-features`;
  of one test: `PROPTEST_CASES=20000 cargo test -p rustledger-lsp --test format_surface_parity`.
- **Nightly.** `property-nightly.yml` runs every property at 20x (Linux) and
  10x (Windows) and keeps one tracking issue with each failure's minimal input,
  seed and repro command (`scripts/property-nightly.py`).

**Test naming:** `test_<function>_<scenario>`

```rust
#[test]
fn test_parse_amount_with_commodity() { }

#[test]
fn test_parse_amount_negative_value() { }

#[test]
fn test_parse_amount_missing_currency_returns_error() { }
```

### Documentation

- All public items must have doc comments
- Include examples in doc comments where helpful
- Use `# Errors` section to document error conditions
- Use `# Panics` section if function can panic

## AI Commenting Policy

**An AI assistant must not post a comment or reply into any Issue, Pull
Request, or Discussion where a human other than the maintainer (`robcohen`) is
involved.** It drafts the text to a file and hands over the path; the
maintainer reads it and posts it himself.

The point is that no AI-written text reaches another person under the
maintainer's name without him having read it first.

### Scope

Every repository in the `rustledger` organization: `rustledger`, `rustfava`,
`pta-standards`, `scoop-rustledger`, `homebrew-rustledger`, `oss-fuzz`, and
`.github`.

### What is still permitted

| Action | Allowed | Why |
|--------|---------|-----|
| Commenting on a thread where `robcohen` is the only human | Yes | Nobody else is being written to |
| Replying to and resolving a **bot** review thread | Yes | Bots are not people, and `main` requires conversation resolution — refusing to resolve would stall every PR |
| Opening a new Issue | Yes | The restriction is comments and replies on existing threads |
| Writing or editing a PR body / description | Yes | Same |
| Commit messages, code, branches | Yes | These reach the maintainer through review before they reach anyone else |
| Commenting on a thread any other human has touched | **No** | Draft it instead |

### Checking before commenting

Participation is checked, never assumed. The check below covers Issues, Pull
Requests, and Discussions, and it **fails closed**: if a thread cannot be
positively identified and fully read, it reports that rather than reporting
nobody.

```bash
# Humans other than the maintainer involved in Issue, PR, or Discussion <N>.
#
#   empty output  => the maintainer's alone => an AI may comment directly
#   anything else => draft only
#
# Fails CLOSED: if the thread cannot be identified and fully read, it prints
# `!unchecked: <reason>` on stdout and returns non-zero. Stdout, not stderr, so
# that a caller testing "is the output empty?" treats a failed check as
# "someone is involved" rather than as permission.
others() {
  repo="${1:-rustledger/rustledger}"; n="$2"
  if kind=$(gh api "repos/$repo/issues/$n" --jq 'if .pull_request then "pr" else "issue" end' 2>/dev/null); then :
  elif gh api "repos/$repo/discussions/$n" --jq '.number' >/dev/null 2>&1; then kind=discussion
  else echo "!unchecked: could not read $repo#$n as an issue, PR, or discussion"; return 2
  fi
  case "$kind" in
    issue)      eps="issues/$n issues/$n/comments" ;;
    pr)         eps="issues/$n issues/$n/comments pulls/$n/comments pulls/$n/reviews" ;;
    discussion) eps="discussions/$n discussions/$n/comments" ;;  # comments include replies, flattened
  esac
  names=""
  for ep in $eps; do
    case "$ep" in
      */comments|*/reviews) q='.[] | select(.user.type=="User") | .user.login' ;;
      *)                    q='select(.user.type=="User") | .user.login' ;;
    esac
    # Every endpoint here exists for this kind of thread, so ANY failure means
    # the check did not happen. No 404 is expected, so none is swallowed.
    if ! out=$(gh api --paginate "repos/$repo/$ep" --jq "$q" 2>/dev/null); then
      echo "!unchecked: $ep failed"; return 2
    fi
    names="$names
$out"
  done
  printf '%s\n' "$names" | sort -u | grep -v '^robcohen$' | grep -v '^$'
  return 0
}
```

Why it is shaped like this — each point was a wrong answer in an earlier
version:

- **It fails closed.** An earlier version swallowed failures to avoid tripping
  on 404s, so an expired token made it return nothing — permission — on a
  thread with two other humans on it. A check that cannot run must not grant.
- **It identifies the thread first.** Issues, PRs, and Discussions share one
  number sequence, and a Discussion number 404s on `issues/<N>`. Knowing the
  type up front means no 404 is ever expected, so none has to be ignored.
- **Discussions have their own endpoints.** `discussions/<N>/comments` returns
  replies flattened alongside top-level comments, so a person who only ever
  replied inside a thread is still found.
- **A PR needs all four endpoints.** Review-thread comments are a separate API,
  and an inline human reviewer appears only in `pulls/<N>/comments`.
- **Bots are identified by `.user.type`, never by name.** The same reviewer is
  `Copilot` on one endpoint and `copilot-pull-request-reviewer[bot]` on another.
- **Every call paginates.** Threads here reach 197 comments against a default
  page of 30.

Verified against this repo:

| Thread | Result |
|--------|--------|
| Issue #1387 | `bkuhn caesar` → draft only |
| Issue #923 | `alensiljak` → draft only |
| Discussion #2268 | `petemounce vqv` → draft only |
| Discussion #881, #1420 | `alensiljak`, `zacchiro` — found only in replies → draft only |
| Discussion #2293 | `apearson`, the author, who never commented → draft only |
| PR #2300, Issue #2302 | nothing → may comment |
| Expired token, mistyped repo, nonexistent number | `!unchecked` → draft only |
| An endpoint failing after the thread is identified | `!unchecked` → draft only |

### Where this policy is enforced

The policy covers the whole organization, but only this repository carries it
in `AGENTS.md`; no other org repository has the file. An
assistant working in another org repository will not read this document, so do
not rely on it as the enforcement there.

### When the policy blocks a comment

Write the intended comment to a file, then say plainly that it was not posted
and where it is. Do not post a shortened version, and do not route the message
through a bot thread.

## Git Workflow

- Use conventional commits: `feat:`, `fix:`, `docs:`, `refactor:`, `test:`, `chore:`
- PRs require CI to pass before merge
- No merge queue: a PR merges directly once the required checks
  (`build`, `Python-gated cargo tests`) are green. Branch protection does
  not require the branch to be up to date (`strict: false`). If a merge
  queue is ever enabled, add a `merge_group:` trigger to `compat.yml` first:
  `ci.yml` and `changelog.yml` have one, but without it in `compat.yml` the
  required `Python-gated cargo tests` never reports for a queued PR and the
  queue stalls.

### Changelog entries are fragments

Never edit `CHANGELOG.md` directly. A user-visible change adds its entry as
`changelog.d/<section-key>/<slug>.md` (keys and format:
[changelog.d/README.md](changelog.d/README.md)): exactly the bullet as it
would appear in `CHANGELOG.md`, one top-level `- **Summary**: prose…` bullet,
sub-bullets indented. Use the PR or issue number or the branch name as
`<slug>` so no two PRs pick the same file. Validate with
`nix shell nixpkgs#python3 -c python3 -I scripts/changelog.py check`.

The maintainer folds fragments in with `scripts/changelog.py assemble` in the
release PR ([RELEASING.md](RELEASING.md)). The `Changelog` workflow fails a PR
that touches `CHANGELOG.md` without deleting fragments; a deliberate direct
edit (correcting an entry already assembled) needs the `changelog-direct`
label, which only the maintainer applies.

## Pull Request Review Policy

### Review Checklist

When reviewing PRs, check each of these areas:

1. **Correctness**: Does the code do what it claims?
1. **Beancount Compatibility**: Does it match Python beancount behavior?
1. **Error Handling**: Are errors handled gracefully with good messages?
1. **Tests**: Are there sufficient tests for new functionality?
1. **Performance**: Any obvious performance issues?
1. **Security**: Any potential security concerns (especially in parser/loader)?
1. **Documentation**: Are public APIs documented?
1. **Style**: Does it follow project conventions?

### Review Standards by PR Type

| PR Type | Focus Areas | Approval Threshold |
|---------|-------------|-------------------|
| Bug fix | Correctness, regression tests, no side effects | 1 approval |
| Feature | All checklist items, especially tests and docs | 1 approval |
| Parser changes | Beancount compatibility, fuzz testing, error messages | 1 approval + extra scrutiny |
| Breaking change | Migration path, documentation, all areas | 2 approvals |
| Security fix | Vulnerability addressed, no new issues introduced | 1 approval, expedited |

### Review Process

1. **Read the PR description** - Understand the intent
1. **Check CI status** - All checks should pass
1. **Review file changes** - Focus on logic, not just style
1. **Run locally if needed** - For complex changes
1. **Leave constructive feedback** - Suggest improvements, explain concerns
1. **Approve or request changes** - Be clear about blockers vs suggestions

### Common Review Comments

- "Add a test for this edge case"
- "This could panic on empty input - use `get()` instead of indexing"
- "Consider using `&str` instead of `String` here"
- "Does this match Python beancount behavior?"
- "This allocation could be avoided with..."

### Auto-merge Rules

PRs can auto-merge after CI passes if:

- Single approval obtained
- No "request changes" reviews pending
- PR is not marked as draft
- No merge conflicts

### Requesting Copilot Code Review

Request or re-request a Copilot review on any PR:

```bash
gh pr edit <PR_NUMBER> --add-reviewer @copilot
```

This triggers a fresh review against the current diff. Copilot leaves "Comment" reviews (never approves or blocks merging).

### Using an LLM for PR Reviews

You can use [opencode](https://opencode.ai) (or another coding agent) for an additional review perspective. The repo's `opencode.jsonc` selects the default model; override per run with `-m provider/model` if you want a different one.

**Review a PR:**

```bash
# Save PR diff to a file
gh pr diff <PR_NUMBER> > /tmp/pr-diff.txt

# Run the review
opencode run -f /tmp/pr-diff.txt -- \
  "Review this PR diff. Check code examples for accuracy, type correctness, and completeness. Identify any issues."
```

**Important:** Always validate LLM findings against actual source code - models produce false positives (e.g., claiming WASM32 pointer packing is broken when it's correct for 32-bit targets).

## Security Considerations

- **Parser**: Must handle malformed input gracefully (no panics)
- **Loader**: Must prevent path traversal in `include` directives
- **WASM**: Must be sandboxed, no file system access
- **Dependencies**: Check for known vulnerabilities with `cargo deny`

## Python Compatibility Policy

rledger aims for full Python beancount compatibility on **correct behavior**, but deliberately **does not copy bugs we can fix locally**.

Each Python bug we encounter falls into one of three buckets:

1. **Fixable** — we deviate, stay stricter or more correct than Python. Examples: cost-spec precision (beanquery#275, fixed in #1106 / #1113), `FIRST` aggregator short-circuit (beanquery#279, we evaluate eagerly), empty-aggregate quirk (beanquery#1055, we return the SQL identity), elided-zero-to-unopened-account check (Python #877-equivalent, we catch via two-phase validation), over-precise balance residuals beyond `rust_decimal`'s ~28–29-significant-digit ceiling (#1240 — a two-tier validator recomputes the residual in beancount's own 28-significant-digit arithmetic, which a `rust_decimal` cannot hold at every exponent; see Decimal Precision below).

1. **Not fixable locally** — we match Python and document the limitation. Example: an amount *literal* written with more than ~28–29 significant digits is rounded on parse (`rust_decimal`'s coefficient ceiling); no real ledger contains them, and a recovery side channel was prototyped and rejected (see Decimal Precision below). Over-precise *residuals* are a separate, already-fixed case (above).

1. **Out of scope** — we mask the Python-side divergence in the compat suite so it doesn't pollute the metric. Example: `KNOWN_PYTHON_DIVERGENCES` entries in `scripts/compat-bql-test.py`.

### Checklist for a deliberate Python deviation

When you choose to be stricter or more correct than Python on a specific case:

- [ ] Add an inline code comment naming the Python issue (e.g. `// Stricter than Python: see beanquery#279 — we evaluate eagerly`).
- [ ] Add a regression test pinning the stricter behavior in the appropriate crate.
- [ ] If the deviation surfaces in the BQL compat suite, register it under `KNOWN_RUST_DIVERGENCES` in `scripts/compat-bql-test.py` (so the metric stays honest about which side has the bug).
- [ ] If the deviation involves a pipeline architecture decision (e.g. multi-phase validation), document the architecture in a code comment so future contributors don't re-derive the rationale.

### Pointers to existing examples

- `rustledger-booking/src/interpolate.rs` — early/late validation split that catches Python #877's silent miss (see also `rustledger_validate::Phase::Early`).
- `rustledger-query/src/executor/aggregation.rs` — eager balance evaluation that avoids beanquery#279.
- `scripts/compat-bql-test.py` — `_is_beanquery_empty_aggregate_quirk` runtime predicate for beanquery#1055.
- `rustledger-loader/src/process.rs` — split plugin pass (synth pre-booking: document discovery only; regular post-booking: every declared plugin, `auto_accounts` included, in declared order, as beancount runs them) so cost-spec-reading plugins see booked values. The Early validator judges posting accounts against `early_validation_view` (the stream plus the opens `auto_accounts` will insert), so it sees those accounts without the plugin running out of order. See `PluginPass` rustdoc. The pipeline is `sort → synth-plugins → Early → book → regular-plugins → Late → finalize`.

## Canonical-Function Discipline (Phase-3 of the 2026-07 duplication review)

A repo-wide correctness review (PRs #1731–#1743) traced every found bug to one
anti-pattern:

> **A consumer that can't (or won't) call the canonical function re-derives
> the logic inline, and nothing asserts agreement.**

Every re-derivation starts byte-identical and silently drifts (POSSIGN's
hardcoded account roots, the query weight ladder's precision loss, three
divergent account-name validators, the green/red parser mirrors). When you
write code that computes something the pipeline already computes, apply, in
order of preference:

1. **Call the canonical.** If a layering boundary blocks the call, move or
   re-expose the canonical rather than copying it. Existing canonicals to
   know: `rustledger_booking::{transaction_tolerances, cost_number_weight,
   price_weight}` (balance semantics), `rustledger_core::booking_sort_key`
   (directive order), `CostSpec::resolve` / `Position::from_posting`
   (cost resolution), `rustledger_parser::is_valid_account_name` (account
   names — implemented by RUNNING the lexer, so it cannot drift),
   `AccountTypes` (config-aware account classification — never match root
   prefixes by string), `cost_spec_from_tokens` / `meta_value_from_tokens`
   (green/red CST semantics), `process_pads` + `Ledger::balance_view`
   (pad expansion), `rustledger_core::OrderedBalance` (beancount's
   summarization inventory, exact: BQL `OPEN ON` / `CLOSE` and the date
   window's clamp), `rustledger_core::format::{escape_csv, escape_string}`
   and `DisplayContext` (rendering), `FUNCTIONS` / `function_type` in
   `rustledger-query/src/executor/signatures.rs` (every BQL function's argument
   and result types, checked against bean-query's registry by
   `test_function_signatures_match_beanquery`).
1. **If the copy is deliberate, document the divergence at BOTH sites** with
   cross-references naming each other and a revisit condition (examples:
   `is_booking_reduction`'s paired comments; the valuation plugin's
   value-denominated FIFO; the LSP's single-pass validation pipeline).
1. **Pin agreement with a drift-guard test** that compares the two surfaces
   end-to-end on the shapes that historically broke (examples:
   `query_report_realization_parity_test`, `surface_parity` (every diagnostic
   surface against `rledger check` on the whole corpus), `fuzz_green_eq_red` + its corpus
   test, `cost_number_wire_parity` across all five `CostNumber` mirrors).
   A guard that a future divergence CANNOT trip is decoration — assert on
   the exact observable, not a proxy (a bare substring match on `60.00 USD`
   was once satisfied by the wrong output line).

Two supporting rules from the same review:

- **Tests must be hermetic in what they assert about the environment.**
  Asserting "stdout is not a TTY", "no `~/.config/rledger` exists", or "this
  env var is unset" breaks on real developer machines (#1729). Inject the
  environmental inputs (`PagerEnv`-style) instead of assuming them, and never
  `set_var` in parallel tests.
- **Availability-gated tests must fail loudly somewhere.** A test that
  silently skips when a tool is missing is a test that never runs anywhere
  (the use-before-open bug shipped behind exactly that skip for its entire
  life). The `python-gated-cargo-tests` CI job (in `compat.yml`) asserts tool
  presence before running and greps for skip markers after; new gated suites
  must be added to it.

## Toolchain Bumps

CI pins an explicit stable version instead of floating, after a
floating-`stable` release broke every open PR overnight (#1745: new lints
plus a debug-frame-size change that overflowed the BQL parser's test-thread
stack). The pin lives in **one** CI place, `rust-toolchain.toml`: every
workflow installs Rust with the in-repo composite action
`.github/actions/rust-toolchain`, which with no `toolchain:` input installs
the channel that file names. Only jobs that deliberately run something else
pass `toolchain:` (the MSRV job, `"1.98"` in `quality.yml`; the nightly
miri and fuzz jobs), and the action exports `RUSTUP_TOOLCHAIN` for them so
it beats the file. Never add `toolchain: <stable version>` to a workflow:
a second copy of the version is what once let the two drift apart and
strand wasm targets on the wrong install (#1751: every wasip2 job failed
with "can't find crate for `std`"). To bump:

1. Update `rust-toolchain.toml`'s `channel` and `toolchainHash` in
   `flake.nix` together. The flake reads its channel from
   `rust-toolchain.toml`; the hash is that channel's manifest hash, and a
   stale one fails evaluation with the right value in the error. (An MSRV
   bump updates the `toolchain:` of the MSRV job in `quality.yml`, its job
   name, and `msrvHash`.)
1. Before pushing, run clippy + the full test suite under the NEW version
   (`rustup toolchain install <ver>`, `RUSTUP_TOOLCHAIN=<ver> cargo clippy
   --all-features --all-targets -- -D warnings`) and under the nix-pinned
   MSRV (`nix develop .#msrv`). New-lint fixes and behavioral breakage land in the bump PR itself.
1. `rust-toolchain.toml` and `.github/actions/rust-toolchain/` are in the
   `should_build` path gate (and the other workflows' gates that list the
   toolchain file), so a bump PR runs the gated build jobs. A PR that
   changes only other workflow files still skips them: touch a Rust file
   or dispatch the jobs manually so they actually validate it.

The action also installs rustup itself where it is missing (a bare
container), from `rustup-init` checked against SHA-256 digests pinned in
`.github/actions/rust-toolchain/install.sh`; the comment there says how to
bump them, and the nightly dependency report flags a newer rustup.

## Common Patterns

### Adding a new plugin

1. Create a struct implementing the `NativePlugin` trait, and `RegularPlugin` (or `SynthPlugin` for a pre-booking plugin), in `rustledger-plugin/src/native/plugins/`
1. Register it in `build_global_registry()` in `rustledger-plugin/src/native/mod.rs`. A plugin that stands in for a third-party module also gets that module's exact path in `THIRD_PARTY_MODULES`: a `plugin` reference matches a native plugin by exact path only
1. Add tests in `tests/native_plugins_test.rs`

### Adding a BQL function

1. Add case to `evaluate_function()` in `rustledger-query/src/executor/mod.rs` (implementations live under `executor/functions/`)
1. Add completion in `rustledger-query/src/completions.rs`
1. Add tests and documentation

### Adding a validation error

1. Add variant to the `ErrorCode` enum in `rustledger-validate/src/error.rs`
1. Implement detection in `validate_*` function
1. Add tests covering the error case

### VS Code Extension

The VS Code extension (`packages/vscode`) is a **thin wrapper** around `rledger-lsp`. All language features come from the LSP.

**Design principles:**

- No TextMate grammar — semantic highlighting provided by LSP
- No syntax validation — diagnostics provided by LSP
- No indentation rules — keep it minimal
- Only provide: file associations, LSP client connection, auto-update

**What the extension contains:**

- `src/extension.ts` — LSP client + GitHub Releases auto-update
- `language-configuration.json` — comment character (`;`) and bracket pairs only
- `package.json` — file associations (`.beancount`, `.bean`) and settings

**Building locally:**

```bash
cd packages/vscode
npm ci
npm run package  # Creates rustledger-vscode.vsix
```

**Version handling:** The extension version is synced from the release tag during CI (not from `package.json`).

## Build Commands

```bash
cargo check --all-features --all-targets   # Quick check
cargo test --all-features                  # Run all tests
cargo clippy --all-features --all-targets -- -D warnings  # Lint
treefmt                                    # Format all files (or: just fmt)
treefmt --fail-on-change                   # Format check (or: just fmt-check)
cargo deny check                           # Security audit
cargo llvm-cov --html                      # Coverage report
```

## Pre-push Hooks & Fast Testing

The pre-push hook runs `cargo check --all-features --all-targets` (`scripts/pre-push-check.sh`) on the crates the push changes plus every crate that depends on them, the whole workspace when the root manifest, lockfile, toolchain, `.cargo/`, `tests/` or `docs/reference/` change, and nothing for a push that touches no crate. `RLEDGER_PREPUSH=full` checks everything; `RLEDGER_PREPUSH=skip` skips it. It intentionally **does not** run `cargo test` (full workspace takes 10-30 min). This means compilation-correct but semantically-wrong changes can be pushed and only caught in CI.

**Before pushing, test the crates you changed:**

```bash
# Test only the crate(s) you modified (5-30s typically)
cargo test -p rustledger-parser
cargo test -p rustledger-lsp --all-features

# Or use the just recipe to auto-detect changed crates:
just test-changed
```

The `just test-changed` recipe detects which crates have uncommitted or staged changes and runs tests only for those. This is the recommended workflow before pushing.

**Bypass the pre-push hook** (for WIP commits): `git push --no-verify`

## Headless / Automated Issue Resolution

When running in headless mode (e.g. `claude -p`, `opencode run`, `pi --print`) or via an automated orchestrator, follow this exact workflow:

### 1. Understand the Issue

- Read the full GitHub issue including all comments
- Identify acceptance criteria — what does "done" look like?
- If the issue is ambiguous, make reasonable assumptions and document them in the PR description

### 2. Plan Before Coding

- Identify which crates are affected
- Check existing tests for the area you're changing
- If it's a parser or booking change, check Beancount compatibility test suite

### 3. Implement

- Work in a git worktree (see the worktree rules above)
- Make minimal, focused changes — one issue per PR
- Follow existing patterns in the crate you're modifying
- Add tests for every code path you change or add

### 4. Verify Before PR

Run the commands from the **Build Commands** section above in order, and fix any failures before proceeding.

### 5. Create the PR

- Title: `fix: <description>` or `feat: <description>` (conventional commits)
- Body must include: what changed, why, how to test, and `Closes #<issue>`
- Request review if the change touches parser, booking, or public API
- If CI fails, read the error and fix it — do not open the PR with failing CI

### 6. Self-Review Checklist

Before marking the PR as ready:

- [ ] Changes are minimal and focused on the issue
- [ ] All new code has tests
- [ ] No `.unwrap()` in library code
- [ ] Error messages include file location context
- [ ] Public APIs have doc comments
- [ ] No unrelated formatting or refactoring changes
- [ ] A user-visible change has a fragment under `changelog.d/`, not an edit to `CHANGELOG.md`

## What NOT to Do

- Don't add features beyond what's requested
- Don't refactor code that isn't related to the task
- Don't add unnecessary error handling for impossible cases
- Don't create abstractions for one-time operations
- Don't add backwards-compatibility shims - just change the code

## Known Limitations & TODOs

### Decimal Precision (#1240 — resolved via two-tier validation)

`rustledger-core::Decimal` is `rust_decimal::Decimal` (16 bytes, `Copy`, ~28–29
significant digits), kept as-is for hot-path speed. Python's `decimal` keeps 28
significant digits at any exponent, where `rust_decimal` stops at 28 decimal
places, so a balance **residual** born from products of normal-precision inputs
can need digits `rust_decimal` cannot hold.
Historically rledger rounded such a residual to zero and called the transaction
balanced where Python flagged an imbalance — e.g.
`beancount-lazy-plugins/tests_data_output_some_fund_output.beancount`, where
Python detects a `2.19×10⁻²⁵ USD` residual.

**Resolved** by a two-tier check in the balance validator
(`validate_transaction_balance` in `rustledger-validate`). The fast tier,
`rustledger_booking::residual_is_zero`, sums the weights in `rust_decimal` and
passes a transaction whose residual is exactly zero with every product exact.
Anything else escalates to `rustledger_booking::calculate_residual_beancount_with_allowance`,
which recomputes the residual as beancount does: in posting order, in Python's
default `decimal` context (`rustledger_core::PyDecimal`: each product and each
sum rounded half-even to 28 *significant* digits, no exponent floor). It keeps
what a `rust_decimal` cannot hold (a `1E-29` residual, #3460) and loses what
Python loses (`1000 USD`, a `1E-29 USD` product, `-1000 USD` balances, as
bean-check finds). Booking's underflow refusal reads the same residual
(`python_residual`, #3623), so the two cannot disagree.
`rledger check` now reports the #1240 residual as bean-check does (`2E-25 USD`) — at full hot-path speed for
ordinary ledgers, with no change to the `Decimal` type.

**Remaining limitation (a non-issue):** a single amount *literal* written with
more than ~28–29 significant digits is still rounded when parsed, unless
rounding would turn a non-zero literal into zero or flip its sign, which is an
error (#3229), because the value itself cannot be held in `rust_decimal`. No legitimate ledger contains such
literals. A per-posting "side channel" to carry the exact literal into the
precise residual was prototyped and **rejected** (`spike/decimal-exact-sidechannel`,
PR #1613): recovering the value is not enough — the tolerance comparison,
cost/price weights, and every metadata egress (text / BQL / wasm) would each have
to become exact-aware, which is disproportionate work for a case that does not
occur in practice.
