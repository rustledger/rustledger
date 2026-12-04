# Contributing to Rustledger

Thank you for your interest in contributing to Rustledger!

## Development Setup

### Prerequisites

- Rust 1.97+ (`rustup update stable`) - Rust 2024 edition
- Node.js 24+ (for MCP server)
- wasm-pack (for WASM builds): `cargo install wasm-pack`

### Building

```bash
# Build all crates
cargo build

# Run tests
cargo test

# Build WASM package
cd crates/rustledger-wasm
wasm-pack build --target web

# Build MCP server
cd packages/mcp-server
npm install && npm run build
```

### Updating VS Code extension dependencies

`flake.nix` pins `npmDepsHash` over `packages/vscode/package-lock.json`, because
`buildNpmPackage` hashes the vendored dependency tree. Any lockfile change
invalidates it and `nix build .#vscode-extension` fails with a fixed-output
mismatch, which is what the `VS Code Extension (Nix)` job reports.

On a pull request, `.github/workflows/vscode-npm-deps-hash.yml` recomputes the
hash and fails with the exact value to set, in the error and in the job summary.
It reports rather than commits: pushing a fix would need write permission in a
workflow that checks out pull-request code and runs a tool over its lockfile,
which is a pattern worth avoiding for a one-line repair.

To fix it by hand:

```bash
just nix-refresh-vscode-hash
```

This is why dependabot bumps to that package used to land red: it updates the
lockfile and has no way to know a Nix expression hashes it.

## Git Workflow

### Branching Strategy

We use a simple GitHub Flow:

```
main ─────●─────●─────●─────●───── (stable, releases tagged here)
           \   /       \   /
            \_/         \_/
         feature/x    fix/y
```

- **`main`** - Stable, production-ready code. All releases are tagged here.
- **Feature branches** - Short-lived branches for development, merged to `main`.

### Branch Naming

Branches must follow this pattern:

```
<type>/<description>
```

| Type | Purpose |
|------|---------|
| `feature/` | New features |
| `fix/` | Bug fixes |
| `docs/` | Documentation changes |
| `chore/` | Maintenance, CI, dependencies |
| `refactor/` | Code refactoring |

**Examples:**

- `feature/add-csv-export`
- `fix/balance-calculation`
- `docs/update-readme`
- `chore/bump-dependencies`

**Rules:**

- Use lowercase letters, numbers, and hyphens only
- Keep descriptions concise but descriptive
- No uppercase, underscores, or special characters

### Commit Messages

We use [Conventional Commits](https://www.conventionalcommits.org/):

```
<type>: <description>

[optional body]
```

**Types:**

- `feat`: New feature
- `fix`: Bug fix
- `docs`: Documentation only
- `chore`: Maintenance tasks
- `refactor`: Code refactoring
- `test`: Adding/updating tests
- `ci`: CI/CD changes

**Examples:**

```
feat: add CSV export for query results
fix: correct balance calculation for multi-currency accounts
docs: update installation instructions
chore: bump rust_decimal to 1.36
```

## Release Process

Releases are fully automated via GitHub Actions when a version tag is pushed.

### Creating a Release

1. Update version in `Cargo.toml`:

   ```toml
   [workspace.package]
   version = "1.0.0"
   ```

1. Update internal crate dependencies to match.

1. Fold the changelog fragments into `CHANGELOG.md`:
   `nix shell nixpkgs#python3 -c python3 -I scripts/changelog.py assemble`
   (see [RELEASING.md](RELEASING.md)).

1. Commit and tag:

   ```bash
   git add -A
   git commit -m "chore: bump version to 1.0.0"
   git push
   git tag v1.0.0
   git push origin v1.0.0
   ```

### Version Tags

| Tag Format | Description | npm Tag |
|------------|-------------|---------|
| `v1.0.0` | Stable release | `latest` |
| `v1.0.0-rc.1` | Release candidate | `next` |
| `v1.0.0-beta.1` | Beta release | `next` |

### What Gets Published

On tag push, the release workflow automatically:

1. **Builds binaries** for Linux, macOS, Windows (x64 + ARM64)
1. **Creates GitHub Release** with all artifacts
1. **Publishes to crates.io** (all Rust crates)
1. **Publishes to npm**:
   - `@rustledger/wasm` - WASM bindings
   - `@rustledger/mcp-server` - MCP server
1. **Republishes the docs site**: [rustledger.github.io](https://rustledger.github.io/) serves the new release's `docs/` at `/`; `main`'s docs stay at `/next/`

## Code Style

- Run `cargo fmt` before committing
- Run `cargo clippy` to check for lints
- All code must pass CI checks

## Pull Request Process

### Creating a PR

1. Create a feature branch from `main`
1. Make your changes with clear, atomic commits
1. Ensure all tests pass: `cargo test`
1. For a user-visible change, add a changelog fragment
   `changelog.d/<section-key>/<slug>.md` (see
   [changelog.d/README.md](changelog.d/README.md)). Do not edit
   `CHANGELOG.md` itself: CI fails a PR that does, unless the maintainer
   applies the `changelog-direct` label.
1. Push and open a PR against `main`
1. Fill out the PR template completely

### Draft PRs

Use draft PRs for:

- Work in progress that needs early feedback
- Large changes you want to discuss before finalizing
- Experimental features

Convert to "Ready for review" when complete.

### Review Requirements

| PR Type | Required Approvals | Auto-merge |
|---------|-------------------|------------|
| Bug fix | 1 | Yes, after CI passes |
| Feature | 1 | No |
| Breaking change | 2 | No |
| Security fix | 1 | Yes, expedited |

### Review SLA

- **Initial review**: Within 48 hours
- **Follow-up reviews**: Within 24 hours
- **Urgent/security**: Same day

If your PR hasn't been reviewed, feel free to ping in the PR comments.

### What Reviewers Check

1. **Correctness**: Does the code do what it claims?
1. **Tests**: Are there sufficient tests for the changes?
1. **Beancount compatibility**: Does it match Python beancount behavior?
1. **Performance**: Any obvious performance regressions?
1. **Security**: Any potential vulnerabilities (especially in parser/loader)?
1. **Documentation**: Are public APIs documented?
1. **Style**: Does it follow project conventions?

### Merge Policy

- All CI checks must pass
- Required approvals must be obtained
- PR branch should be up-to-date with `main`
- Squash merge for single-purpose PRs
- Merge commit for multi-commit PRs that should preserve history

### After Merge

- Delete the feature branch
- Close related issues
- Update documentation if needed

## Plugin testing requirements

Native beancount plugins live in `crates/rustledger-plugin/src/native/plugins/` and are tested in `crates/rustledger-plugin/tests/native_plugins_test.rs`. Issue #992 surfaced a class of bug where a plugin silently emitted wrong output because the consumer ignored a discriminator field (`is_total`) and the test had a weak count assertion (`assert!(count >= 1)`). The plan in #992 documents the structural fixes; the requirements below codify them so future plugins don't regress.

### Required for every new or modified plugin

1. **Test matrix, not "happy path"**. Cover every input variant the plugin can encounter:
   - Each branch of every input enum (e.g. `@`, `@@`, cost, both, none for posting prices)
   - Edge cases (empty, zero, negative, missing optional fields)
   - Each output kind the plugin can emit

2. **Strict count assertions**. Use `assert_eq!(emitted.len(), 1)` — **never** `assert!(emitted.len() >= 1)`. The latter accepts both correct emission and over-emission, which is exactly the failure mode that hid the #992 double-emit bug.

3. **No `(partial)` test ports**. When porting tests from upstream beancount's `<plugin>_test.py`, port the **whole file** or document explicitly which cases are intentionally skipped and why. Test files with `// Converted from … (partial)` comments are no longer accepted.

4. **Differential coverage where applicable**. If your plugin reimplements a beancount built-in, drop a fixture under `tests/compatibility/files/plugins/<name>/` that enables the plugin via `plugin "..."` directive. The BQL compat harness (PR #1000, `scripts/compat-bql-test.py`) automatically diffs rledger's output against bean-check's. No new harness code is required — just the fixture.

5. **Type-driven exhaustive matching**. When consuming an enum-shaped input, use `match` and let the compiler enforce that every variant is handled. Don't extract a discriminator field manually and condition on it — that's the bug shape from #992. (Example: `PriceAnnotationData::view()` from `rustledger-plugin-types` returns a typed enum; new consumers should `match` on its arms rather than reading the underlying `is_total: bool`. The view API is added in PR #999.)

### For numeric plugins specifically

Plugins that compute new numbers from existing ones (`implicit_prices`, `unrealized`, `sell_gains`, `coherent_cost`, `check_average_cost`) MUST also include at least one property test (`proptest`) covering an algebraic invariant. Examples:

- `implicit_prices`: emitted price round-trips through `PriceDatabase` to the original
- `unrealized`: `Sum(realized) + Sum(unrealized) = Sum(total)` at any cutoff date
- `sell_gains`: gains posting balances the transaction
- `no_duplicates`: output has no duplicates by `(date, type, key fields)`

Property tests run 256 cases per CI run by default. They catch bugs example tests miss because the input space is too large to enumerate manually.

### When adding a new plugin

1. Implementation in `crates/rustledger-plugin/src/native/plugins/<name>.rs`
2. Tests at `crates/rustledger-plugin/tests/native_plugins_test.rs` covering the matrix above
3. Fixtures under `tests/compatibility/files/plugins/<name>/` if the plugin is a beancount reimplementation
4. At least one proptest case if numeric computation
5. Mutation-survival ≤ 10% on the new code. CI runs `cargo mutants` on every PR touching `crates/rustledger-plugin/src/native/plugins/*.rs` and **fails** if any plugin's survival rate exceeds 10%. The per-plugin floor is enforced by `scripts/per-plugin-mutation-report.sh`. See "Mutation testing" below for how to handle false-positive mutants.

### Mutation testing

`cargo mutants` mutates plugin code (e.g., flips a `>` to `>=`, replaces a function body with `Default::default()`) and runs the tests against each mutated version. A mutant that "survives" — i.e., the tests still pass after the mutation — is a sign that the tests don't actually constrain that piece of code.

The per-plugin floor is **≤10% survival rate**, computed as `missed / (caught + missed + timeout)`. Infrastructure files outside `src/native/plugins/` are reported but not enforced.

To run locally:

```bash
cargo mutants -p rustledger-plugin --all-features --jobs 4 --timeout 300
scripts/per-plugin-mutation-report.sh
```

Pass `--all-features` to `cargo mutants` itself, not after `--`: after `--` it reaches `cargo test` only, so each test phase rebuilds the crate with all features and can run into the timeout. `.cargo/mutants.toml` sets `copy_vcs = true`, which the parser's baseline needs.

CI mutates each crate in its own shards (`.github/workflows/mutation.yml`) and fails a shard whose unmutated baseline did not pass, or that tested no mutant, so a sweep that measured nothing no longer goes green.

When you see a missed mutant, prefer **tightening the test** to catch it. Sometimes that's not possible — for instance, a mutation that produces semantically-equivalent behavior (e.g., `vec![]` vs `Vec::new()`) or a code path only reachable from a different crate. For those, annotate the function with a `#[mutants::skip]` attribute and a leading `// reason:` comment:

```rust
// reason: function body returns the same canonical empty value either way;
// no test can distinguish vec![] from Vec::new() at this call site.
#[mutants::skip]
fn some_function() -> Vec<T> { Vec::new() }
```

The reason is required so future readers understand why the function is exempt. The annotation applies to whole functions, not individual expressions.

### Why these requirements exist

See issue #992, which traced a single rendering bug to a chain of mutually-reinforcing test gaps:

- `(partial)` upstream test port (only the cost path was covered, not `@`/`@@`)
- `assert!(count >= 1)` — accepted both 1 emission AND 100 emissions
- Two parallel implementations of the same logic (plugin path vs query path) that diverged because nothing tied them together
- `is_total: bool` consumed without exhaustive matching

Each requirement above closes one of those gaps. Following all of them eliminates the bug class structurally.

## LSP testing requirements

Changes under `crates/rustledger-lsp/` must follow the layered testing
strategy documented in
[`docs/development/lsp-support.md`](docs/development/lsp-support.md).

In short:

1. **Handler unit tests** for handler-level logic (e.g. lens text,
   range computation). Goes in `crates/rustledger-lsp/src/handlers/*.rs`.

2. **Protocol integration tests** for anything that touches message
   sequencing, cancellation, or multi-message flows. Goes in
   `crates/rustledger-lsp/tests/lsp_protocol.rs` and the
   `tests/lsp_protocol/` directory. Use the `LspTestClient` harness;
   do not roll your own message-pumping loop.

3. **Manual smoke** in nvim and VS Code before merging anything that
   changes client-visible UX (lens titles, diagnostic shape,
   completion items, etc.). Smoke steps are in `lsp-support.md`.

If you found a real-world bug specific to a client (nvim's cancellation
behavior, VS Code's resolve ordering, etc.), encode the client pattern
as a quirk in `crates/rustledger-lsp/tests/lsp_protocol/quirks.rs` so
the next regression is caught automatically. See #1245 / #1253 for
worked examples.

## Questions?

Open an issue or discussion on GitHub.
