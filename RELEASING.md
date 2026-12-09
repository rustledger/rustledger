# Releasing rustledger

How to cut a new release of rustledger.

## Overview

Releases are cut manually:

1. Bump versions across the workspace and npm packages, render the release
   notes from the changelog fragments, then fold the fragments into
   `CHANGELOG.md`.
1. Run a pre-flight smoke check (`tsc`, `wasm-pack build`, a dry run of the
   release build) — catches the surfaces CI doesn't exercise per-PR.
1. Open a `chore: release vX.Y.Z` PR and merge it once CI is green.
1. Push the `vX.Y.Z` tag. `release-build.yml` builds everything, creates the
   GitHub Release as a draft, attaches every asset, its SBOM and its
   provenance attestations, and only then publishes it, which triggers the
   publish workflows.

There is no automatic version-bump bot. We removed `release-plz` because it was creating more friction than it was saving.

## Release Process

### 1. Decide the version

Pick a version per [SemVer](https://semver.org/):

- **Major** (`1.0.0`): breaking API change.
- **Minor** (`0.X.0`): new feature, backward compatible.
- **Patch** (`0.0.X`): bug fix only.

You are responsible for deciding what counts as breaking — there is no automated semver check on PRs. If you want to verify, run it locally:

```bash
cargo install cargo-semver-checks
cargo semver-checks check-release --feature-group all-features
```

(That is the Rust API. The component's WIT contract *is* checked
automatically; see below.)

#### WIT contract

The component's WIT contract (`crates/rustledger-ffi-component/wit/`, package
`rustledger:ledger@X.Y.Z`) has its own version, separate from the crates', and
rustledger owns it, not its embedders. That version is checked automatically:

- **Rule.** A change that breaks an embedder built against the baseline
  contract needs a breaking bump of the `package` version: the next MAJOR
  (the next minor while the major is 0), with `API_VERSION` in
  `crates/rustledger-ffi-component/src/lib.rs` to match. Breaking means what
  the Component Model says: a removed or renamed export, function or type; any
  changed function signature (parameter names included); any added, removed,
  reordered or retyped record field, variant case, enum case or flag (the
  Component Model has no record- or variant-width subtyping, so even a new
  `option<…>` field breaks); a function added to the `host` import (the
  embedder must now provide it). New exported functions, types and
  interfaces, and a host function the component no longer needs, are
  compatible. The separate `WIT version gate` ratchet still requires *some*
  bump for any interface change; a compatible one takes a minor bump.
- **How.** `wit-contract-check` (crate `rustledger-wit-contract`) asks
  `wit_component::semver_check`, the Component Model validator run over two
  synthesized components, whether the new contract can stand in for the old
  one, and lists every changed item with the same classification. If the
  validator rejects something the list calls compatible, its error is listed
  as a breaking item, so the verdict is always the validator's. Doc comments
  are ignored; a rename shows as a removal plus an addition.
- **On every PR** touching the contract, its checker, `Cargo.lock` or
  `ci.yml`, the `WIT contract` job compares with the merge base, and
  `build` fails if it did not run and pass. Each breaking PR bumps the major
  itself, as #2946 (4.0.0) and #3176 (5.0.0) did within one release.
- **At release**, `release-build.yml`'s validate-version job compares the tag
  with the previous release tag, refuses a breaking change without the bump
  (dry runs included), and hands its list to the `Create Release` job, which
  puts it into the release notes under **Breaking WIT contract changes
  (`rustledger:ledger@<old>` -> `@<new>`)**, with the compatible additions
  folded underneath. Nothing to write by hand; to preview it in the release
  PR, run:

  ```bash
  cargo run -q -p rustledger-wit-contract --bin wit-contract-check -- \
    --base "$(git describe --tags --abbrev=0 --match 'v[0-9]*.[0-9]*.[0-9]*')"
  ```

Why: rustfava pinned v0.24.0's contract (3.11.0) and failed to start against
v0.25.0's component (5.0.0), and nothing in this repository's process had
said what changed. The check lists v0.24.0 -> v0.25.0 as fourteen breaking
items (seven `builder`/`format` signatures, seven record fields), and it fails
#2588's shape: `note-dir` gained `tags` and `links` under a minor bump
(3.13.0 -> 3.14.0).

### 2. Bump versions

Bump the Cargo surface with `cargo set-version` (in the dev shell). Do not
hand-edit it: there are 17 crates carrying a literal `version`, plus 15
`[workspace.dependencies]` entries whose pinned version must match, and
`cargo publish` rejects a crate whose dep version disagrees with what is on
crates.io.

```bash
cargo set-version 0.22.0     # workspace package version, every member's
                             # `[package] version`, and the sibling pins
                             # under `[workspace.dependencies]`
cargo check --workspace      # refreshes Cargo.lock
```

`cargo set-version` does **not** touch these, and each has broken a release
before:

- **`packages/mcp-server/package.json`** — bump `version` only. It is a
  standalone npm package whose version comes from no Cargo.toml.

  **Leave the `@rustledger/wasm` dependency alone**, and leave
  `package-lock.json` alone with it. That version does not exist on npm until
  the publish workflow's earlier job puts it there, so a manifest naming it
  cannot install: `npm ci` fails `ETARGET`, which fails the `MCP Server` CI
  job, which `build` requires — and the release PR can never merge.
  `release-publish.yml` sets the dependency to the release version itself,
  just before its `npm install`, the same way it force-syncs the package
  version.

  Both force-syncs exist because the manual step was missed: v0.17.0 shipped
  with `package.json` still at 0.16.5, so `@rustledger/mcp-server@0.17.0` was
  never published. The dependency one was added during the v0.22.0 cut, which
  was the first release after the `MCP Server` gate landed (#1885) and so the
  first to hit the deadlock.
- **`packaging/rpm/rustledger.spec`** — `Version`, the `Source0` URL, and the
  `%setup -n rustledger-X.Y.Z` directory all hardcode the version. COPR pulls
  this from the release tag, so missing it means COPR keeps building the old
  version — which is what happened between v0.16.5 and v0.21.0. Also check
  `BuildRequires: rust >= X.Y` against `[workspace.package].rust-version`: an
  out-of-date pin makes COPR fail at parse time on edition2024 syntax (#927).
- **`.claude-plugin/marketplace.json`** — the Claude Code plugin that serves
  the agent skill (`rledger@rustledger`). Set the `rledger` entry's `version`
  to the new version and its `source.ref` to the new tag (`"0.22.0"` and
  `"v0.22.0"`). Claude Code installs the skill from that tag, so plugin users
  get the skill that matches the released `rledger`, and it offers an update
  only when `version` changes. `skill_drift_test` fails the release PR if
  either still names the old version, and `release-build.yml`'s
  validate-version job refuses the tag. Until the tag is pushed, an install
  from `main` cannot find the ref, so push the tag promptly after merging.
- **`skills/rledger/.claude-plugin/plugin.json`** — the same plugin's own
  manifest, which the Claude plugin directory reads. Set its `version` to the
  new version too. `skill_drift_test` fails if it differs from the workspace
  version or from the marketplace entry, and the validate-version job refuses
  the tag.
- **Nine standalone lockfiles.** Every `Cargo.lock` outside the root belongs
  to a nested project that is not a workspace member — the four `fuzz`
  targets, three test fixtures (the two `sample_stub`s and the plugin
  `conformance` fixture), and the two `examples/wasm-*`
  templates. Each records path-dependent `rustledger-*` versions, and neither
  `cargo set-version` nor `cargo check --workspace` touches any of them.
  Regenerate them all:

  ```bash
  for lock in $(git ls-files '*Cargo.lock' | grep -v '^Cargo.lock$'); do
    cargo update --manifest-path "$(dirname "$lock")/Cargo.toml" --workspace
  done
  ```

  `--workspace` updates only the path dependencies, leaving third-party
  versions alone, so this cannot smuggle an unrelated dependency bump into a
  release commit.

  This is not theoretical bookkeeping: `crates/rustledger-ffi-wasi/fuzz/Cargo.lock`
  was still recording `0.20.2` two releases after that version shipped,
  because the instructions here named no such file. Only the two fixture
  locks moved in the v0.21.0 release commit, which is what a hand-maintained
  list of files looks like when it drifts.

Not bumped here: `packages/vscode/package.json` (synced from the release tag
at build time), the AUR `PKGBUILD`s under `packaging/arch/` (`release-publish.yml`
`sed`-bumps them), and the Homebrew formula (homebrew-core **autobumps** —
BrewTestBot opens the PR itself, roughly every 3 hours).

`crates/rustledger-lsp/Cargo.toml` carries a comment worth reading before you
try to hand-set a crate's version to signal a breaking change: the workspace
runs in lockstep, `cargo set-version` overwrites anything hand-written, and the
only result is a downstream pin no published crate can satisfy. Breaking
changes belong in the release notes.

**Render the release notes, then fold the changelog fragments into
`CHANGELOG.md`.** PRs do not edit `CHANGELOG.md`; each adds its entry under
`changelog.d/` (see [changelog.d/README.md](changelog.d/README.md)), and the
release PR is where they are assembled, so the tag carries a complete
changelog. The same fragments are the release's notes, so render them
**first**: `assemble` deletes them.

```bash
nix shell nixpkgs#python3 -c python3 -I scripts/changelog.py check
# 1. Release notes, from the fragments, before they are deleted:
nix shell nixpkgs#python3 -c python3 -I scripts/changelog.py notes -o .github/release-notes/vX.Y.Z.md
# 2. Fold the fragments into CHANGELOG.md (deletes them):
nix shell nixpkgs#python3 -c python3 -I scripts/changelog.py assemble --dry-run   # review
nix shell nixpkgs#python3 -c python3 -I scripts/changelog.py assemble
```

`notes` writes Breaking first, then Added, Fixed, Performance and the other
sections, each newest first. Read it and edit it if you like; it is the
release page's text. The release adds GitHub's list of merged PRs under it,
folded. `release-build.yml` refuses a tag whose
`.github/release-notes/<tag>.md` is missing, a minute into the run, before
anything is built.

`assemble` puts each fragment at the top of its section, newest first, and
deletes the fragments; commit the notes file, `CHANGELOG.md` and the deletions
with the version bump. The order is the point: notes, then assemble, then
commit, then tag. The `Changelog` CI
job accepts the `CHANGELOG.md` edit because the same change deletes
fragments. Run it again right before merging if PRs with fragments merged in
the meantime: a fragment merged after the release PR stays in `changelog.d/`
for the next release, which is harmless but leaves it out of this one.

The maintainer may also assemble between releases, as an ordinary PR, when
`changelog.d/` grows long. Nothing assembles on its own: no bot commits to
`main`. An interim assembly takes those entries out of the next release's
notes, so render them first (`notes -o .github/release-notes/unreleased.md`)
and paste that file into the release's notes when you cut it.

### 3. Pre-flight smoke check

Before opening the release PR, build the things CI doesn't exercise on every PR. The mcp-server in particular has its own `tsc` step that the regular CI matrix doesn't run, and a TS error there silently blocks `Publish MCP server to npm` (this hid an `amount`/`date` type bug across both v0.13.0 and v0.14.0 — see #926).

```bash
# Every publishable crate must already EXIST on crates.io. Trusted
# publishing cannot create one, so a crate added since the last release fails
# the crates.io job part-way through and takes every dependent crate down with
# it — which is how v0.22.0 broke, with rustledger-returns and
# rustledger-budget never published. Without `--check-registry` this is the
# offline per-PR check that the workflow publishes the whole workspace.
python3 scripts/check-publish-crates.py --check-registry

# Package every crate, in the order the release will publish them, without
# uploading: catches a manifest crates.io would refuse, or a dependency cycle,
# before the tag. Unpublished sibling versions resolve locally.
cargo publish --workspace --dry-run --locked --no-verify

cargo check --workspace --all-features --all-targets

# mcp-server: needs @rustledger/wasm@<previous version> available on npm to install.
# If you've already bumped the dep to ^X.Y.Z (which doesn't exist yet),
# revert that line, build, then re-apply before committing.
( cd packages/mcp-server && npm ci && npm run build )

# wasm: catches breakage in the browser target (e.g., the jiff `js` feature
# regression in #925).
( cd crates/rustledger-wasm && wasm-pack build --target web --release )
```

Then dry-run the release build on the release branch once it is pushed. No PR
job builds the cross-compiled targets, the macOS and Windows PGO steps or the
packaging, so without this the tag is the first time they run. A dry run
builds every artifact the release would, from any ref, and creates no release
and publishes nothing:

```bash
gh workflow run release-build.yml -f tag=release/vX.Y.Z -f dry_run=true
gh run list --workflow=release-build.yml --limit 1   # then `gh run watch <id>`
```

The archives stay on the run as workflow artifacts (`gh run download <id>`),
labelled `v0.0.0-dry-run` since a branch name is not a version, if
you want to try one. A dry run skips the tag-versus-crate version check; the
real run still makes it.

### 4. Open a release PR

```bash
git switch -c release/v0.14.0
git add -A
git commit -m "chore: release v0.14.0"
git push -u origin release/v0.14.0
gh pr create --title "chore: release v0.14.0" --body "Bump to v0.14.0."
```

Wait for CI to go green, then merge.

### 5. Tag the release

After the PR merges, fast-forward your local `main` and push the tag on that
exact commit, so it can't drift onto something merged later:

```bash
git switch main
git pull --ff-only origin main
git tag -a v0.14.0 -m v0.14.0 "$(git rev-parse HEAD)"
git push origin v0.14.0
```

Do **not** `gh release create`: the build creates the release itself, as a
draft, and publishes it once it is complete. A release published by hand
would have no assets for the 20–30 minutes the build takes, and with
immutable releases on (below) the build could not add any.

The tag push starts a chain of **three** workflows:

- `release-build.yml` — builds binaries for all 8 platforms (the Windows ones Authenticode-signed through SignPath once configured; see [Windows code signing](#windows-code-signing)), the WASM package, the FFI-Component (wasip2) wasm, and the VS Code extension; then, in its `Create Release` job, writes `SHA256SUMS` and the CycloneDX SBOM, signs build provenance for every asset and every binary in the archives, creates the release as a **draft** with the notes from `.github/release-notes/<tag>.md` and every asset, checks the draft has them all, and publishes it.
- `release-publish.yml` — distributes to crates.io, npm, Docker, Scoop, COPR, AUR and winget (Homebrew autobumps separately). `openvsx-publish.yml` publishes the VS Code extension to Open VSX on the same release event.
- `release-test.yml` — fires on `workflow_run` once Release Publish *completes*, success **or** failure, and checks the published channels actually serve the new version. It used to run only on success, so one expired packaging credential could suppress the verification entirely: at v0.22.0 a stale COPR token failed the run and nothing checked crates.io or npm at all. This is the one that catches a publish that "succeeded" without shipping: v0.17.0 passed build and publish while `@rustledger/mcp-server@0.17.0` was never published, because `package.json` was still 0.16.5.

They run in sequence: `release-publish.yml`, `openvsx-publish.yml` and `bench.yml` start on
the release's `published` event, which `release-build.yml` sends only once every
asset is attached, and the docs site's stable channel (`/`) is rebuilt from
`releases/latest` by `release-publish.yml`'s `trigger-website` job. The full
release takes ~45–60 minutes.

**Immutable releases are expected to be on** (repository Settings → General →
Releases). With them, a published release's assets and tag cannot change, which
is why the build publishes only a complete draft. A broken release is fixed
with a new patch release, not by replacing assets.

`rustledger-ffi-component-<tag>.wasm` must end up attached to the release —
rustfava and the desktop app resolve it from there, so a build that drops it
breaks them without failing anything here.

### 6. Verify

```bash
gh run list --workflow=release-build.yml --limit 1
gh run list --workflow=release-publish.yml --limit 1
gh run list --workflow=release-test.yml --limit 1   # runs after publish

# After publish completes, confirm npm `latest` moved
npm view @rustledger/wasm version
npm view @rustledger/mcp-server version

# Provenance: every asset and every binary in the archives is attested.
gh release download vX.Y.Z -p 'rustledger-vX.Y.Z-x86_64-unknown-linux-gnu.tar.gz'
gh attestation verify rustledger-vX.Y.Z-x86_64-unknown-linux-gnu.tar.gz --repo rustledger/rustledger

# The FFI component artifact rustfava and desktop depend on. Exact match:
# the release also carries `...wasm.sha256`, so a substring grep passes when
# only the checksum was uploaded and the wasm itself is missing.
gh release view vX.Y.Z --json assets --jq '.assets[].name' \
  | grep -Fxq "rustledger-ffi-component-vX.Y.Z.wasm" && echo "component attached"
```

Both npm queries should return the new version. Check all three workflows —
`release-test.yml` is the only one that looks at what the registries actually
serve, so a green build and publish on their own do not mean the release
shipped.

Then read rustfava's bump PR. `release-publish.yml`'s `update-rustfava` job
dispatches the release to rustfava, whose `update-rustledger.yml` bumps
`RUSTLEDGER_VERSION` and opens a PR that runs rustfava's suite against the new
release, with its snapshots refreshed. This is the only place the release meets
rustfava: no PR check runs rustfava's suite any more (#2739). A new assertion
failure there is a regression; a snapshot diff should match a `CHANGELOG.md`
entry.

Finally, re-pin the instruction-count baseline to the new release: dispatch
`profile.yml` with `baseline_ref` set to the new tag, download the
`perf-baseline-candidate` artifact, and commit it as
`scripts/perf-baseline.json` in a reviewed PR. Workloads added since the last
pin are listed under `excluded` until this is done (see
[Benchmarking](docs/development/benchmarking.md)).

## What Gets Released

### Binaries

| Platform | Target | Runner | Built with | Profile (LTO) | PGO | mimalloc | Needs |
|----------|--------|--------|------------|---------------|-----|----------|-------|
| Linux x64 | `x86_64-unknown-linux-gnu` | ubuntu-latest | cargo-zigbuild | `release-linux` (fat) | yes | yes | glibc 2.28 |
| Linux x64 (static) | `x86_64-unknown-linux-musl` | ubuntu-latest | cargo-zigbuild | `release-linux` (fat) | no | yes | — |
| Linux ARM64 | `aarch64-unknown-linux-gnu` | ubuntu-24.04-arm | cargo-zigbuild | `release-linux` (fat) | yes | yes | glibc 2.28 |
| Linux ARM64 (static) | `aarch64-unknown-linux-musl` | ubuntu-24.04-arm | cargo-zigbuild | `release-linux` (fat) | no | yes | — |
| macOS x64 | `x86_64-apple-darwin` | macos-latest (arm64) | cargo | `release` (thin) | no | yes | — |
| macOS ARM64 | `aarch64-apple-darwin` | macos-latest | cargo | `release` (thin) | yes | yes | — |
| Windows x64 | `x86_64-pc-windows-msvc` | windows-latest | cargo (cargo-pgo) | `release` (thin) | yes | yes | — |
| Windows ARM64 | `aarch64-pc-windows-msvc` | windows-latest (x64) | cargo | `release` (thin) | no | yes | — |

**glibc floor.** The Linux glibc binaries are linked by cargo-zigbuild against
glibc 2.28 (`--target <triple>.2.28`), so they run on RHEL/Rocky 8, Debian 10,
Ubuntu 20.04 and anything newer. A native `cargo build` would link the runner's
glibc instead: v0.24.0's x86_64 binary, built on ubuntu-latest, needed
GLIBC_2.39 and did not start on Ubuntu 22.04, Debian 12 or RHEL 9. Three checks
keep it: `scripts/check-glibc-floor.sh` reads every Linux binary's symbol
versions in the build (`GLIBC_FLOOR` in `release-build.yml`); the
`test-old-glibc` job runs the binaries in Debian 10 and Rocky Linux 8 before
the release is created (dry runs too); and the `glibc floor` PR workflow does a
fast x86_64 build and both checks whenever a dependency or the release recipe
changes. The Linux PGO recipe instruments with plain `cargo` and optimizes
through zigbuild (see `scripts/pgo-build.sh`).

Each archive has a `<archive>.sha256` beside it, and `SHA256SUMS` covers every
asset of the release at once (`sha256sum -c SHA256SUMS --ignore-missing`).

Each archive has a `<archive>.sha256` beside it, and `SHA256SUMS` covers every
asset of the release at once (`sha256sum -c SHA256SUMS --ignore-missing`).

Each archive has a `<archive>.sha256` beside it, and `SHA256SUMS` covers every
asset of the release at once (`sha256sum -c SHA256SUMS --ignore-missing`).

Every asset, and every binary inside the archives, has a signed SLSA build
provenance attestation (`actions/attest-build-provenance`), checkable with
`gh attestation verify <file> --repo rustledger/rustledger`; the Sigstore
bundle is attached as `rustledger-<tag>.sigstore.json` for offline checks. The
release also carries `rustledger-<tag>.cdx.json`, a CycloneDX SBOM of exactly
what `rledger` links (`scripts/release-sbom.sh`; `rledger-lsp` is not covered yet).

### VS Code extension

`rustledger-vscode.vsix` is built and attached to the release. The extension version is auto-synced from the release tag (e.g., `v0.14.0` → extension version `0.14.0`).

Distributed through the GitHub Release and [Open VSX](https://open-vsx.org/extension/rustledger/rustledger-vscode) (VSCodium, Cursor, Windsurf, Gitpod, Theia), not the VS Code Marketplace. The `openvsx-publish.yml` workflow uploads the release's own vsix, checked against its `.sha256` and its version against the tag, so both channels serve the same bytes. It runs on a published release (or a dispatch naming a tag), so a dry run of `release-build.yml` never reaches it. It authenticates with Open VSX trusted publishing, no token; see [Trusted Publishing](#trusted-publishing) for why it is a workflow of its own. Open VSX installs are updated by the editor; users of the GitHub vsix rely on the extension's built-in update check, which stays quiet on an Open VSX install.

#### Open VSX setup (one-time, maintainer)

Done on 2026-12-06: the `rustledger` namespace was granted via [EclipseFdn/open-vsx.org#16771](https://github.com/EclipseFdn/open-vsx.org/issues/16771), and the trusted publisher is registered (owner `rustledger`, repository `rustledger`, workflow `openvsx-publish.yml`, no environment). The steps are kept as reference, for re-creating the registration or setting up another namespace.

1. Sign in at <https://open-vsx.org> with the GitHub account that will own the namespace, and sign the Eclipse Foundation Open VSX Publisher Agreement (Settings → Profile; it needs an Eclipse account linked to that GitHub account).
1. Create an access token: Settings → Access Tokens → Generate New Token.
1. Create the `rustledger` namespace (it must match `publisher` in `packages/vscode/package.json`, case included): `npx ovsx@1.4.0 create-namespace rustledger -p <token>`.
1. Optionally claim it so the extension shows as verified: open a "Namespace access" issue at <https://github.com/EclipseFdn/open-vsx.org/issues>.
1. Publish the first version by hand with the token. Open VSX accepts a trusted publisher only for an extension that already has a version:
   ```bash
   gh release download vX.Y.Z -p 'rustledger-vscode.vsix*'
   sha256sum -c rustledger-vscode.vsix.sha256
   npx ovsx@1.4.0 publish rustledger-vscode.vsix -p <token>
   ```
1. Register the trusted publisher: <https://open-vsx.org/user-settings/trusted-publishers> → namespace `rustledger` → GitHub Actions, with owner `rustledger`, repository `rustledger`, workflow filename `openvsx-publish.yml`, no environment. Names are matched exactly, case included.
1. Revoke the access token (Settings → Access Tokens). Nothing uses it from here on.

#### Re-publishing a version

If the release-triggered run failed, or a version is missing from Open VSX, dispatch the workflow with the tag:

```bash
gh workflow run openvsx-publish.yml -f tag=vX.Y.Z
```

It publishes that release's own vsix, so it is safe to repeat: `--skip-duplicate` keeps the run green when the version is already there.

Keep at least one version of the extension on Open VSX: if every version is deleted, the trusted-publisher registration silently stops working. Registrations cannot be edited; to change one, delete it and register again.

### winget

The package is `rustledger.rustledger` in [microsoft/winget-pkgs](https://github.com/microsoft/winget-pkgs): the release's Windows x64 and ARM64 zips, as a portable install of `rledger`, `rledger-lsp` and `ag-rledger`, with the VC++ 2015+ runtime as a dependency. The `update-winget` job in `release-publish.yml` opens the winget-pkgs PR for each release with a pinned `wingetcreate`; Microsoft's validation and moderators merge it, usually within a day or two.

The first version has to be submitted by hand: [`packaging/winget/README.md`](packaging/winget/README.md) has the manifests and the steps. Until it is merged, `update-winget` skips with a warning.

#### winget setup (one-time, maintainer)

1. On the GitHub account that will open the PRs, fork <https://github.com/microsoft/winget-pkgs> (wingetcreate also forks on first use).
1. Create a **classic** personal access token on that account with only the `public_repo` scope. Fine-grained tokens cannot open PRs on a repository the account does not own.
1. Store it: `gh secret set WINGET_TOKEN`.

### Windows code signing

The Windows `build` jobs in `release-build.yml` Authenticode-sign
`rledger.exe`, `rledger-lsp.exe` and `ag-rledger.exe` through the
[SignPath Foundation](https://signpath.org/) (#3355), between building them and
zipping them, so the zip, its `.sha256`, `SHA256SUMS`, the attestations and the
winget and Scoop hashes all cover the signed files. Each Windows target makes
its own signing request: two per release. The public policy page the
Foundation requires is [docs/reference/code-signing.md](docs/reference/code-signing.md).
What SignPath may sign is [`.github/signpath/artifact-configuration.xml`](.github/signpath/artifact-configuration.xml),
a copy of the project's artifact configuration in SignPath: change both together.

The Foundation signs only files with a product name and version. Each `.exe`
carries a Windows version resource, embedded by `crates/rustledger/build.rs`
and `crates/rustledger-lsp/build.rs`: ProductName `rustledger`, a
FileDescription and OriginalFilename of its own, and ProductVersion and
FileVersion equal to what `--version` prints (a nightly's
`RLEDGER_BUILD_VERSION`; the numeric FILEVERSION is `major.minor.patch.0`).
The build job's "Check the Windows version information" step asserts all of
it before signing, as does `ci.yml`'s `lsp-platform` job on every PR, and
passes the version to SignPath as the artifact configuration's `version`
parameter. The configuration restricts each file to `product-name`
`rustledger`, its own `original-filename` and `product-version` `${version}`.
**The XML in SignPath must match the repository's copy**: an older
configuration without the `version` parameter may reject the request's
parameter, and one without the restrictions does not enforce them.

It is **off until configured**, and the repository settings are the switch:

| Name | Kind | Purpose |
|------|------|---------|
| `SIGNPATH_API_TOKEN` | secret | API token of the SignPath CI user (submitter on both policies) |
| `SIGNPATH_ORGANIZATION_ID` | variable | SignPath organization ID |
| `SIGNPATH_PROJECT_SLUG` | variable | SignPath project slug |
| `SIGNPATH_SIGNING_POLICY_SLUG` | variable | The release policy (production certificate). **Setting it turns signing on for releases.** |
| `SIGNPATH_TEST_SIGNING_POLICY_SLUG` | variable | The test policy (self-signed test certificate), used only by a `sign_test` dry run |
| `SIGNPATH_ARTIFACT_CONFIGURATION_SLUG` | variable, optional | Unset: the project's default artifact configuration |
| `SIGNPATH_EXPECTED_SIGNER` | variable, optional | Substring the release signature's subject must contain (default `CN=SignPath Foundation`) |
| `SIGNPATH_TEST_EXPECTED_SIGNER` | variable, optional | The same for the test certificate (unset: not checked) |
| `SIGNPATH_REQUIRE_TRUSTED_CHAIN` | variable, optional | `false` lets a release ship a signature Windows does not trust; an escape hatch, never the normal state |

What each run does:

- **Release, `SIGNPATH_SIGNING_POLICY_SLUG` unset**: unsigned, exactly as
  before, with a "Windows binaries not signed" notice in the job log.
- **Release, set**: signs with the release policy. The request waits for an
  approver to approve it in SignPath (up to an hour; the Windows jobs' timeout
  is 150 minutes). The job then checks that exactly the three binaries came
  back changed, all signed by one certificate, `Get-AuthenticodeSignature`
  status `Valid` (a chain Windows trusts), timestamped, and a signer subject
  containing `SIGNPATH_EXPECTED_SIGNER`; it also runs the x86_64 ones. If the
  secret or another variable is missing, or SignPath fails, times out or is
  down, **the build fails; it never ships unsigned once configured.**
- **Dry run or nightly**: never signs (a nightly would otherwise ask for an
  approval every night, and gets no secret from `nightly.yml` anyway).
- **Dry run with `sign_test`**: signs with the test policy, to exercise the
  whole integration before a release. The test certificate is self-signed, so
  only presence, integrity and one certificate are checked, not the chain:
  `gh workflow run release-build.yml -f tag=main -f dry_run=true -f sign_test=true`.

Turning it on: configure SignPath and set everything **except**
`SIGNPATH_SIGNING_POLICY_SLUG`, prove it with a `sign_test` dry run, and set
`SIGNPATH_SIGNING_POLICY_SLUG` only once the release policy has the
production certificate.

During a release, approve both signing requests in SignPath (the job log links
each one) while the Windows jobs wait.

If SignPath is down, or a request was rejected or not approved in time, the
release stays unpublished (the `release` job never ran). Re-run the failed jobs
once it is back; if the SignPath policy refuses re-runs (`disallow_reruns`),
start a fresh run instead: `gh workflow run release-build.yml -f tag=vX.Y.Z`.
To release unsigned on purpose, `gh variable delete SIGNPATH_SIGNING_POLICY_SLUG`,
re-run, and set it again afterwards.

If the action fails reading the GitHub artifact (403), give the `build` job
`actions: read`, and `nightly.yml`'s `binaries` job the same (a called
workflow cannot get more than its caller grants). SignPath's docs require it
only for private repositories, so it is not set.

### Package managers

| Channel | Registry/Repo |
|---------|---------------|
| crates.io | `rustledger`, `rustledger-*` |
| npm | `@rustledger/wasm`, `@rustledger/mcp-server` |
| Docker | `ghcr.io/rustledger/rustledger` |
| Homebrew | `homebrew-core` (official) |
| Scoop | `rustledger/scoop-rustledger` |
| COPR | `copr.fedorainfracloud.org/coprs/robcohen/rustledger` |
| AUR | `rustledger`, `rustledger-bin` |
| Open VSX | `rustledger.rustledger-vscode` |
| winget | `rustledger.rustledger` (PR to `microsoft/winget-pkgs`) |

## Trusted Publishing

crates.io and npm both use OIDC trusted publishing — no API tokens required:

- **crates.io**: `rust-lang/crates-io-auth-action` for tokenless publishing.
- **npm**: `npm publish --provenance` with OIDC.

Trusted-publish tokens are publish-scoped only — they cannot run `npm dist-tag`. The publish workflow handles `latest`-tag correctness at publish time by refusing to publish a version older than the registry's current `latest`. Post-hoc retagging via the workflow isn't possible without a long-lived `NPM_TOKEN`.

**Open VSX** also uses GitHub OIDC trusted publishing (`npx ovsx publish --trusted-publishing`), from its own workflow file, `openvsx-publish.yml`, never a job in `release-publish.yml`. A trusted publisher on each registry names one workflow file, and an OIDC token names the file that minted it. crates.io and npm trust `release-publish.yml`; Open VSX trusts `openvsx-publish.yml`. So the Open VSX job, which runs `npx ovsx` with dependencies npm resolves at run time, can mint a token Open VSX accepts and that crates.io and npm both refuse. Moving that job into `release-publish.yml` would hand it the power to publish crates; keep it separate.

## Nightly builds

`nightly.yml` publishes a build of `main` to a separate repository,
[rustledger/rustledger-nightly](https://github.com/rustledger/rustledger-nightly),
so this repository's Releases hold only real releases. A nightly is an
unsupported snapshot of `main`; its README says so and tells users to take a
release for anything that matters.

**What it builds.** `nightly.yml` calls `release-build.yml` (`workflow_call`)
as a dry run, so a nightly is built exactly as a release is: the eight targets
with PGO, cargo-zigbuild and the glibc 2.28 floor, WASM, the FFI component, the
vsix, the SBOM and `SHA256SUMS`. It passes three inputs a tagged release never
sets:

| Input | Nightly value | Effect |
|-------|---------------|--------|
| `asset_tag` | `nightly` | Asset names: `rustledger-nightly-<target>.tar.gz`, `rustledger-nightly.cdx.json`, ... The names are the same every night, so `releases/latest/download/<asset>` always serves the newest. |
| `build_version` | `<crate version>-nightly.<YYYYMMDD>+<10-char sha>` | Exported as `RLEDGER_BUILD_VERSION` to every build; `rledger`, `ag-rledger` and `rledger-lsp` report it instead of the crate version (`rustledger::VERSION`, `rustledger_lsp::VERSION`). Also the wasm and vsix package version, without the `+<sha>`. `test-old-glibc` fails the build if a binary does not report it. |
| `attest` | `true` when publishing | Signs build provenance in this repository, as for a release, so `gh attestation verify <file> --repo rustledger/rustledger` works on a nightly. |

**When it publishes.** Daily at 01:17 UTC, and on dispatch. The `Decide` job
skips the night when main's HEAD already has a nightly (the commit is recorded
in each nightly's notes as `<!-- nightly-sha: ... -->`) or when HEAD's required
checks, `build` and `Python-gated cargo tests`, are not both green. A
scheduled run publishes; a dispatch publishes only with `publish=true`:

```bash
# Dry run from any branch: builds everything, renders the notes, publishes nothing.
gh workflow run nightly.yml --ref <branch>
# Publish now, from main (force skips the same-commit and green-checks gates).
gh workflow run nightly.yml --ref main -f publish=true
gh workflow run nightly.yml --ref main -f publish=true -f force=true
```

**What it publishes.** A release tagged `nightly-YYYY-MM-DD` (a second build
the same day gets `.2`, then `.3`), not a prerelease and marked latest, with
every asset a release carries plus the Sigstore bundle
`rustledger-nightly.sigstore.json`. The notes give the commit, the
`--version` string, the commits since the previous nightly (titles with links
to their PRs here) and the workflow run. Only the newest 14 nightlies are
kept; older releases are deleted together with their tags, which is why
immutable releases stay **off** in the nightly repository.

**The Nix flake.** The nightly repository is also a Nix flake of the newest
nightly's prebuilt binaries (`nix run github:rustledger/rustledger-nightly`;
its README has the rest). `flake.nix` and `package.nix` there change rarely;
what changes each night is `nightly.json`: the dated tag, the version, the
commit, and per Nix system the archive URL at the dated tag and its SRI hash
(the archive's sha256 from `SHA256SUMS`). Linux takes the static musl
archives, macOS the apple-darwin ones. The publish job writes it (a dry run
too, into its summary) and, when publishing, commits it to the nightly
repository through the contents API as `nightly <date> (<sha>)`, skipping the
commit when the file already says the same. Because the flake names a dated
tag, the prune cannot break it while `nightly.json` names the newest. The
flake's nixpkgs input is pinned to the 26.05 stable branch, the last to
evaluate x86_64-darwin; moving it past 26.05 means dropping x86_64-darwin from
the systems the publish job writes.

**What it never does.** Publish to crates.io, npm, Homebrew, Scoop, winget,
COPR, AUR, Open VSX or Docker. Those all hang off `release-publish.yml`, which
listens for releases of this repository only.

**Access.** The publish job uses the release workflow's GitHub App
(`BOT_CLIENT_ID` / `BOT_PRIVATE_KEY`, `rustledger-bot`), scoped to
`rustledger-nightly` with `contents: write`. The App is installed on all of
the organization's repositories, which covers `rustledger-nightly`. If that
installation is ever narrowed to selected repositories, add
`rustledger-nightly` to it (Organization settings → GitHub Apps →
rustledger-bot → Configure → Repository access), or the publish step fails
with a token error.

A failing or silent nightly shows up in the Nightly Health issue like any other
scheduled workflow (`scripts/nightly-health.py` finds every `schedule:`).

## Workflow files

| File | Purpose |
|------|---------|
| `release-build.yml` | Builds binaries, WASM, FFI-Component, VSCode extension; attaches to GitHub Release |
| `release-publish.yml` | Distributes to crates.io, npm, Docker, Scoop, COPR, AUR, winget (Homebrew autobumps separately) |
| `openvsx-publish.yml` | Publishes the release's vsix to Open VSX (trusted publishing, its own file on purpose) |
| `release-test.yml` | Runs after Release Publish completes; verifies the published channels serve the new version |
| `nightly.yml` | Daily build of `main` through `release-build.yml`, published to rustledger/rustledger-nightly (see [Nightly builds](#nightly-builds)) |

## Adding a new workspace crate

Two things must be done when introducing a new `rustledger-*` crate. Skipping either breaks the next release.

1. **Workspace `Cargo.toml`**: add a `[workspace.dependencies]` entry with the version pinned to the current workspace version. Crates that depend on it use `path = "..."` from there.

(The publish job needs no change: `cargo publish --workspace` takes every crate whose `publish` setting allows it, in dependency order. It replaced a hand-ordered list that broke v0.14.0 and v0.16.0. A crate that must not be published needs `publish = false`.)

1. **First crates.io publish must be manual** — trusted-publishing OIDC tokens *cannot create new crates*, only push new versions of existing ones. Before the first release that includes the new crate:

   ```bash
   cargo login <a personal API token from crates.io>
   cargo publish -p rustledger-<crate>
   ```

   Then go to `https://crates.io/crates/rustledger-<crate>/settings` and configure trusted publishing for this repo's release-publish workflow. After that, all subsequent versions publish via the normal flow.

## Troubleshooting

### A `release-publish` job failed mid-distribution

Re-run only the failed jobs:

```bash
gh run list --workflow=release-publish.yml --limit 3
gh run rerun --failed <run-id>
```

The publish workflow is idempotent. Already-published artifacts are skipped (the npm step refuses any version older than `latest` on the registry; the crates.io step excludes every crate whose version the index already has), and the Docker job moves `latest` and `X.Y` only for the newest release, so re-dispatching an older tag cannot move them back.

### `Release Publish` started before the assets existed

This was the norm until releases became draft-first: `gh release create`
published an empty release, `Release Publish` started at once, and its
binary-consuming jobs raced the build. `release-build.yml` now publishes only a
complete draft, so it should not happen; `wait-for-assets` stays as a guard. If
a job did start too early (a release published by hand, say), re-run it once
`Release Build` is `success`:

```bash
gh run view <release-publish-run-id> --json jobs --jq '.jobs[] | select(.conclusion == "failure") | .databaseId'
gh run rerun --failed --job=<job-id>
```

### COPR build wasn't triggered

`Trigger COPR build` fails with `Login invalid/expired`. COPR tokens expire
(180 days), and the job authenticates from **repository secrets**, not from
any file in the tree — a local `~/.config/copr` does nothing for CI. Renew at
<https://copr.fedorainfracloud.org/api>, then set both halves of the pair;
each prompts with hidden input, so neither value lands in shell history:

```bash
gh secret set COPR_LOGIN   # the `login` field from the COPR page
gh secret set COPR_TOKEN   # the `token` field
gh run rerun --failed <release-publish-run-id>
```

`username` is hardcoded in the workflow, so only those two move. Until this
succeeds COPR keeps building the previous version — silently, which is why
the job fails the run rather than warning.

### Homebrew formula didn't update

There's nothing to do — homebrew-core **autobumps** rustledger. BrewTestBot detects each GitHub release and opens the `rustledger <version>` PR itself (~every 3 hours); it merges after Homebrew CI passes. Check progress:

```bash
gh search prs --repo Homebrew/homebrew-core "rustledger" --json title,state,url
```

(There is no Homebrew job in `release-publish.yml` — a manual `brew bump-formula-pr` is rejected for autobump formulae. To opt out of autobump, add `no_autobump!` or a `livecheck`/`skip` to the formula.)

### Open VSX or winget didn't update

- `Open VSX Publish` fails to exchange its OIDC token: check the trusted publisher at <https://open-vsx.org/user-settings/trusted-publishers> still exists and names `rustledger` / `rustledger` / `openvsx-publish.yml` exactly, and that the extension still has at least one version on Open VSX (see [Open VSX setup](#open-vsx-setup-one-time-maintainer)). Then re-run it with `gh workflow run openvsx-publish.yml -f tag=vX.Y.Z`; `--skip-duplicate` makes a re-run safe.
- `update-winget` warns `rustledger.rustledger is not in winget-pkgs yet`: the first submission (`packaging/winget/README.md`) is not merged. Nothing else is needed.
- `update-winget` fails with `WINGET_TOKEN is not set`, or a 401 from GitHub: follow [winget setup](#winget-setup-one-time-maintainer). Then run the update by hand from any Windows machine:
  ```powershell
  $env:WINGET_CREATE_GITHUB_TOKEN = "<token>"
  wingetcreate update rustledger.rustledger --version X.Y.Z `
    --urls "https://github.com/rustledger/rustledger/releases/download/vX.Y.Z/rustledger-vX.Y.Z-x86_64-pc-windows-msvc.zip|x64" `
           "https://github.com/rustledger/rustledger/releases/download/vX.Y.Z/rustledger-vX.Y.Z-aarch64-pc-windows-msvc.zip|arm64" `
    --submit
  ```
- The winget-pkgs PR is open but not merged: winget's validation pipeline labels it. Check with `gh pr list -R microsoft/winget-pkgs --search "rustledger.rustledger"`.

### Need to redrive `Release Publish` after a workflow fix

`gh workflow run "Release Publish" -f tag=vX.Y.Z` runs the workflow YAML from `main` against source checked out at the tag. So **workflow fixes** pushed to main after a tag still apply on retrigger — but **source-tree fixes do not** (the checkout is at the tag, not main). If the failing job needs source changes, you have to cut a patch release (e.g., the v0.14.1 mcp-server TS fix that couldn't be back-redriven into the v0.14.0 publish).

### npm `latest` points at the wrong version

The publish workflow's monotonicity guard prevents stale-tag re-dispatches from clobbering `latest`. If you somehow get into a bad state anyway, repairing `latest` requires a personal `npm dist-tag add` from an account with publish rights — trusted-publish tokens can't do it. (Background: this happened during the v0.13.0 release; see #918.)

### The build failed and the release is still a draft

Nothing downstream has run: a draft fires no `published` event. Fix the cause
and re-run the failed jobs (`gh run rerun --failed <id>`); the `Create
Release` job updates the same draft and publishes it. If the fix needs a
source change, delete the draft and the tag (below), merge the fix, and tag
again.

### Tag already exists

Only before the release is published (a draft, or none). A published,
immutable release keeps its tag: cut a patch release instead.

```bash
gh release delete v0.14.0 --yes   # the draft, if the build made one
git push --delete origin v0.14.0
git tag -d v0.14.0
git tag -a v0.14.0 -m v0.14.0 "$(git rev-parse HEAD)" && git push origin v0.14.0
```

### Forgot to bump a crate

A crate whose version is already on crates.io is excluded from the publish (the job reads the crates.io index first), so a re-run publishes only what is missing.

If you discover the missed bump *after* the release tag exists: cut a follow-up patch release (e.g., `v0.14.1`) with the missing bump.
