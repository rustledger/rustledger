# Justfile for rustledger
# https://github.com/casey/just

# Default recipe - show help
default:
    @just --list

# ============================================================================
# BUILD
# ============================================================================

# Build in debug mode
build:
    cargo build --all-targets

# Build in release mode
build-release:
    cargo build --release --all-targets

# `rledger --version` prints `<crate version>+<short sha>` (`.dirty` added
# when the tree has uncommitted changes), so a bug report can quote it: the
# nightlies' mechanism (RLEDGER_BUILD_VERSION, see `rustledger::VERSION`)
# without their date. A release build is unchanged.
# Build preview binaries whose --version names the commit (0.25.0+f98d152)
build-preview:
    #!/usr/bin/env bash
    set -euo pipefail
    id=$(cargo pkgid -p rustledger)
    version=${id##*[#@]}
    sha=$(git rev-parse --short=7 HEAD)
    dirty=$(git diff --quiet HEAD -- && echo "" || echo ".dirty")
    export RLEDGER_BUILD_VERSION="${version}+${sha}${dirty}"
    cargo build --release -p rustledger -p rustledger-lsp
    echo "Built ${RLEDGER_BUILD_VERSION}:"
    "${CARGO_TARGET_DIR:-target}/release/rledger" --version

# Build WASM target
build-wasm:
    cargo build --target wasm32-unknown-unknown --release -p rustledger-wasm

# Build with wasm-pack (for npm)
build-wasm-pack:
    wasm-pack build --target web crates/rustledger-wasm

# ============================================================================
# TEST
# ============================================================================

# Run all tests, as CI's `Test` and `Doctests` jobs do (ci.yml): the whole
# workspace (without `--workspace` cargo stops at default-members, which
# leaves out rustledger-wasm and the FFI crates), all features. The component
# parity tests need the wasip2 build; CI runs them in `Component Parity`.
test:
    cargo nextest run --workspace --all-features --exclude rustledger-ffi-component-tests
    cargo test --workspace --doc --all-features

# Run tests with standard cargo test
test-cargo:
    cargo test --all-targets

# Run tests with coverage
test-cov:
    cargo llvm-cov --all-features --lcov --output-path lcov.info
    cargo llvm-cov report --html

# Run property tests with more iterations
# (No crate has a `proptest` feature: the property tests are ordinary tests,
# and PROPTEST_CASES sets every property's case count, via
# rustledger_proptest::config!. RLEDGER_PROPTEST_MULTIPLIER scales each
# property's own default instead; property-nightly.yml uses that.)
test-prop iterations="10000":
    PROPTEST_CASES={{iterations}} cargo test --workspace --all-features

# Run tests only for crates with uncommitted changes (fast pre-push check)
test-changed:
    #!/usr/bin/env bash
    set -eo pipefail
    changed_crates=$(git diff --name-only HEAD 2>/dev/null | grep '^crates/' | cut -d/ -f2 | sort -u || true)
    if [ -z "$changed_crates" ]; then
        echo "No crate changes detected."
        exit 0
    fi
    failed=0
    for crate in $changed_crates; do
        pkg="rustledger-${crate#rustledger-}"
        # Normalize: if crate dir is already "rustledger-foo", don't double-prefix
        if [[ "$crate" == rustledger-* ]]; then
            pkg="$crate"
        elif [[ "$crate" == "rustledger" ]]; then
            pkg="rustledger"
        fi
        # Check if the package exists before trying to test it
        if ! cargo pkgid -p "$pkg" > /dev/null 2>&1; then
            echo "  (skipped: $pkg not a cargo package)"
            continue
        fi
        echo "==> Testing $pkg"
        if ! cargo test -p "$pkg" --all-features; then
            failed=1
        fi
    done
    if [ "$failed" -ne 0 ]; then
        echo ""
        echo "Some tests failed!"
        exit 1
    fi

# Run specific test
test-one name:
    cargo nextest run {{name}}

# ============================================================================
# LINT & FORMAT
# ============================================================================

# Run clippy, as CI's `Clippy` job does
clippy:
    cargo clippy --workspace --all-features --all-targets -- -D warnings

# Format code
fmt:
    treefmt

# Check formatting without changes
fmt-check:
    treefmt --fail-on-change

# Run all lints
lint: clippy fmt-check
    RUSTDOCFLAGS=-Dwarnings cargo doc --workspace --all-features --no-deps
    @echo "✓ All lints passed"

# ============================================================================
# CHECK
# ============================================================================

# Run the Rust legs of CI's `build` gate, as ci.yml runs them: format,
# clippy, tests + doctests, rustdoc with warnings as errors. (It used to run
# `nix flake check`, which CI never runs; that is `check-flake` now.)
check: fmt-check-rust clippy test
    RUSTDOCFLAGS=-Dwarnings cargo doc --workspace --all-features --no-deps

# `cargo fmt --check`, exactly ci.yml's Format step (`fmt-check` runs every
# treefmt formatter instead).
fmt-check-rust:
    cargo fmt --all -- --check

# The flake's own checks (crane builds). Not what CI runs; see `check`.
check-flake:
    nix flake check

# Quick check
check-quick:
    cargo check --all-targets

# Audit dependencies for security
audit:
    cargo audit

# Check dependency licenses
deny:
    cargo deny check

# Check for unused dependencies. cargo-udeps needs a nightly compiler, and
# the dev shell has no rustup for `cargo +nightly`, so this enters the
# flake's nightly shell.
udeps:
    nix develop .#nightly -c cargo udeps --workspace --all-targets

# ============================================================================
# BENCHMARK
# ============================================================================

# Run benchmarks
bench:
    cargo bench

# Run specific benchmark
bench-one name:
    cargo bench -- {{name}}

# Compare against baseline
bench-compare baseline="main":
    cargo bench -- --baseline {{baseline}}

# ============================================================================
# FUZZ
# ============================================================================

# List fuzz targets, per crate (each crate that has one owns its fuzz/ dir)
fuzz-list:
    #!/usr/bin/env bash
    set -euo pipefail
    for dir in crates/*/fuzz; do
      crate=$(basename "$(dirname "$dir")")
      echo "$crate:"
      (cd "crates/$crate" && nix develop ../..#nightly -c cargo fuzz list | sed 's/^/  /')
    done

# Run a fuzz target in its crate on nightly, e.g. `just fuzz rustledger-parser fuzz_parse 120`
# (`cargo fuzz` must run inside the crate that owns `fuzz/`, as fuzz.yml does).
fuzz crate target duration="60":
    cd crates/{{crate}} && nix develop ../..#nightly -c cargo fuzz run {{target}} -- -max_total_time={{duration}}

#
# These recipes are the local counterpart to the scheduled `Mutation
# Testing` workflow (.github/workflows/mutation.yml); see issue #1238.
# `--all-features` (cargo-mutants' own flag, NOT after `--`: there it reached
# only `cargo test`, so every mutant built with default features and then
# rebuilt for its test phase; see mutation.yml) mirrors that job so local
# results match CI (e.g. the
# `fuzz`-gated constructors in rustledger-core are mutated). Filtering
# config lives in .cargo/mutants.toml.

# Mutation-testing audit on the curated crates (rustledger-core +
# rustledger-parser). Slow: ~10-60 min/crate. Surviving ("missed") mutants
# are reviewed by hand — add a test, or annotate why un-killable. Pass extra
# cargo-mutants args through, e.g. `just mutants --file src/inventory/booking.rs`.
mutants *ARGS:
    cargo mutants --all-features --package rustledger-core --package rustledger-parser {{ARGS}}

# Same audit scoped to a single crate, e.g. `just mutants-crate rustledger-core`.
mutants-crate package *ARGS:
    cargo mutants --all-features --package {{package}} {{ARGS}}

# ============================================================================
# TLA+
# ============================================================================

# Download TLA+ tools if not present
tla-setup:
    @if [ ! -f tools/tla2tools.jar ]; then \
        mkdir -p tools && \
        echo "Downloading TLA+ tools..." && \
        wget -q https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar \
            -O tools/tla2tools.jar && \
        echo "Downloaded tools/tla2tools.jar"; \
    else \
        echo "TLA+ tools already present"; \
    fi

# Run specific TLA+ spec by name
tla-check spec:
    java -XX:+UseParallelGC -Xmx4g -jar tools/tla2tools.jar \
        -config spec/tla/{{spec}}.cfg \
        -workers auto \
        -deadlock \
        spec/tla/{{spec}}.tla

# ============================================================================
# APALACHE (Symbolic Model Checking)
# ============================================================================

# Setup Apalache (download if not present)
apalache-setup:
    @if [ ! -f tools/apalache/bin/apalache-mc ]; then \
        mkdir -p tools && \
        echo "Downloading Apalache..." && \
        curl -sL https://github.com/informalsystems/apalache/releases/download/v0.44.2/apalache-0.44.2.tgz | \
            tar -xz -C tools && \
        mv tools/apalache-0.44.2 tools/apalache && \
        echo "Downloaded tools/apalache"; \
    else \
        echo "Apalache already present"; \
    fi

# Run Apalache on specific spec
apalache-check spec: apalache-setup
    tools/apalache/bin/apalache-mc check \
        --config=spec/tla/{{spec}}.cfg \
        spec/tla/{{spec}}.tla

# ============================================================================
# TLA+ TRACE TO TEST
# ============================================================================

# Generate Rust test from trace JSON
tla-gen-test trace_file:
    python3 scripts/trace_to_rust_test.py {{trace_file}}

# Generate Rust tests from all traces
tla-gen-all-tests:
    @if ls traces/*.json 1> /dev/null 2>&1; then \
        python3 scripts/trace_to_rust_test.py traces/*.json; \
    else \
        echo "No trace files found in traces/"; \
    fi

# ============================================================================
# DOCS
# ============================================================================

# Build documentation
doc:
    cargo doc --no-deps --all-features --open

# Check docs/ as the Docs Validation workflow does before its site build
# (the site itself is built with VitePress in rustledger.github.io).
docs-check:
    python3 scripts/check-docs-vue.py docs

# ============================================================================
# DEV
# ============================================================================

# Watch and rebuild on changes
watch:
    bacon

# Watch and run tests
watch-test:
    bacon test

# Clean build artifacts
clean:
    cargo clean
    rm -rf result result-*

# Update dependencies
update:
    cargo update
    nix flake update

# Fold changelog.d/ fragments into CHANGELOG.md (see changelog.d/README.md)
changelog:
    python3 -I scripts/changelog.py assemble

# Count lines of code
loc:
    tokei --exclude spec/fixtures

# Show dependency tree
deps:
    cargo tree

# Show outdated dependencies
outdated:
    cargo outdated

# ============================================================================
# RELEASE
# ============================================================================

# Prepare for release
release-prep version:
    @echo "Preparing release {{version}}"
    cargo set-version {{version}}
    just changelog
    just lint
    just test
    @echo "Ready for release {{version}}"

# Create release build
release-build:
    cargo build --release
    @echo "Binaries at: target/release/rledger-*"
    @ls -lh target/release/rledger-*

# ============================================================================
# PACKAGING
# ============================================================================

# Test AUR PKGBUILD locally (requires Docker)
test-aur:
    ./packaging/arch/test-pkgbuild.sh

# Push PKGBUILD to AUR (after testing!)
push-aur:
    #!/usr/bin/env bash
    set -euo pipefail
    cd /tmp
    rm -rf aur-rustledger-push
    git clone ssh://aur@aur.archlinux.org/rustledger.git aur-rustledger-push
    cp "$OLDPWD/packaging/arch/rustledger/PKGBUILD" aur-rustledger-push/
    cd aur-rustledger-push
    makepkg --printsrcinfo > .SRCINFO 2>/dev/null || echo "Warning: makepkg not available, .SRCINFO not updated"
    git add -A
    git diff --cached --stat
    echo ""
    read -p "Push to AUR? [y/N] " -n 1 -r
    echo
    if [[ $REPLY =~ ^[Yy]$ ]]; then
        git commit -m "Update to $(grep pkgver= PKGBUILD | cut -d= -f2)"
        git push origin master
        echo "✓ Pushed to AUR"
    else
        echo "Aborted"
    fi

# ============================================================================
# NIX
# ============================================================================

# Refresh flake.nix's npmDepsHash after a vscode lockfile change
nix-refresh-vscode-hash:
    #!/usr/bin/env bash
    set -euo pipefail
    # `buildNpmPackage` pins the hash of the vendored npm dependency tree, so
    # any change to packages/vscode/package-lock.json breaks
    # `nix build .#vscode-extension` with a fixed-output mismatch. CI does this
    # automatically on pull requests (.github/workflows/vscode-npm-deps-hash.yml);
    # this is the same repair by hand.
    # stderr is kept, not discarded: without it a network or parse failure
    # reads only as "produced no hash", which does not say why.
    err=$(mktemp)
    trap 'rm -f "$err"' EXIT
    computed=$(nix shell nixpkgs#prefetch-npm-deps \
        -c prefetch-npm-deps packages/vscode/package-lock.json 2>"$err" | tail -1) || true
    case "$computed" in
        sha256-*) ;;
        *)
            echo "prefetch-npm-deps produced no hash. Its output follows." >&2
            sed 's/^/  /' "$err" >&2
            exit 1
            ;;
    esac
    pinned=$(grep -oE 'npmDepsHash = "[^"]+"' flake.nix | head -1 | sed 's/.*"\(.*\)"/\1/')
    if [ "$computed" = "$pinned" ]; then
        echo "✓ npmDepsHash is already correct ($pinned)"
        exit 0
    fi
    # Not `sed -i`: that takes a mandatory suffix argument on BSD/macOS sed and
    # none on GNU, so there is no spelling that works on both. Write and move.
    tmp=$(mktemp)
    sed "s|npmDepsHash = \"[^\"]*\"|npmDepsHash = \"$computed\"|" flake.nix > "$tmp"
    mv "$tmp" flake.nix
    grep -q "npmDepsHash = \"$computed\"" flake.nix
    echo "✓ npmDepsHash $pinned -> $computed"
