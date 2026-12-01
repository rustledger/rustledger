#!/usr/bin/env bash
# Install the pinned versions of every tool the cross-tool benchmark compares
# into PREFIX (bin/ and venvs/). Run by .github/bench/setup-tools on a cache
# miss: the cache key hashes this file, so bumping a version below is what
# invalidates the cache, and these pins are the only place versions are set.
#
#   .github/bench/install-tools.sh ~/bench-tools
#
# Needs: cargo (for Tackler), python3 (the venvs' interpreter), the C++ build
# dependencies of ledger (installed by setup-tools), curl, sha256sum.
#
# Each pin is bumped deliberately, never "latest": a new release changes the
# numbers, and the published series must say which version made which point
# (run_bench.py records every version in each history entry).
set -euo pipefail

PREFIX=${1:?usage: install-tools.sh PREFIX}

# hledger: the release binary. 1.99.6 is the newest hledger 2 preview (hledger's
# own comparison uses 1.99.5); its `print --export` writes the beancount files.
HLEDGER_VERSION=1.99.6
HLEDGER_SHA256=c71ee88571ef2595ba11b84ba3e38f50fa930c85956a805155790f24ad318e15
# ledger: built from the release tag (no Linux binaries are published; Ubuntu's
# package is 3.3.2), Release mode, as hledger's page uses an optimized build.
LEDGER_VERSION=3.4.1
LEDGER_SHA256=1cf012cdc8445cab0efc445064ef9b2d3f46ed0165dae803c40fe3d2b23fdaad
# Tackler: `cargo install --locked`, as on hledger's page.
TACKLER_VERSION=26.10.1
# beancount 3 + beanquery (bean-query), and beancount 2, each in its own venv:
# both install `bean-check` and `bean-query`.
BEANCOUNT_VERSION=3.2.3
BEANQUERY_VERSION=0.2.0
BEANCOUNT2_VERSION=2.3.6
# hyperfine v2.0.0 moved `mean` under `summary.time_wall_clock` in
# --export-json, which run_bench.py reads as `results[0].mean`. Bump with it.
HYPERFINE_VERSION=v1.21.0
HYPERFINE_SHA256=60b70eb01e1a4dce1bf56a38393e1e2c2e79ed95a4ba711feb5c993f382604ab

mkdir -p "$PREFIX/bin" "$PREFIX/venvs"
scratch=$(mktemp -d "${RUNNER_TEMP:-/tmp}/bench-tools.XXXXXX")
trap 'rm -rf "$scratch"' EXIT

fetch() { # url sha256 dest
  curl -sSfL --retry 3 -o "$3" "$1"
  echo "$2  $3" | sha256sum -c -
}

echo "::group::hledger $HLEDGER_VERSION"
fetch "https://github.com/simonmichael/hledger/releases/download/$HLEDGER_VERSION/hledger-linux-x64.tar.gz" \
  "$HLEDGER_SHA256" "$scratch/hledger.tar.gz"
tar xzf "$scratch/hledger.tar.gz" -C "$scratch" hledger
install -m 755 "$scratch/hledger" "$PREFIX/bin/hledger"
echo "::endgroup::"

echo "::group::hyperfine $HYPERFINE_VERSION"
fetch "https://github.com/sharkdp/hyperfine/releases/download/$HYPERFINE_VERSION/hyperfine-$HYPERFINE_VERSION-x86_64-unknown-linux-gnu.tar.gz" \
  "$HYPERFINE_SHA256" "$scratch/hyperfine.tar.gz"
tar xzf "$scratch/hyperfine.tar.gz" -C "$scratch"
install -m 755 "$scratch/hyperfine-$HYPERFINE_VERSION-x86_64-unknown-linux-gnu/hyperfine" "$PREFIX/bin/hyperfine"
echo "::endgroup::"

echo "::group::ledger $LEDGER_VERSION"
fetch "https://github.com/ledger/ledger/archive/refs/tags/v$LEDGER_VERSION.tar.gz" \
  "$LEDGER_SHA256" "$scratch/ledger.tar.gz"
tar xzf "$scratch/ledger.tar.gz" -C "$scratch"
# BUILD_LIBRARY=OFF links ledger's code into the binary: by default it is a
# thin executable over libledger.so, which would not be in the cache.
cmake -S "$scratch/ledger-$LEDGER_VERSION" -B "$scratch/ledger-build" -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_LIBRARY=OFF -DBUILD_DOCS=OFF -DBUILD_WEB_DOCS=OFF -DUSE_PYTHON=OFF >/dev/null
cmake --build "$scratch/ledger-build" --parallel "$(nproc)" --target ledger >/dev/null
install -m 755 "$scratch/ledger-build/ledger" "$PREFIX/bin/ledger"
echo "::endgroup::"

echo "::group::tackler $TACKLER_VERSION"
cargo install tackler --version "$TACKLER_VERSION" --locked --root "$scratch/tackler" --quiet
install -m 755 "$scratch/tackler/bin/tackler" "$PREFIX/bin/tackler"
echo "::endgroup::"

echo "::group::beancount $BEANCOUNT_VERSION + beanquery $BEANQUERY_VERSION, beancount $BEANCOUNT2_VERSION"
python3 -m venv "$PREFIX/venvs/beancount3"
"$PREFIX/venvs/beancount3/bin/pip" install --quiet --disable-pip-version-check \
  "beancount==$BEANCOUNT_VERSION" "beanquery==$BEANQUERY_VERSION"
python3 -m venv "$PREFIX/venvs/beancount2"
"$PREFIX/venvs/beancount2/bin/pip" install --quiet --disable-pip-version-check \
  "beancount==$BEANCOUNT2_VERSION"
echo "::endgroup::"

"$PREFIX/bin/hledger" --version
# Fails here, not in the benchmark, if the binary still needs a library.
"$PREFIX/bin/ledger" --version | sed -n 1p
"$PREFIX/bin/tackler" --version
"$PREFIX/bin/hyperfine" --version
"$PREFIX/venvs/beancount3/bin/bean-check" --version
"$PREFIX/venvs/beancount2/bin/bean-check" --version
