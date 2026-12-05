#!/usr/bin/env bash
# Build `rledger` with profile-guided optimization, the way the release ships it
# on its PGO targets (x86_64 and aarch64 Linux glibc, aarch64 macOS).
#
# The one copy of the recipe: release-build.yml's "Build with PGO (Unix)" step
# runs it to make the shipped binary, and bench.yml runs it so the cross-tool
# benchmark times that same binary rather than a plainer build. Change the
# recipe here and both follow. (Windows runs the same three steps with
# cargo-pgo in release-build.yml, training with the same scripts/pgo-train.sh.)
#
# What it builds: `--locked --no-default-features --features mimalloc`, the
# `rledger` binary, instrumented, trained by scripts/pgo-train.sh (check cold
# and warm, reports, BQL queries and format over three generated
# 10K-transaction ledgers), then rebuilt with the merged profile.
#
#   Linux: profile `release-linux` (fat LTO: 5-6% faster than thin with PGO at
#     100K transactions), and the optimized build goes
#     through cargo-zigbuild against glibc $GLIBC_FLOOR (default 2.28), so the
#     binary runs on RHEL 8 / Debian 10 / Ubuntu 20.04 and newer instead of
#     needing the build runner's glibc (v0.24.0 needed 2.39). The instrumented
#     build is a plain `cargo build`: zig's cc front end rejects the
#     `-u __llvm_profile_runtime` pair rustc passes to an instrumented link,
#     and the profile depends only on the Rust code, not on the linker or the
#     glibc linked, so it applies to the zigbuild binary whole, provided both
#     builds give every function the same symbol name (see instrument_env;
#     step 3 fails the build if any function has no profile).
#   macOS: profile `release` (thin LTO: fat LTO crashed Apple's linker on
#     long symbol names), plain cargo for both builds.
#
# Usage: scripts/pgo-build.sh [TARGET]
#   TARGET, if given, must be the host triple: the training run executes the
#   instrumented binary, and the release passes its matrix target to catch a
#   mismatch.
# Env: PGO_PROFILE overrides the cargo profile; GLIBC_FLOOR the glibc version.
# Needs: the llvm-tools-preview component (llvm-profdata), python3; on Linux
#   also cargo-zigbuild and zig.
# Writes: <target dir>/<host triple>/<profile>/rledger, and prints its path last.
# Must stay bash-3.2 compatible: the release runs it on macOS.
set -euo pipefail

# No rustc wrapper. Every PGO step passes `-Cprofile-use=<same path>` while
# the .profdata behind that path changes, and a caching wrapper (sccache,
# kache) can hand back a binary built against an older profile, or none.
# CARGO_BUILD_RUSTC_WRAPPER= also overrides a `build.rustc-wrapper` set in a
# user's ~/.cargo/config.toml, which RUSTC_WRAPPER= alone does not. CI builds
# here without a wrapper already, so this only makes local builds match.
export RUSTC_WRAPPER='' CARGO_BUILD_RUSTC_WRAPPER=''

cd "$(dirname "$0")/.."

host=$(rustc -vV | sed -n 's/^host: //p')
if [ -n "${1:-}" ] && [ "$1" != "$host" ]; then
  echo "error: PGO builds for the host ($host), not $1" >&2
  exit 1
fi

case "$host" in
  *-linux-gnu)
    profile=${PGO_PROFILE:-release-linux}
    optimize=(cargo zigbuild --target "$host.${GLIBC_FLOOR:-2.28}")
    # cargo-zigbuild builds host code (build scripts, proc macros) apart
    # from target code even when the two triples are the same, by setting
    # these three for cargo. That changes the `-C metadata` of every crate
    # that uses a proc macro or a build script, so of rustledger's crates
    # too, and with it every symbol name; the profile is keyed by symbol
    # name, so a plain instrumented build's profile matched nothing in the
    # zigbuild, which was then built as if there were no profile. The
    # instrumented build sets them too, so both builds name every function
    # alike.
    instrument_env="__CARGO_TEST_CHANNEL_OVERRIDE_DO_NOT_USE_THIS=nightly"
    instrument_env="$instrument_env CARGO_UNSTABLE_TARGET_APPLIES_TO_HOST=true"
    instrument_env="$instrument_env CARGO_TARGET_APPLIES_TO_HOST=false"
    ;;
  *-apple-darwin)
    profile=${PGO_PROFILE:-release}
    optimize=(cargo build --target "$host")
    instrument_env=
    ;;
  *)
    echo "error: no PGO recipe for $host" >&2
    exit 1
    ;;
esac
build_args=(--locked --profile "$profile" -p rustledger --bin rledger
  --no-default-features --features mimalloc)

work="${RUNNER_TEMP:-${TMPDIR:-/tmp}}"

target_dir=$(cargo metadata --no-deps --format-version 1 |
  python3 -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])')
rledger="$target_dir/$host/$profile/rledger"
profiles="$target_dir/pgo-profiles"
profdata="$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata"
if [ ! -x "$profdata" ]; then
  echo "error: $profdata not found; install the llvm-tools-preview component" >&2
  exit 1
fi
rm -rf "$profiles"
mkdir -p "$profiles"

# Step 1: Build instrumented binary (any RUSTFLAGS the caller set are kept)
# shellcheck disable=SC2086 # instrument_env is a list of NAME=value words
env $instrument_env RUSTFLAGS="${RUSTFLAGS:-} -Cprofile-generate=$profiles" \
  cargo build --target "$host" "${build_args[@]}"

# Step 2: Run the training workload (scripts/pgo-train.sh) to collect profile data
LLVM_PROFILE_FILE="$profiles/rledger_%m_%p.profraw" scripts/pgo-train.sh "$rledger" "$work"
"$profdata" merge -o "$profiles/merged.profdata" "$profiles"/*.profraw

# Step 3: Build optimized binary using profile data. LLVM reports each
# function the profile has no entry for; a profile made by the same code
# has one for every function, so any report means the two builds named
# functions differently and the profile was not applied (see
# instrument_env). That is an error, not a slower binary shipped quietly.
# (cargo shows only the workspace crates' warnings, which is where a
# renaming shows up first: they use proc macros.)
log="$profiles/optimize.log"
if ! RUSTFLAGS="${RUSTFLAGS:-} -Cprofile-use=$profiles/merged.profdata -Cllvm-args=-pgo-warn-missing-function" \
  "${optimize[@]}" "${build_args[@]}" 2>"$log"; then
  cat "$log" >&2
  exit 1
fi
grep -v 'no profile data available for function' "$log" >&2 || true
missing=$(grep -c 'no profile data available for function' "$log" || true)
if [ "$missing" -gt 0 ]; then
  echo "error: the PGO profile has no data for $missing functions of the optimized build;" \
    "the instrumented and optimized builds named them differently" >&2
  exit 1
fi

echo "$rledger"
