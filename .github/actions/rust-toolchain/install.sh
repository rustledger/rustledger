#!/usr/bin/env bash
# Install a Rust toolchain with rustup, for ./action.yml. Kept as a script so
# it can be run and tested outside Actions (with GITHUB_ENV, GITHUB_PATH and
# GITHUB_OUTPUT pointing at scratch files).
#
# Inputs, from the environment (action.yml maps its inputs onto these):
#   INPUT_TOOLCHAIN   empty: the toolchain rust-toolchain.toml names.
#                     Otherwise a rustup toolchain name (nightly,
#                     nightly-2026-01-01, 1.97, ...), which this job's later
#                     steps then run instead of the file's (RUSTUP_TOOLCHAIN).
#   INPUT_COMPONENTS  extra components, comma- or space-separated.
#   INPUT_TARGETS     extra targets, comma- or space-separated.
#   INPUT_PROFILE     rustup profile (minimal).
set -euo pipefail

# ----------------------------------------------------------------- rustup-init
# Used only where rustup is missing (a job in a bare container); every
# GitHub-hosted image ships rustup. The binary is downloaded from
# static.rust-lang.org and checked against these digests before it runs.
#
# To bump: set RUSTUP_VERSION to the version in
# https://static.rust-lang.org/rustup/release-stable.toml, then replace each
# digest with
#   curl -fsSL https://static.rust-lang.org/rustup/archive/<version>/<triple>/rustup-init[.exe] | sha256sum
# (cross-check against the published `rustup-init[.exe].sha256` beside it).
# The nightly dependency report flags a newer release (scripts/dependency-updates.py).
RUSTUP_VERSION=1.29.3
rustup_init_sha256() {
  case "$1" in
    x86_64-unknown-linux-gnu) echo b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55 ;;
    aarch64-unknown-linux-gnu) echo 9f608c142e0e38a78957d0661ba1dfaf0b6fb37184cfaa4b9a0aa57af6184282 ;;
    x86_64-unknown-linux-musl) echo 1552169aba2836777136ccff7a381e95c17233b5d8250cd5e10ae3cb971bfcfc ;;
    aarch64-unknown-linux-musl) echo 956deacdc27ab82ae7ac821d5d3e9e95e4795d476d17efe99743bb8531ca1031 ;;
    x86_64-apple-darwin) echo bc107f1fb0228de7fa32413c89c1b305cea9cd256e94b01150cd054128145429 ;;
    aarch64-apple-darwin) echo 63752a1919a3a4793173ec70f8f212621a7ce38ba6a246095984482f4de20f9f ;;
    x86_64-pc-windows-msvc) echo 38027d51d69a5d05493627a0634dbea52d6cd793c8f072d2373d3f4163eec7db ;;
    aarch64-pc-windows-msvc) echo 407e0d72f81d26a01f9d032b8317908cbb2917ba22765474b682b41390792ad9 ;;
    *) return 1 ;;
  esac
}

host_triple() {
  local arch os
  case "$(uname -m)" in
    x86_64 | amd64) arch=x86_64 ;;
    aarch64 | arm64) arch=aarch64 ;;
    *) echo "::error::rust-toolchain: no pinned rustup-init for machine $(uname -m)" >&2; return 1 ;;
  esac
  case "$(uname -s)" in
    Linux)
      if ls /lib/ld-musl-* >/dev/null 2>&1; then os=unknown-linux-musl; else os=unknown-linux-gnu; fi ;;
    Darwin) os=apple-darwin ;;
    MINGW* | MSYS* | CYGWIN* | Windows_NT) os=pc-windows-msvc ;;
    *) echo "::error::rust-toolchain: no pinned rustup-init for OS $(uname -s)" >&2; return 1 ;;
  esac
  echo "$arch-$os"
}

sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1
  fi
}

install_rustup() {
  local triple exe="" want got dir url
  triple=$(host_triple)
  want=$(rustup_init_sha256 "$triple") || {
    echo "::error::rust-toolchain: no pinned rustup-init digest for $triple" >&2; return 1; }
  case "$triple" in *windows*) exe=.exe ;; esac
  url="https://static.rust-lang.org/rustup/archive/$RUSTUP_VERSION/$triple/rustup-init$exe"
  dir=$(mktemp -d)
  echo "rustup not found; installing rustup $RUSTUP_VERSION from $url"
  if command -v curl >/dev/null 2>&1; then
    curl --proto '=https' --tlsv1.2 --retry 5 --retry-connrefused --location --silent \
      --show-error --fail --output "$dir/rustup-init$exe" "$url"
  elif command -v wget >/dev/null 2>&1; then
    wget --https-only --tries=5 --quiet --output-document="$dir/rustup-init$exe" "$url"
  else
    echo "::error::rust-toolchain: rustup is missing and neither curl nor wget is available to fetch it" >&2
    return 1
  fi
  got=$(sha256_of "$dir/rustup-init$exe")
  if [ "$got" != "$want" ]; then
    echo "::error::rust-toolchain: rustup-init $RUSTUP_VERSION ($triple) has SHA-256 $got, expected $want" >&2
    return 1
  fi
  chmod +x "$dir/rustup-init$exe"
  "$dir/rustup-init$exe" -y --no-modify-path --default-toolchain none --profile "${INPUT_PROFILE:-minimal}"
  rm -rf "$dir"
  local bin="${CARGO_HOME:-$HOME/.cargo}/bin"
  export PATH="$bin:$PATH"
  if [ -n "${GITHUB_PATH:-}" ]; then echo "$bin" >>"$GITHUB_PATH"; fi
}

# --------------------------------------------------------------------- install
command -v rustup >/dev/null 2>&1 || install_rustup
rustup --version 2>/dev/null

toolchain="${INPUT_TOOLCHAIN:-}"
profile="${INPUT_PROFILE:-minimal}"

targets="${INPUT_TARGETS:-}"
components="${INPUT_COMPONENTS:-}"
set -f # split the lists on commas and whitespace without glob expansion
flags=(--profile "$profile" --no-self-update)
for t in ${targets//,/ }; do flags+=(--target "$t"); done
for c in ${components//,/ }; do flags+=(--component "$c"); done
set +f

# Hosted runners occasionally fail a download mid-update of the release
# server; retry a few times before giving up.
export RUSTUP_PERMIT_COPY_RENAME=1
retry() {
  local attempt
  for attempt in 1 2 3; do
    if "$@"; then return 0; fi
    if [ "$attempt" = 3 ]; then return 1; fi
    echo "\`$*\` failed; retrying in 20s (attempt $attempt of 3)" >&2
    sleep 20
  done
}

if [ -z "$toolchain" ]; then
  # The toolchain rust-toolchain.toml names. The file is required, so a job
  # that forgot to check out first fails here instead of quietly getting the
  # runner's preinstalled Rust.
  if [ ! -f rust-toolchain.toml ] && [ ! -f rust-toolchain ]; then
    echo "::error::rust-toolchain: no \`toolchain\` input and no rust-toolchain.toml in $PWD (check the repository out before this step)" >&2
    exit 1
  fi
  # A bare `rustup toolchain install` installs the file's toolchain but
  # ignores --component and --target (rustup 1.29), so it only resolves the
  # name; the install below, by name, adds the rest. `rustup show
  # active-toolchain` prints "<name> (overridden by '<file>')".
  retry rustup toolchain install --profile "$profile" --no-self-update
  toolchain=$(rustup show active-toolchain | cut -d' ' -f1)
  from_file=1
else
  from_file=
fi

# A nightly can lack a requested component (miri, say); take the newest nightly
# that has it rather than failing.
if [[ $toolchain == nightly* && -n ${components//[, ]/} ]]; then flags+=(--allow-downgrade); fi

retry rustup toolchain install "$toolchain" "${flags[@]}"

if [ -z "$from_file" ]; then
  # rust-toolchain.toml outranks `rustup default`, so a toolchain other than
  # the file's is only the one cargo runs if RUSTUP_TOOLCHAIN says so. Set
  # for every later step of the job.
  if [ -n "${GITHUB_ENV:-}" ]; then echo "RUSTUP_TOOLCHAIN=$toolchain" >>"$GITHUB_ENV"; fi
  export RUSTUP_TOOLCHAIN="$toolchain"
fi
# For anything run outside the checkout, where no override file applies.
rustup default "$toolchain"

# Same defaults the previous action set, each only when the workflow has not.
if [ -n "${GITHUB_ENV:-}" ]; then
  if [ -z "${CARGO_INCREMENTAL+set}" ]; then echo "CARGO_INCREMENTAL=0" >>"$GITHUB_ENV"; fi
  if [ -z "${CARGO_TERM_COLOR+set}" ]; then echo "CARGO_TERM_COLOR=always" >>"$GITHUB_ENV"; fi
fi
echo "Rust toolchain in use: $toolchain"
rustc -vV
cargo -V
if [ -n "${GITHUB_OUTPUT:-}" ]; then
  echo "name=$toolchain" >>"$GITHUB_OUTPUT"
  echo "release=$(rustc -vV | sed -n 's/^release: //p')" >>"$GITHUB_OUTPUT"
fi
