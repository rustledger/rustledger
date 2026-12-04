#!/usr/bin/env bash
# Fail if any given ELF binary needs a glibc newer than the floor.
#
# The release builds its Linux glibc binaries with cargo-zigbuild against
# glibc 2.28 (`--target <triple>.2.28`), so they run on RHEL/Rocky 8,
# Debian 10, Ubuntu 20.04 and everything newer. A native `cargo build` links
# against the runner's glibc instead: v0.24.0's x86_64 binary, built on
# ubuntu-latest, needed GLIBC_2.39 and did not start on Ubuntu 22.04,
# Debian 12 or RHEL 9. This is the check that keeps that from shipping again.
#
# Reads the version-needed section (`readelf --version-info`), which works
# for any architecture's ELF on any host, unlike a single-target objdump.
#
# Usage: scripts/check-glibc-floor.sh [--max X.Y] BINARY...
#   --max   the newest glibc a binary may require (default 2.28)
# Prints each binary's highest required GLIBC_ version; exits 1 if any is
# above the floor, 2 on a usage error or an unreadable binary.
set -euo pipefail

max=2.28
if [ "${1:-}" = "--max" ]; then
  max=${2:?--max needs a version}
  shift 2
fi
if [ $# -eq 0 ]; then
  echo "usage: $0 [--max X.Y] BINARY..." >&2
  exit 2
fi

# "2.28" -> 2028 style integer, so versions compare numerically (2.9 < 2.28).
as_int() {
  local major=${1%%.*} rest=${1#*.}
  local minor=${rest%%.*}
  echo $((major * 1000 + minor))
}

limit=$(as_int "$max")
status=0
for bin in "$@"; do
  if ! info=$(readelf --version-info --wide "$bin" 2>&1); then
    echo "error: cannot read $bin: $info" >&2
    exit 2
  fi
  newest=$(grep -oE 'GLIBC_[0-9]+\.[0-9]+(\.[0-9]+)?' <<<"$info" |
    sed 's/^GLIBC_//' | sort -t. -k1,1n -k2,2n -k3,3n -u | tail -1 || true)
  if [ -z "$newest" ]; then
    # Static (musl) binaries and anything not linked against glibc.
    echo "ok   $bin: no glibc symbol versions"
    continue
  fi
  if [ "$(as_int "$newest")" -gt "$limit" ]; then
    echo "FAIL $bin: needs GLIBC_$newest, above the $max floor"
    grep -oE 'GLIBC_[0-9.]+' <<<"$info" | sort -u | while read -r v; do
      if [ "$(as_int "${v#GLIBC_}")" -gt "$limit" ]; then echo "       $v"; fi
    done
    status=1
  else
    echo "ok   $bin: needs GLIBC_$newest (floor $max)"
  fi
done
exit $status
