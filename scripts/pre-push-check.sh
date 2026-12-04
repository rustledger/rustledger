#!/usr/bin/env bash
# Pre-push `cargo check`, narrowed to the crates this push changes plus every
# workspace crate that depends on them (reverse dependencies, transitively).
#
# It used to check the whole workspace on every push with a Rust input, cold
# in a fresh worktree (one target dir per worktree): minutes for a one-crate
# change, which is why pushes kept bypassing the hook with --no-verify. A
# change to a leaf crate (cli, lsp, wasm, ffi, importer, budget, returns)
# now checks that crate alone; a change to core or the parser still reaches
# almost everything, because almost everything depends on them.
#
# The whole workspace is checked when the push changes something every crate
# may read: the root manifest or lockfile, the toolchain, `.cargo/`, or the
# compile inputs outside crates/ (`include_str!` of `tests/` fixtures and
# `docs/reference/compatibility.md`).
#
#   RLEDGER_PREPUSH=full  always check the whole workspace
#   RLEDGER_PREPUSH=skip  skip (same as `git push --no-verify` for this hook)
#   RLEDGER_PREPUSH=print print the cargo command it would run, and exit
#
# prek passes the pushed range as PRE_COMMIT_FROM_REF / PRE_COMMIT_TO_REF;
# without them (a new branch, or run by hand) the range is from the
# merge-base with origin/main.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

mode=${RLEDGER_PREPUSH:-auto}
case "$mode" in
  skip) echo "pre-push: RLEDGER_PREPUSH=skip, not checking"; exit 0 ;;
  full | auto | print) ;;
  *) echo "pre-push: RLEDGER_PREPUSH must be auto, full, skip or print, got '$mode'" >&2; exit 2 ;;
esac

flags=(--all-features --all-targets)
check() {
  if [ "$mode" = print ]; then
    echo "cargo check $*"
    exit 0
  fi
  exec cargo check "$@"
}
if [ "$mode" = full ]; then
  check --workspace "${flags[@]}"
fi

to=${PRE_COMMIT_TO_REF:-HEAD}
from=${PRE_COMMIT_FROM_REF:-}
# A new remote branch arrives as the all-zero SHA; fall back to the merge-base.
if [ -z "$from" ] || ! git cat-file -e "${from}^{commit}" 2>/dev/null; then
  from=$(git merge-base "$to" origin/main 2>/dev/null || git rev-parse "${to}~1")
fi
changed=$(git diff --name-only "$from" "$to")

if grep -qE '^(Cargo\.(toml|lock)$|rust-toolchain\.toml$|\.cargo/|tests/|docs/reference/)' <<<"$changed"; then
  echo "pre-push: a workspace-wide input changed; checking the whole workspace"
  check --workspace "${flags[@]}"
fi

# Directories under crates/ that the push touched.
dirs=$(sed -n 's|^crates/\([^/]*\)/.*|\1|p' <<<"$changed" | sort -u)
if [ -z "$dirs" ]; then
  echo "pre-push: no workspace crate changed; nothing to check"
  exit 0
fi

# Seed packages (by manifest directory), then add every package that depends
# on a selected one, until nothing changes. From `cargo metadata`, so the
# graph is cargo's own, not a copy that could drift.
pkgs=$(cargo metadata --no-deps --format-version 1 | jq -r --arg dirs "$dirs" '
  ($dirs | split("\n") | map(select(length > 0))) as $d
  | [.packages[] | {name,
       dir: ((.manifest_path | capture("/crates/(?<d>[^/]+)/")? // {d: ""}).d),
       deps: [.dependencies[] | select(.path) | .name]}] as $p
  | def grow($sel):
      ($sel + [$p[] | select(any(.deps[]; . as $n | $sel | index($n))) | .name] | unique) as $next
      | if $next == $sel then $sel else grow($next) end;
    grow([$p[] | select(.dir as $x | $d | index($x)) | .name] | unique)[]')

if [ -z "$pkgs" ]; then
  # A changed directory under crates/ that is no workspace member (a fuzz
  # crate, a fixture crate): not built by `cargo check --workspace` either.
  echo "pre-push: changed crate directories hold no workspace member; nothing to check"
  exit 0
fi

sel=()
for p in $pkgs; do sel+=(-p "$p"); done
echo "pre-push: checking $(wc -w <<<"$pkgs") crate(s): $(tr '\n' ' ' <<<"$pkgs")"
check "${sel[@]}" "${flags[@]}"
