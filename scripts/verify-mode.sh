#!/usr/bin/env bash
# Run `rledger` in verify mode, and with every fast path switched off, over a
# list of ledgers (docs/development/verify-mode.md).
#
# For each file and each command (`check`, plus the reports with --reports):
#
#   1. `RLEDGER_VERIFY=1 rledger <command> FILE` must not report a divergence:
#      no `rledger verify:` diagnostic, no panic, no crash, no timeout.
#   2. `rledger <command> FILE` and `RLEDGER_FAST_PATHS=0 rledger <command> FILE`
#      must give the same stdout, stderr and exit status, byte for byte.
#
# A panic, crash or timeout in the default run fails too. Every run disables
# the load cache, so nothing is written next to the inputs and no run reads
# another's parse.
#
# Usage: scripts/verify-mode.sh [--reports] [--min N] [--jobs N] RLEDGER LABEL LIST
#   RLEDGER  the rledger binary
#   LABEL    a name for this corpus, in the report
#   LIST     a file of input paths, one per line
#   --reports  also run `report balances|balsheet|income|register|holdings`
#              and `report journal --running`
#   --min N    fail unless the list holds at least N files (default 1): a
#              corpus that came up empty must not pass as clean
#   --jobs N   parallel workers (default: the number of CPUs)
#
# Exits 1 on any failure, listing each; 2 on a usage or setup error.
set -euo pipefail

reports=0
min=1
jobs=$(nproc 2>/dev/null || echo 2)
while [ $# -gt 0 ]; do
  case "$1" in
  --reports)
    reports=1
    shift
    ;;
  --min)
    min=$2
    shift 2
    ;;
  --jobs)
    jobs=$2
    shift 2
    ;;
  --)
    shift
    break
    ;;
  -*)
    echo "unknown option: $1" >&2
    exit 2
    ;;
  *) break ;;
  esac
done
if [ $# -ne 3 ]; then
  sed -n '2,30p' "$0" >&2
  exit 2
fi
rledger=$(realpath "$1")
label=$2
list=$3
[ -x "$rledger" ] || {
  echo "error: $rledger is not executable" >&2
  exit 2
}
[ -r "$list" ] || {
  echo "error: cannot read $list" >&2
  exit 2
}

count=$(grep -c . "$list" || true)
echo "verify-mode [$label]: $count files (minimum $min), reports=$reports, $jobs jobs"
if [ "$count" -lt "$min" ]; then
  echo "::error::verify-mode [$label]: only $count files, expected at least $min; the corpus did not come up" >&2
  exit 1
fi

work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/verify-mode.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/fail" "$work/done" "$work/home" "$work/run"

# A hermetic environment: no config file, no cache, no color, no pager, and
# none of the fast-path variables from the caller.
for v in $(env | sed -n 's/^\(RLEDGER_[A-Z_]*\)=.*/\1/p'); do unset "$v"; done
export HOME="$work/home" XDG_CONFIG_HOME="$work/home/.config"
export BEANCOUNT_DISABLE_LOAD_CACHE=1 NO_COLOR=1 NO_PAGER=1 TZ=UTC LC_ALL=C
export RLEDGER="$rledger" WORK="$work" REPORTS="$reports"

worker() {
  local file=$1
  local key
  key=$(printf '%s' "$file" | sha1sum | cut -c1-16)
  local dir="$WORK/run/$key"
  mkdir -p "$dir"
  local cmds=("check")
  if [ "$REPORTS" = 1 ]; then
    cmds+=("report balances" "report balsheet" "report income" "report register"
      "report journal --running" "report holdings")
  fi
  local fail="$WORK/fail/$key"
  local cmd code
  for cmd in "${cmds[@]}"; do
    code=0
    # shellcheck disable=SC2086 # `cmd` is a subcommand and its flags
    RLEDGER_VERIFY=1 timeout 300 "$RLEDGER" $cmd "$file" >"$dir/v.out" 2>"$dir/v.err" || code=$?
    # 124 is `timeout`'s exit: a hang is a failure too (the header says so),
    # and below 100 it used to read as an ordinary error exit.
    if [ "$code" -ge 100 ] || [ "$code" -eq 124 ] || grep -q -e 'rledger verify:' -e 'panicked at' "$dir/v.err"; then
      {
        echo "=== VERIFY FAILED (exit $code): rledger $cmd $file"
        head -c 4000 "$dir/v.err"
        echo
      } >>"$fail"
    fi
    local a=0 b=0
    # shellcheck disable=SC2086
    timeout 300 "$RLEDGER" $cmd "$file" >"$dir/a.out" 2>"$dir/a.err" || a=$?
    # shellcheck disable=SC2086
    RLEDGER_FAST_PATHS=0 timeout 300 "$RLEDGER" $cmd "$file" >"$dir/b.out" 2>"$dir/b.err" || b=$?
    if [ "$a" -ge 100 ] || [ "$b" -ge 100 ] || [ "$a" -eq 124 ] || [ "$b" -eq 124 ]; then
      {
        echo "=== CRASH/TIMEOUT (exit $a with fast paths, $b without; 124 = timed out): rledger $cmd $file"
        head -c 2000 "$dir/a.err"
        head -c 2000 "$dir/b.err"
        echo
      } >>"$fail"
    elif [ "$a" != "$b" ] || ! cmp -s "$dir/a.out" "$dir/b.out" || ! cmp -s "$dir/a.err" "$dir/b.err"; then
      {
        echo "=== FAST PATHS OFF DIFFER (exit $a on, $b off): rledger $cmd $file"
        diff "$dir/a.out" "$dir/b.out" | head -40 || true
        diff "$dir/a.err" "$dir/b.err" | head -40 || true
        echo
      } >>"$fail"
    fi
  done
  rm -rf "$dir"
  : >"$WORK/done/$key"
}
export -f worker

# shellcheck disable=SC2016 # expanded by the worker's shell, not this one
tr '\n' '\0' <"$list" | xargs -0 -r -n 1 -P "$jobs" bash -c 'worker "$1"' _

done_count=$(find "$work/done" -type f | wc -l)
fail_count=$(find "$work/fail" -type f | wc -l)
echo "verify-mode [$label]: $done_count of $count files run, $fail_count failed"
if [ "$done_count" -ne "$(sort -u "$list" | grep -c .)" ]; then
  echo "::error::verify-mode [$label]: $done_count files finished of $count listed" >&2
  exit 1
fi
if [ "$fail_count" -gt 0 ]; then
  find "$work/fail" -type f -print0 | xargs -0 cat | head -c 200000
  echo "::error::verify-mode [$label]: $fail_count files failed (above)" >&2
  exit 1
fi
