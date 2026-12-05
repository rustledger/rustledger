#!/usr/bin/env bash
# The PGO training run: what the instrumented `rledger` executes so the
# profile describes the commands users run, not one of them.
#
# Three generated 10K-transaction ledgers (scripts/gen-profile-workload.py):
# `simple` (plain two-posting transfers), `native` (lots at dated costs,
# metadata, balance assertions, prices) and `booking-fifo` (a hundred open lots
# per commodity, every sale a bare `{}`). On each: `check` cold (load cache
# off) and warm (a cache hit), `report balances`, `report register`, three BQL
# queries (a GROUP BY aggregate, one account's running-balance journal, a
# WHERE filter) and `format`. `check` runs several times, so it stays the
# heaviest part of the profile, as it is of real use.
#
# Before this, training was ten `check` runs over one plain ledger, nine of
# them load-cache hits, so the reports, the query engine, the formatter and
# lot booking were optimized blind.
#
# Usage: scripts/pgo-train.sh RLEDGER WORKDIR
#   The caller points LLVM_PROFILE_FILE where it wants the .profraw files.
# Env: PYTHON (default python3) runs the workload generator.
# Run by scripts/pgo-build.sh and by release-build.yml's Windows PGO step, so
# every PGO target trains on the same workload. Must stay bash-3.2 compatible
# (macOS) and run under Git Bash (Windows).
set -euo pipefail

rledger=$1
work=$2
py=${PYTHON:-python3}
here=$(cd "$(dirname "$0")" && pwd)
# The cold and warm runs choose the load cache themselves.
unset BEANCOUNT_DISABLE_LOAD_CACHE BEANCOUNT_LOAD_CACHE_FILENAME

q_groupby="SELECT account, sum(position) GROUP BY account ORDER BY account"
q_where="SELECT date, payee, account, position WHERE number > 100"

# One training command; a failure would leave its path out of the profile
# without anyone noticing, so it stops the build instead.
run() {
  if ! "$rledger" "$@" >/dev/null 2>&1; then
    echo "error: PGO training run failed: rledger $*" >&2
    exit 1
  fi
}

for shape in simple native booking-fifo; do
  ledger="$work/pgo-$shape.beancount"
  "$py" "$here/gen-profile-workload.py" "$shape" 10000 >"$ledger"
  case $shape in
    booking-fifo) account=Assets:Cash ;;
    *) account=Assets:Bank:Checking ;;
  esac
  q_journal="SELECT date, payee, account, position, balance WHERE account = '$account'"

  # Cold: parse, book, validate from the source.
  for _ in 1 2 3; do
    BEANCOUNT_DISABLE_LOAD_CACHE=1 run check "$ledger"
  done
  # Warm: the first run writes the load cache, the rest restore from it.
  rm -f "$work/.pgo-$shape.beancount.cache"
  for _ in 1 2 3 4; do
    run check "$ledger"
  done
  run report "$ledger" balances
  run report "$ledger" register
  run query "$ledger" "$q_groupby"
  run query "$ledger" "$q_journal"
  run query "$ledger" "$q_where"
  run format "$ledger"
done
