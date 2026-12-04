#!/usr/bin/env bash
# Build `rledger` with profile-guided optimization, the way the release ships it
# on its PGO targets (x86_64-unknown-linux-gnu, aarch64-apple-darwin).
#
# The one copy of the recipe: release-build.yml's "Build with PGO (Unix)" step
# runs it to make the shipped binary, and bench.yml runs it so the cross-tool
# benchmark times that same binary rather than a plainer build. Change the
# recipe here and both follow. (Windows runs the same three steps in
# PowerShell in release-build.yml, with its own copy of the workload generator.)
#
# What it builds: `[profile.release]` (thin LTO, codegen-units = 1, strip),
# `--locked --no-default-features --features mimalloc`, over the workspace's default
# members as the release does, instrumented, trained on ten `rledger check`
# runs over a generated 10K-transaction ledger, then rebuilt with the profile.
#
# Usage: scripts/pgo-build.sh [TARGET]
#   TARGET, if given, must be the host triple: cargo-pgo always builds for the
#   host, and the release passes its matrix target to catch a mismatch.
# Needs: cargo-pgo, the llvm-tools-preview component, python3.
# Writes: <target dir>/<host triple>/release/rledger, and prints its path last.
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

work="${RUNNER_TEMP:-${TMPDIR:-/tmp}}"
workload="$work/benchmark.beancount"

# A representative workload for PGO profiling.
python3 - "$workload" <<'EOF'
import random
import sys
from datetime import date, timedelta
random.seed(42)
accounts = [
    "Assets:Bank:Checking", "Assets:Bank:Savings", "Assets:Investments:Stocks",
    "Liabilities:CreditCard", "Expenses:Food:Groceries", "Expenses:Food:Restaurant",
    "Expenses:Transport:Gas", "Expenses:Utilities:Electric", "Income:Salary", "Equity:Opening-Balances",
]
benchmark_path = sys.argv[1]
with open(benchmark_path, "w") as f:
    f.write('option "operating_currency" "USD"\n\n')
    for acc in accounts:
        f.write(f"2020-01-01 open {acc}\n")
    f.write("\n")
    start_date = date(2020, 1, 1)
    for i in range(10000):
        d = start_date + timedelta(days=i // 10)
        amount = round(random.uniform(5, 500), 2)
        expense = random.choice([a for a in accounts if a.startswith("Expenses:")])
        source = random.choice(["Assets:Bank:Checking", "Liabilities:CreditCard"])
        f.write(f'{d} * "Payee {i % 100}" "Transaction {i}"\n')
        f.write(f"  {expense}  {amount} USD\n")
        f.write(f"  {source}\n\n")
print(f"Generated benchmark at {benchmark_path}")
EOF

target_dir=$(cargo metadata --no-deps --format-version 1 |
  python3 -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])')
rledger="$target_dir/$host/release/rledger"

# Step 1: Build instrumented binary
cargo pgo build -- --locked --no-default-features --features mimalloc

# Step 2: Run workload to collect profile data
for _ in 1 2 3 4 5 6 7 8 9 10; do
  "$rledger" check "$workload" >/dev/null 2>&1
done

# Step 3: Build optimized binary using profile data
cargo pgo optimize build -- --locked --no-default-features --features mimalloc

echo "$rledger"
