# Time one benchmark cold, then warm. Sourced by bench.yml's benchmark steps
# (see the header there for what each mode means), with:
#
#   cmds        bash array of hyperfine `--command-name NAME CMD` pairs, one
#               per tool; NAME is rustledger / beancount / ledger / hledger
#   BENCH       export basename: bench-$BENCH.json (cold), bench-$BENCH-warm.json
#   OUT_INFIX   step-output infix: <tool>_$OUT_INFIX_ms, <tool>_warm_$OUT_INFIX_ms
#
# Both runs use the same commands, file and hyperfine settings; only the
# load-cache env and state differ. Must run from the directory holding
# benchmark.beancount, with `set -euo pipefail` in effect.

# shellcheck disable=SC2154 # cmds is set by the sourcing step
[ "${#cmds[@]}" -gt 0 ] || {
  echo "::error::cold-warm.sh: cmds is empty" >&2
  exit 1
}
: "${BENCH:?}" "${OUT_INFIX:?}"
bench_dir=$(dirname "${BASH_SOURCE[0]}")
# rledger's and beancount's load caches for benchmark.beancount.
caches=(.benchmark.beancount.cache .benchmark.beancount.picklecache)
hyperfine_opts=(--warmup 3 --runs 10)

echo "=== $BENCH: cold (load caches off, every run parses) ==="
rm -f "${caches[@]}"
BEANCOUNT_DISABLE_LOAD_CACHE=1 hyperfine "${hyperfine_opts[@]}" \
  --export-json "bench-$BENCH.json" "${cmds[@]}"

echo "=== $BENCH: warm (each tool's own load cache on) ==="
rm -f "${caches[@]}"
# hyperfine's warmup writes rledger's cache; beancount's must be written up
# front, as it skips loads under 1 s (see beancount_cache.py).
env -u BEANCOUNT_DISABLE_LOAD_CACHE python3 "$bench_dir/beancount_cache.py" seed benchmark.beancount
env -u BEANCOUNT_DISABLE_LOAD_CACHE hyperfine "${hyperfine_opts[@]}" \
  --export-json "bench-$BENCH-warm.json" "${cmds[@]}"
# Prove the timed runs were cache hits. A beancount miss deletes the pickle
# and (under 1 s) never rewrites it, so `verify` failing here means some warm
# run parsed in full.
for c in "${caches[@]}"; do
  if [ ! -f "$c" ]; then
    echo "::error::$BENCH warm run left no $c: the warm timings were not cache hits" >&2
    exit 1
  fi
done
env -u BEANCOUNT_DISABLE_LOAD_CACHE python3 "$bench_dir/beancount_cache.py" verify benchmark.beancount
# Leave no cache behind for any later step to hit by accident.
rm -f "${caches[@]}"

python3 - <<'EOF'
import json
import os

bench, infix = os.environ['BENCH'], os.environ['OUT_INFIX']
times = {}
for mode, path in (('', f'bench-{bench}.json'), ('warm_', f'bench-{bench}-warm.json')):
    with open(path) as f:
        for r in json.load(f)['results']:
            times[f"{r['command']}_{mode}{infix}_ms"] = round(r['mean'] * 1000, 1)
with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
    for key, value in times.items():
        f.write(f'{key}={value}\n')
for tool in ('rustledger', 'beancount', 'ledger', 'hledger'):
    print(f"{tool:<11} cold {times.get(f'{tool}_{infix}_ms')} ms, "
          f"warm {times.get(f'{tool}_warm_{infix}_ms')} ms")
EOF
