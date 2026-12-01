#!/usr/bin/env python3
"""Write, or prove a hit on, beancount's own pickle load cache for a ledger.

    python3 .github/bench/beancount_cache.py seed   benchmark.beancount
    python3 .github/bench/beancount_cache.py verify benchmark.beancount

Why `seed` exists: beancount only writes `.<file>.picklecache` when the load
took at least `loader.PICKLE_CACHE_THRESHOLD` (1 s). The 10K benchmark ledger
loads faster than that on a CI runner, so `bean-check`/`bean-query` on their
own would never write it and every "warm" run would silently parse in full.
`seed` loads the ledger once through beancount's own caching loader with the
threshold at 0, which writes exactly the file beancount writes for a slower
load. The timed commands stay the unmodified `bean-check` / `bean-query`; on
a hit they read that file and skip parsing, as for any ledger over 1 s.

`verify` exits non-zero unless loading the ledger is a cache hit: it swaps the
uncached loader for one that fails, so a miss cannot pass for a hit.
"""

import os
import sys
from pathlib import Path


def main() -> int:
    if len(sys.argv) != 3 or sys.argv[1] not in ("seed", "verify"):
        print(__doc__, file=sys.stderr)
        return 2
    action, ledger = sys.argv[1], sys.argv[2]
    if "BEANCOUNT_DISABLE_LOAD_CACHE" in os.environ:
        print("BEANCOUNT_DISABLE_LOAD_CACHE is set; the cache would be ignored", file=sys.stderr)
        return 1

    from beancount import loader

    cache = Path(loader.get_cache_filename(loader.PICKLE_CACHE_FILENAME, os.path.abspath(ledger)))
    if action == "seed":
        loader.PICKLE_CACHE_THRESHOLD = 0
        loader.initialize(use_cache=True)
        loader.load_file(ledger)
        if not cache.is_file():
            print(f"beancount did not write its load cache {cache}", file=sys.stderr)
            return 1
        print(f"wrote {cache} ({cache.stat().st_size} bytes)")
        return 0

    def miss(*_args, **_kwargs):
        raise SystemExit(f"beancount load cache MISS for {ledger} (cache file {cache})")

    loader._uncached_load_file = miss  # noqa: SLF001 -- the function the cache wraps
    loader.initialize(use_cache=True)
    loader.load_file(ledger)
    print(f"beancount load cache hit: {cache}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
