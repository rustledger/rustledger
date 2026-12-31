"""Run many BQL queries against ONE ledger, each as `bean-query` would.

Used by `compat-bql-test.py` (its default `--oracle-mode batched`). Running
`bean-query FILE QUERY` once per (file, query) pair pays the interpreter
start, the beancount/beanquery imports and the ledger load on every pair:
about 0.3 s of CPU before the first row, against a few milliseconds for the
query itself. With 51 queries over ~700 ledgers that was nearly all of the
nightly's BQL step (#3584). Here the imports and the load happen once per
ledger, and every query then runs in a `fork()`ed child of the loaded
process, so it starts from exactly the state a fresh `bean-query` has after
loading and cannot see anything an earlier query did.

Per query the result is what the CLI would have produced:

* stdout and stderr are captured at the file-descriptor level, prefixed with
  whatever the imports and the load wrote (every CLI invocation would print
  the load errors again), so plugin output and C-level writes are kept too;
* the exit status is the CLI's: 0, a `SystemExit` code, 1 with a traceback
  for an uncaught exception, 1 with `Aborted!` where click would print it;
* a query is killed after `timeout` seconds minus the time the imports and
  the load took, the budget the CLI's whole-process timeout leaves it.

The batch is a MIRROR of `beanquery.shell.main` (beanquery 0.2.0): the
source scheme prefix, the `click.File` output stream and the `BQLShell`
arguments are copied from it. `MAIN_SOURCE_SHA256` pins that function's
source, so a beanquery bump that changes it stops the run instead of
silently testing against something that is no longer `bean-query`; re-read
`main`, update the mirror below, then the hash. The comparison against the
real CLI is `compat-bql-test.py --oracle-mode per-query`, which must give
byte-identical results (see the comment on `--oracle-mode` there).

Usage (internal): python3 compat-bql-oracle.py LEDGER JOBS_JSON OUTDIR TIMEOUT

JOBS_JSON is a list of {"query": str, "format": "text" | "csv"}. For job i
the batch writes OUTDIR/<i>.out and OUTDIR/<i>.err (raw bytes) and
OUTDIR/results.json, a list of {"rc": int, "timeout": bool}.
"""

import time

START = time.monotonic()

import contextlib  # noqa: E402
import json  # noqa: E402
import os  # noqa: E402
import sys  # noqa: E402

# The console script `bean-query` runs with its bin directory as sys.path[0];
# a script runs with its own directory there. Drop ours so nothing in
# `scripts/` can shadow a module a ledger's plugin imports.
if sys.path and os.path.abspath(sys.path[0]) == os.path.dirname(os.path.abspath(__file__)):
    sys.path.pop(0)

MAIN_SOURCE_SHA256 = "6f4a003c4a0f59ab1e55c2abad8840462997f42ac1d0661f9c27b8cfe86397a0"


# Streams to flush before a descriptor changes hands: the standard ones, plus
# the output stream `click.File` hands the shell once it exists.
_STREAMS = [sys.stdout, sys.stderr]


def _flush() -> None:
    for stream in _STREAMS:
        # A stream already closed or broken has nothing left to flush.
        with contextlib.suppress(OSError, ValueError):
            stream.flush()


def _redirect(out_path: str, err_path: str, append: bool) -> None:
    """Point fds 1 and 2 at the given files."""
    _flush()
    flags = os.O_WRONLY | os.O_CREAT | (os.O_APPEND if append else os.O_TRUNC)
    for fd, path in ((1, out_path), (2, err_path)):
        target = os.open(path, flags, 0o600)
        os.dup2(target, fd)
        os.close(target)


def _exit_code(exc: BaseException) -> int:
    """The status the interpreter exits with when `exc` escapes `main`.

    Prints what the interpreter (or click) would print for it.
    """
    import traceback

    if isinstance(exc, SystemExit):
        code = exc.code
        if code is None:
            return 0
        if isinstance(code, int):
            return code
        print(code, file=sys.stderr)
        return 1
    if isinstance(exc, (EOFError, KeyboardInterrupt)):
        # click's standalone mode: an empty line, then `Aborted!`, exit 1.
        print(file=sys.stderr)
        print("Aborted!", file=sys.stderr)
        return 1
    traceback.print_exception(exc)
    return 1


def _copy(src: str, dst: str) -> None:
    with open(src, "rb") as f, open(dst, "wb") as g:
        g.write(f.read())


def main() -> int:
    ledger, jobs_path, outdir, timeout_arg = sys.argv[1:5]
    timeout = float(timeout_arg)
    with open(jobs_path) as f:
        jobs = json.load(f)

    load_out = os.path.join(outdir, "load.out")
    load_err = os.path.join(outdir, "load.err")
    saved_out, saved_err = os.dup(1), os.dup(2)
    _redirect(load_out, load_err, append=False)
    shell = None
    load_rc = None
    try:
        import hashlib
        import inspect
        import re

        import click
        from beanquery import shell as bqshell

        digest = hashlib.sha256(inspect.getsource(bqshell.main.callback).encode()).hexdigest()
        if digest != MAIN_SOURCE_SHA256:
            _flush()
            os.dup2(saved_err, 2)
            print(
                "compat-bql-oracle: beanquery.shell.main is not the function this "
                f"batch mirrors (source sha256 {digest}). Re-check the mirror in "
                "scripts/compat-bql-oracle.py against it, then update "
                "MAIN_SOURCE_SHA256.",
                file=sys.stderr,
            )
            return 3

        # Mirror of beanquery.shell.main (0.2.0), up to `shell.onecmd(query)`.
        source = ledger if re.match("[a-z]{2,}:", ledger) else "beancount:" + ledger
        output = click.File("w").convert("-", None, None)
        _STREAMS.append(output)
        # `interactive` is `sys.stdin.isatty() and not query`: always False with
        # a query. runinit=True, numberify=False, errors=not no_errors=True.
        shell = bqshell.BQLShell(source, output, False, True, "text", False, True)
    # Whatever escapes, as the interpreter would see it escape `main`.
    except (Exception, SystemExit, KeyboardInterrupt) as exc:
        load_rc = _exit_code(exc)
    _flush()
    load_elapsed = time.monotonic() - START
    os.dup2(saved_out, 1)
    os.dup2(saved_err, 2)

    results = []
    for i, job in enumerate(jobs):
        out_path = os.path.join(outdir, f"{i}.out")
        err_path = os.path.join(outdir, f"{i}.err")
        _copy(load_out, out_path)
        _copy(load_err, err_path)
        if load_rc is not None:
            results.append({"rc": load_rc, "timeout": False})
            continue
        budget = timeout - load_elapsed
        if budget <= 0:
            results.append({"rc": -1, "timeout": True})
            continue
        _flush()
        pid = os.fork()
        if pid == 0:
            code = 1
            try:
                _redirect(out_path, err_path, append=True)
                shell.settings.format = job["format"]
                try:
                    shell.onecmd(job["query"])
                    code = 0
                except (Exception, SystemExit, KeyboardInterrupt) as exc:
                    code = _exit_code(exc)
            finally:
                _flush()
                os._exit(code)
        deadline = time.monotonic() + budget
        delay = 0.0005
        timed_out = False
        while True:
            done, status = os.waitpid(pid, os.WNOHANG)
            if done:
                break
            if time.monotonic() >= deadline:
                os.kill(pid, 9)
                os.waitpid(pid, 0)
                timed_out = True
                break
            time.sleep(delay)
            delay = min(delay * 2, 0.02)
        rc = -1 if timed_out else os.waitstatus_to_exitcode(status)
        results.append({"rc": rc, "timeout": timed_out})

    with open(os.path.join(outdir, "results.json"), "w") as f:
        json.dump(results, f)
    return 0


if __name__ == "__main__":
    sys.exit(main())
