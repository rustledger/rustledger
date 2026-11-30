"""A stdlib-only LSP client that drives `rledger-lsp` for `instr-bench.py`.

`instr-bench.py` imports this; it is not a command of its own. A CLI workload
is one process with arguments. An LSP workload is a conversation: the server
starts under cachegrind, this module plays the editor over stdio (JSON-RPC
with `Content-Length` framing), and the count is the server's total for the
whole session, `initialize` to `exit`.

Determinism, which is the whole point of the suite:

  * Nothing here sleeps or polls. Every step sends a message and then blocks
    in `read()` on the server's stdout until the message it is waiting for
    arrives. The server is idle while the client thinks, and a thread blocked
    in a syscall executes no instructions, so how long the client takes (or
    how slow the machine is) does not reach the count.
  * The edit workload goes through the diagnostics debounce
    (`DIAGNOSTICS_DEBOUNCE`, 200 ms). The main loop waits for it in
    `crossbeam_channel::select!` on an `at(deadline)` timer, which parks the
    thread until the deadline (a futex wait with a timeout), not a spin. The
    200 ms are wall clock spent asleep; they cost no instructions.
  * The client sends nothing while it waits, so the server never has a
    message and a timer in flight at once: the order in which it handles
    events is fixed by the script, not by the scheduler.
  * The workload's hang guard is a watchdog thread in THIS process that kills
    the server's process group. It is not in the measured process and the
    script never waits on it.
  * `didOpen` searches upward from the file for a root journal
    (`discover_journal_upward_within`, `discover_include_roots_within`) and
    reads `.beancount`/`.bean` files it finds on the way, up to the workspace
    folder that contains the file. The session declares the workdir as that
    folder, so only ledgers inside the workdir can be read; another ledger
    there would be read and counted, and the number would describe the
    machine. `foreign_ledgers` refuses that. (Before the search was bounded
    by the workspace, it read up to 8 directories ABOVE the workdir and
    looked for conventional root names all the way to `/`: two generated
    ledgers a few levels up added 25M instructions, 2%.)

What still varies is glibc malloc's heap layout. `rledger-lsp` ships on the
system allocator, and its reader, writer and main threads allocate and free
concurrently (the writer frees a message after writing it, while the main
loop may already be allocating for the next), so `realloc` moving or not and
`memcmp` crossing a page or not differ by a few hundred thousand instructions
run to run: under 0.05% here. `GLIBC_TUNABLES` (`arena_max=1`, a fixed
`mmap_threshold`) did not reduce it reliably and moves the count by 0.4%, i.e.
it would measure a configuration nobody runs, so it is not set.
"""

from __future__ import annotations

import json
import os
import pathlib
import re
import signal
import subprocess
import threading
import time
from collections.abc import Callable
from typing import BinaryIO

# What each script does after `initialize`/`initialized` and the `didOpen`
# of the ledger, before `shutdown`/`exit`.
SCRIPTS = ("open-diagnostics", "format", "edit")


class ProtocolError(Exception):
    """The server said something the script did not expect, or went away."""


def frame(obj: dict) -> bytes:
    """One JSON-RPC message with its `Content-Length` header (in bytes)."""
    body = json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return b"Content-Length: %d\r\n\r\n" % len(body) + body


def read_message(stream: BinaryIO) -> dict | None:
    """Read one framed message. None on a clean EOF between messages.

    The header block is `Name: value` lines ended by an empty line; only
    `Content-Length` matters (`Content-Type` is allowed and ignored). Header
    names are case-insensitive. The body is exactly `Content-Length` bytes of
    UTF-8 JSON, which may itself contain newlines.
    """
    length: int | None = None
    first = True
    while True:
        line = stream.readline()
        if not line:
            if first:
                return None
            raise ProtocolError("EOF inside a message header")
        first = False
        if line in (b"\r\n", b"\n"):
            break
        name, sep, value = line.decode("ascii", errors="replace").partition(":")
        if not sep:
            raise ProtocolError(f"malformed header line {line!r}")
        if name.strip().lower() == "content-length":
            try:
                length = int(value.strip())
            except ValueError:
                raise ProtocolError(f"bad Content-Length {value.strip()!r}") from None
            if length < 0:
                raise ProtocolError(f"negative Content-Length {length}")
    if length is None:
        raise ProtocolError("message without a Content-Length header")
    body = stream.read(length)
    if len(body) != length:
        raise ProtocolError(f"EOF inside a message body ({len(body)} of {length} bytes)")
    return json.loads(body)


class Client:
    """The editor side of one session. Strictly request, then wait."""

    def __init__(self, proc: subprocess.Popen, transcript: list[str]):
        self.proc = proc
        self.transcript = transcript
        self.next_id = 0

    def _send(self, obj: dict) -> None:
        self.transcript.append(f"-> {obj.get('method', 'response')} {obj.get('id', '')}".rstrip())
        self.proc.stdin.write(frame(obj))
        self.proc.stdin.flush()

    def notify(self, method: str, params: dict | None) -> None:
        self._send({"jsonrpc": "2.0", "method": method, "params": params})

    def request(self, method: str, params: dict | None) -> object:
        """Send a request and block until its response; return the result."""
        self.next_id += 1
        rid = self.next_id
        self._send({"jsonrpc": "2.0", "id": rid, "method": method, "params": params})
        msg = self.wait(lambda m: "method" not in m and m.get("id") == rid, f"response to {method}")
        if "error" in msg:
            raise ProtocolError(f"{method} failed: {msg['error']}")
        return msg.get("result")

    def wait(self, want: Callable[[dict], bool], what: str) -> dict:
        """Block until a message `want` accepts arrives; answer server requests meanwhile.

        A server-to-client request (`client/registerCapability`) is answered
        with a null result, which is the success reply for the ones a server
        sends, so the server is never left waiting on the client.
        """
        while True:
            msg = read_message(self.proc.stdout)
            if msg is None:
                raise ProtocolError(f"server closed its output while waiting for {what}")
            method = msg.get("method")
            self.transcript.append(f"<- {method or 'response'} {msg.get('id', '')}".rstrip())
            if method is not None and "id" in msg:
                self._send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
                continue
            if want(msg):
                return msg

    def diagnostics(self, uri: str) -> list:
        """Block until the next `publishDiagnostics` for `uri`; return its diagnostics."""
        msg = self.wait(
            lambda m: m.get("method") == "textDocument/publishDiagnostics"
            and m.get("params", {}).get("uri") == uri,
            f"publishDiagnostics for {uri}",
        )
        return msg["params"].get("diagnostics", [])


# The server's root search, from `rustledger_loader::discover`: every
# `.beancount`/`.bean` in the opened file's directory and the ones above it, up
# to `MAX_LEVELS` directories but never above the workspace folder that holds
# the file (`root_search_ceiling`), is read (`discover_include_roots_within`),
# and `COMMON_ROOT_NAMES` are looked for within the same bound
# (`discover_journal_upward_within`). `drive` declares `wd` as the workspace.
# Mirrored, not called, because this side is Python; if the bound changes
# there, change it here, or the guard below checks the wrong set.
DISCOVER_MAX_LEVELS = 8


def foreign_ledgers(wd: pathlib.Path, ledger: pathlib.Path) -> list[pathlib.Path]:
    """Ledger files the server's root search would read besides `ledger`.

    `wd` is the workspace folder the session declares, and `ledger` lies
    inside it. Anything found is input to the measured process, so the count
    would describe the machine rather than the workload. Nothing above `wd`
    can be read, so nothing above it is looked at here.
    """
    if wd not in (ledger.parent, *ledger.parent.parents):
        raise ValueError(f"{ledger} is not inside the workspace {wd}")
    found = []
    d = ledger.parent
    for _ in range(DISCOVER_MAX_LEVELS):
        try:
            entries = list(d.iterdir())
        except OSError:
            entries = []
        found.extend(e for e in entries
                     if e != ledger and e.suffix in (".beancount", ".bean"))
        if d == wd:
            break
        d = d.parent
    return sorted(found)


HEADER = re.compile(r'^\d{4}-\d\d-\d\d \* ".*"$')


def one_line_edit(text: str) -> tuple[str, int]:
    """`text` with one transaction's narration changed, and that line's index.

    The middle transaction header, so the edit is neither at the cheap start
    nor at the end of the file. A narration edit keeps the ledger clean: an
    amount edit would unbalance a transaction and measure the error path.
    """
    lines = text.split("\n")
    for i in range(len(lines) // 2, len(lines)):
        if HEADER.match(lines[i]):
            lines[i] = lines[i][:-1] + ' (edited)"'
            return "\n".join(lines), i
    raise ValueError("no transaction header in the second half of the ledger")


def drive(
    script: str,
    cmd: list[str],
    ledger: pathlib.Path,
    wd: pathlib.Path,
    env: dict[str, str],
    timeout: int,
    expect_diagnostics: int = 0,
) -> dict:
    """Run one LSP session under `cmd` (valgrind ... rledger-lsp).

    Returns the same shape `instr-bench.py` records for a CLI workload, minus
    the instruction count, which the caller reads from the cachegrind log:
    `status` is `ok`, `timeout`, `error` or `unexpected-diagnostics` (a
    valid count, like the CLI's `unexpected-exit`, but of the wrong program).
    """
    if script not in SCRIPTS:
        raise ValueError(f"unknown LSP script {script!r}")
    stray = foreign_ledgers(wd, ledger)
    if stray:
        return {"status": "error", "instructions": None, "seconds": 0.0,
                "detail": "the server's root search would read ledgers besides the workload "
                          "(the workdir must hold no other ledger): "
                          f"{', '.join(map(str, stray[:3]))}"}
    text = ledger.read_text(encoding="utf-8")
    uri = ledger.as_uri()
    transcript: list[str] = []
    timed_out = threading.Event()
    start = time.monotonic()
    detail = ""
    with open(wd / "stderr", "wb") as err:
        proc = subprocess.Popen(cmd, env=env, cwd=wd, stdin=subprocess.PIPE,
                                stdout=subprocess.PIPE, stderr=err, start_new_session=True)

        def kill() -> None:
            timed_out.set()
            os.killpg(proc.pid, signal.SIGKILL)

        watchdog = threading.Timer(timeout, kill)
        watchdog.daemon = True
        watchdog.start()
        try:
            c = Client(proc, transcript)
            c.request("initialize", {
                "processId": None,
                "clientInfo": {"name": "instr-bench"},
                "rootUri": wd.as_uri(),
                "workspaceFolders": [{"uri": wd.as_uri(), "name": wd.name}],
                "capabilities": {},
            })
            c.notify("initialized", {})
            c.notify("textDocument/didOpen", {"textDocument": {
                "uri": uri, "languageId": "beancount", "version": 1, "text": text}})
            diags = c.diagnostics(uri)
            if script == "format":
                edits = c.request("textDocument/formatting", {
                    "textDocument": {"uri": uri},
                    "options": {"tabSize": 2, "insertSpaces": True}})
                if not isinstance(edits, list):
                    raise ProtocolError(f"formatting returned {type(edits).__name__}, not edits")
                detail = f"{len(edits)} edit(s)"
            elif script == "edit":
                edited, line = one_line_edit(text)
                c.notify("textDocument/didChange", {
                    "textDocument": {"uri": uri, "version": 2},
                    "contentChanges": [{"text": edited}]})
                diags = c.diagnostics(uri)
                detail = f"edited line {line + 1}"
            c.request("shutdown", None)
            c.notify("exit", None)
            proc.stdin.close()
            rc = proc.wait()
        except (ProtocolError, OSError, ValueError) as e:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
            if timed_out.is_set():
                return {"status": "timeout", "instructions": None,
                        "seconds": round(time.monotonic() - start, 1),
                        "detail": f"killed after {timeout}s under cachegrind"}
            (wd / "transcript").write_text("\n".join(transcript) + "\n")
            return {"status": "error", "instructions": None,
                    "seconds": round(time.monotonic() - start, 1),
                    "detail": f"{e} (transcript in {wd / 'transcript'})"}
        finally:
            watchdog.cancel()
    (wd / "transcript").write_text("\n".join(transcript) + "\n")
    seconds = round(time.monotonic() - start, 1)
    if timed_out.is_set():
        return {"status": "timeout", "instructions": None, "seconds": seconds,
                "detail": f"killed after {timeout}s under cachegrind"}
    if rc != 0:
        return {"status": "error", "instructions": None, "seconds": seconds,
                "detail": f"server exited {rc} after shutdown/exit"}
    if len(diags) != expect_diagnostics:
        # Still a count, but of a different program: a clean ledger that
        # started producing diagnostics measures the error path.
        return {"status": "unexpected-diagnostics", "instructions": None, "seconds": seconds,
                "detail": f"{len(diags)} diagnostic(s), expected {expect_diagnostics}"}
    return {"status": "ok", "instructions": None, "seconds": seconds, "detail": detail}
