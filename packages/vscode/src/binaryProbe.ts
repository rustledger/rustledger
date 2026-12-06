// Whether the configured `rledger-lsp` can be started, and if not, why.
//
// The extension probes the server with `rledger-lsp --version` before starting
// it. A failed probe used to be reported as "Could not find …" whatever the
// cause, which sent Windows users whose binary was present but blocked by
// Smart App Control (or another App Control for Business / WDAC policy) off to
// reinstall a binary they already had (#3355).
//
// What Node reports when Windows refuses to start the binary. libuv's
// `uv_spawn` calls `CreateProcessW` and translates `GetLastError()` with
// `uv_translate_sys_error` (`src/win/process.c`, `src/win/error.c`). The
// policy blocks fail `CreateProcessW` with
//
//   - 4551 `ERROR_SYSTEM_INTEGRITY_POLICY_VIOLATION`, whose system message is
//     "An Application Control policy has blocked this file." (HRESULT
//     0x800711C7): Smart App Control and App Control for Business, and
//   - 1260 `ERROR_ACCESS_DISABLED_BY_POLICY`, "This program is blocked by
//     group policy.": AppLocker and Software Restriction Policies.
//
// Neither is in libuv's translation table, so both become `UV_UNKNOWN`, which
// Node surfaces as `code: "UNKNOWN"`, `errno: -4094`, `syscall:
// "spawnSync <file>"` (`spawn` for the async API). The Windows code itself is
// lost, so "UNKNOWN from spawn on Windows" is the most specific signal there
// is; reports of exactly this for Smart App Control-blocked unsigned binaries
// include Turborepo (Code Integrity event 3077, VerifiedAndReputableDesktop)
// and anomalyco/browse#317. It is not proof (other start failures outside the
// table read the same), which is why the message says "most likely".
//
// "Not found" is `ENOENT`: libuv's own PATH search yields
// `ERROR_FILE_NOT_FOUND` when it finds nothing, and `CreateProcessW`'s
// not-found errors map to it too. Any other error means the file was found and
// did not start, and is reported with what Node said.

/** libuv's `UV_UNKNOWN` on Windows (`UV__UNKNOWN` in `uv/errno.h`). */
const UV_UNKNOWN_WIN = -4094;

/** The issue tracking code signing; its body lists the workarounds. */
export const APP_CONTROL_ISSUE_URL =
  "https://github.com/rustledger/rustledger/issues/3355";

export type ProbeOutcome =
  | { kind: "ok" }
  | { kind: "not-found" }
  | { kind: "blocked-by-policy"; detail: string }
  | { kind: "failed"; detail: string };

// The fields of a `child_process` error read here. Spawn failures carry
// `code`/`errno`/`syscall`; a probe that started and exited non-zero carries
// `status`/`signal`/`stderr` instead.
interface ProbeError {
  code?: unknown;
  errno?: unknown;
  syscall?: unknown;
  status?: unknown;
  signal?: unknown;
  stderr?: unknown;
  message?: unknown;
}

function isSpawnError(e: ProbeError): boolean {
  return typeof e.syscall === "string" && e.syscall.startsWith("spawn");
}

function describe(e: ProbeError): string {
  if (typeof e.status === "number") {
    const stderr =
      e.stderr === undefined || e.stderr === null ? "" : String(e.stderr).trim();
    return stderr
      ? `exited with code ${e.status}: ${stderr}`
      : `exited with code ${e.status}`;
  }
  if (typeof e.signal === "string") {
    return `killed by signal ${e.signal}`;
  }
  if (typeof e.message === "string" && e.message) {
    return e.message;
  }
  return String(e);
}

/**
 * Classify an error thrown by `execFileSync(command, ["--version"])`.
 *
 * Pure: `platform` is passed in (normally `process.platform`) so every branch
 * is testable on any OS.
 */
export function classifyProbeError(
  err: unknown,
  platform: string,
): ProbeOutcome {
  if (typeof err !== "object" || err === null) {
    return { kind: "failed", detail: String(err) };
  }
  const e = err as ProbeError;
  if (isSpawnError(e) && e.code === "ENOENT") {
    return { kind: "not-found" };
  }
  if (
    platform === "win32" &&
    isSpawnError(e) &&
    (e.code === "UNKNOWN" || e.errno === UV_UNKNOWN_WIN)
  ) {
    return { kind: "blocked-by-policy", detail: describe(e) };
  }
  return { kind: "failed", detail: describe(e) };
}

/** The warning shown for a probe that did not succeed. */
export function probeMessage(
  command: string,
  outcome: Exclude<ProbeOutcome, { kind: "ok" }>,
): string {
  switch (outcome.kind) {
    case "not-found":
      return `Could not find "${command}". Install rustledger to enable language features.`;
    case "blocked-by-policy":
      return (
        `Windows blocked "${command}" from starting, most likely Smart App Control ` +
        `or another application control policy: rustledger's Windows binaries are ` +
        `not code-signed yet. The file is installed; Windows will not run it. ` +
        `See issue #3355 for workarounds, such as running VS Code with WSL. ` +
        `(${outcome.detail})`
      );
    case "failed":
      return `Found "${command}" but it failed to start: ${outcome.detail}`;
  }
}
