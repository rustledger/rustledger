// Tests for classifying a failed `rledger-lsp --version` probe (#3355): a
// missing binary, one Windows refused to start (Smart App Control or another
// application control policy), and one that started and failed.
//
// The error objects have the shape Node gives `execFileSync` failures: spawn
// failures carry `code`/`errno`/`syscall`/`path`; a probe that ran and exited
// non-zero carries `status`/`signal`/`stderr`. The blocked case is what Node
// reports for CreateProcessW failing with 4551 or 1260, which libuv does not
// translate (`UV_UNKNOWN`, errno -4094 on Windows).

const assert = require("node:assert/strict");
const test = require("node:test");
const path = require("node:path");

const { classifyProbeError, probeMessage, APP_CONTROL_ISSUE_URL } = require(
  path.join(__dirname, "..", "out", "binaryProbe.test.cjs"),
);

const EXE = "C:\\Users\\u\\.cargo\\bin\\rledger-lsp.exe";

function spawnError(code, errno, file = EXE) {
  const err = new Error(`spawnSync ${file} ${code}`);
  err.code = code;
  err.errno = errno;
  err.syscall = `spawnSync ${file}`;
  err.path = file;
  return err;
}

function exitError(status, stderr) {
  const err = new Error(`Command failed: ${EXE} --version`);
  err.status = status;
  err.signal = null;
  err.stderr = Buffer.from(stderr);
  return err;
}

test("test_classifyProbeError_enoent_is_not_found_on_windows", () => {
  assert.deepEqual(classifyProbeError(spawnError("ENOENT", -4058), "win32"), {
    kind: "not-found",
  });
});

test("test_classifyProbeError_enoent_is_not_found_on_linux", () => {
  assert.deepEqual(
    classifyProbeError(spawnError("ENOENT", -2, "rledger-lsp"), "linux"),
    { kind: "not-found" },
  );
});

test("test_classifyProbeError_unknown_spawn_on_windows_is_policy_block", () => {
  const outcome = classifyProbeError(spawnError("UNKNOWN", -4094), "win32");
  assert.equal(outcome.kind, "blocked-by-policy");
  assert.match(outcome.detail, /UNKNOWN/);
});

test("test_classifyProbeError_async_spawn_syscall_is_policy_block", () => {
  const err = spawnError("UNKNOWN", -4094);
  err.syscall = "spawn";
  assert.equal(classifyProbeError(err, "win32").kind, "blocked-by-policy");
});

test("test_classifyProbeError_uv_unknown_errno_without_code_is_policy_block", () => {
  const err = spawnError(undefined, -4094);
  assert.equal(classifyProbeError(err, "win32").kind, "blocked-by-policy");
});

test("test_classifyProbeError_unknown_spawn_off_windows_is_generic_failure", () => {
  const outcome = classifyProbeError(spawnError("UNKNOWN", -4094), "linux");
  assert.equal(outcome.kind, "failed");
});

test("test_classifyProbeError_eperm_on_windows_is_generic_failure", () => {
  // ERROR_ACCESS_DENIED (a file ACL, not an application control policy)
  // maps to EPERM: the binary was found but is not reported as policy-blocked.
  const outcome = classifyProbeError(spawnError("EPERM", -4048), "win32");
  assert.equal(outcome.kind, "failed");
  assert.match(outcome.detail, /EPERM/);
});

test("test_classifyProbeError_eacces_on_linux_is_generic_failure", () => {
  const outcome = classifyProbeError(
    spawnError("EACCES", -13, "/usr/bin/rledger-lsp"),
    "linux",
  );
  assert.equal(outcome.kind, "failed");
  assert.match(outcome.detail, /EACCES/);
});

test("test_classifyProbeError_nonzero_exit_reports_code_and_stderr", () => {
  assert.deepEqual(
    classifyProbeError(exitError(3, "error: bad flag\n"), "win32"),
    { kind: "failed", detail: "exited with code 3: error: bad flag" },
  );
});

test("test_classifyProbeError_nonzero_exit_without_stderr", () => {
  assert.deepEqual(classifyProbeError(exitError(1, ""), "linux"), {
    kind: "failed",
    detail: "exited with code 1",
  });
});

test("test_classifyProbeError_killed_by_signal", () => {
  const err = new Error("Command failed");
  err.status = null;
  err.signal = "SIGKILL";
  assert.deepEqual(classifyProbeError(err, "linux"), {
    kind: "failed",
    detail: "killed by signal SIGKILL",
  });
});

test("test_classifyProbeError_non_object_is_generic_failure", () => {
  assert.deepEqual(classifyProbeError("boom", "win32"), {
    kind: "failed",
    detail: "boom",
  });
});

test("test_probeMessage_not_found_keeps_install_wording", () => {
  assert.equal(
    probeMessage("rledger-lsp", { kind: "not-found" }),
    'Could not find "rledger-lsp". Install rustledger to enable language features.',
  );
});

test("test_probeMessage_policy_block_names_cause_and_issue", () => {
  const msg = probeMessage(EXE, {
    kind: "blocked-by-policy",
    detail: "spawnSync x UNKNOWN",
  });
  assert.doesNotMatch(msg, /Could not find/);
  assert.match(msg, /Windows blocked/);
  assert.match(msg, /Smart App Control/);
  assert.match(msg, /not code-signed/);
  assert.match(msg, /#3355/);
  assert.match(msg, /WSL/);
  assert.equal(APP_CONTROL_ISSUE_URL, "https://github.com/rustledger/rustledger/issues/3355");
});

test("test_probeMessage_generic_failure_includes_detail", () => {
  assert.equal(
    probeMessage("rledger-lsp", { kind: "failed", detail: "exited with code 3: oops" }),
    'Found "rledger-lsp" but it failed to start: exited with code 3: oops',
  );
});

// The real thing, not a hand-built error: what this Node's execFileSync throws
// for a command that does not exist and for one that exits non-zero.
test("test_classifyProbeError_real_execFileSync_errors", () => {
  const { execFileSync } = require("node:child_process");
  const run = (cmd, args) => {
    try {
      execFileSync(cmd, args, { stdio: ["ignore", "ignore", "pipe"] });
    } catch (err) {
      return err;
    }
    assert.fail(`${cmd} unexpectedly succeeded`);
  };
  const missing = run("rledger-lsp-does-not-exist-3355", ["--version"]);
  assert.deepEqual(classifyProbeError(missing, process.platform), { kind: "not-found" });

  const failing = run(process.execPath, ["-e", "process.stderr.write('nope'); process.exit(7)"]);
  assert.deepEqual(classifyProbeError(failing, process.platform), {
    kind: "failed",
    detail: "exited with code 7: nope",
  });
});
