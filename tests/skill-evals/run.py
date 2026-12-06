#!/usr/bin/env python3
"""Evaluate whether the rledger agent skill (skills/rledger/) helps an agent.

`crates/rustledger/tests/skill_drift_test.rs` proves the skill is accurate:
every command and flag it names exists. This harness measures whether it
HELPS, the way Anthropic's skill-authoring guide asks ("Evaluation and
iteration"): task scenarios run with and without the skill, on several models,
judged by objective checks; and trigger scenarios that should and should not
load the skill.

For every scenario x model x arm x repeat it copies the scenario's fixture into
a fresh directory, runs Claude Code headless there (`claude -p`, stream-json),
then:

* task scenarios: applies the scenario's checks to the files the agent left
  (`rledger check` exits 0, a query returns the expected rows, the file is
  formatted, a file is unchanged, ...);
* trigger scenarios: reads the transcript for the skill being activated (a
  `Skill` tool call naming it, or its SKILL.md being read).

"With skill" loads a throwaway plugin wrapping a copy of skills/rledger via
`--plugin-dir`; "without" is the same command without it. Each run's init
message is checked so an arm that saw the wrong skill set is reported as
INVALID rather than scored.

Stdlib only; run with `python3 -I`. `--self-test` exercises every checker on
canned agent outputs (no model calls) and is what CI runs.

Usage:
  python3 -I tests/skill-evals/run.py --self-test [--rledger PATH]
  python3 -I tests/skill-evals/run.py --models haiku,sonnet,opus [--repeat 3]
  python3 -I tests/skill-evals/run.py --models haiku --scenario bql-food-total \\
      --scenario trigger-bql-query --out /tmp/evals
See docs/development/skill-evals.md.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as _dt
import decimal
import fnmatch
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
SCENARIOS_DIR = HERE / "scenarios"
FIXTURES_DIR = HERE / "fixtures"
SELFTEST_DIR = HERE / "selftest"
DEFAULT_SKILL_DIR = REPO / "skills" / "rledger"
DEFAULT_RLEDGER = REPO / "target" / "release" / "rledger"

SKILL_NAME = "rledger"
PLUGIN_NAME = "rledger-eval"
# The tools an agent gets. `Skill` is present in BOTH arms so the only
# difference between them is whether the rledger skill exists.
AGENT_TOOLS = "Bash,Read,Edit,Write,Glob,Grep,Skill"
CHECK_TYPES = {
    "rledger_check",
    "format_check",
    "query",
    "query_unchanged",
    "unchanged",
    "contains",
    "not_contains",
    "count",
    "answer",
    "exists",
}
# Minimums from the authoring guide (three evaluations) and this suite's own
# brief: six tasks, three prompts that should trigger, three that should not.
MIN_TASKS = 6
MIN_TRIGGER_POS = 3
MIN_TRIGGER_NEG = 3


# --------------------------------------------------------------------------
# Scenarios
# --------------------------------------------------------------------------


class ScenarioError(Exception):
    pass


def load_scenarios(directory: Path = SCENARIOS_DIR) -> list[dict]:
    scenarios = []
    for path in sorted(directory.glob("*.json")):
        with path.open(encoding="utf-8") as f:
            sc = json.load(f)
        sc["_path"] = str(path)
        validate_scenario(sc)
        if sc["id"] != path.stem:
            raise ScenarioError(f"{path}: id {sc['id']!r} must equal the file name")
        scenarios.append(sc)
    ids = [s["id"] for s in scenarios]
    if len(ids) != len(set(ids)):
        raise ScenarioError("duplicate scenario ids")
    return scenarios


def validate_scenario(sc: dict) -> None:
    where = sc.get("_path", sc.get("id", "?"))
    for key in ("id", "kind", "prompt", "description"):
        if not isinstance(sc.get(key), str) or not sc[key]:
            raise ScenarioError(f"{where}: missing string field {key!r}")
    fixture = sc.get("fixture")
    if fixture is not None and not (FIXTURES_DIR / fixture).is_dir():
        raise ScenarioError(f"{where}: fixture dir fixtures/{fixture} does not exist")
    if sc["kind"] == "task":
        if fixture is None:
            raise ScenarioError(f"{where}: a task scenario needs a fixture")
        checks = sc.get("checks")
        if not checks:
            raise ScenarioError(f"{where}: a task scenario needs checks")
        for c in checks:
            if c.get("type") not in CHECK_TYPES:
                raise ScenarioError(f"{where}: unknown check type {c.get('type')!r}")
            if "file" not in c:
                raise ScenarioError(f"{where}: check {c['type']} needs 'file'")
        cases = sc.get("selftest") or []
        if not any(c["expect"] == "pass" for c in cases):
            raise ScenarioError(f"{where}: needs a self-test case expected to pass")
        if not any(c["expect"] == "fail" for c in cases):
            raise ScenarioError(f"{where}: needs a self-test case expected to fail")
        for c in cases:
            if c["expect"] not in ("pass", "fail"):
                raise ScenarioError(f"{where}: self-test expect must be pass/fail")
            if not (SELFTEST_DIR / c["overlay"]).is_dir():
                raise ScenarioError(f"{where}: overlay selftest/{c['overlay']} missing")
    elif sc["kind"] == "trigger":
        if not isinstance(sc.get("expect_activation"), bool):
            raise ScenarioError(f"{where}: trigger needs boolean expect_activation")
    else:
        raise ScenarioError(f"{where}: kind must be 'task' or 'trigger'")


def check_suite_shape(scenarios: list[dict]) -> None:
    tasks = [s for s in scenarios if s["kind"] == "task"]
    pos = [s for s in scenarios if s["kind"] == "trigger" and s["expect_activation"]]
    neg = [s for s in scenarios if s["kind"] == "trigger" and not s["expect_activation"]]
    if len(tasks) < MIN_TASKS:
        raise ScenarioError(f"need >= {MIN_TASKS} task scenarios, have {len(tasks)}")
    if len(pos) < MIN_TRIGGER_POS:
        raise ScenarioError(f"need >= {MIN_TRIGGER_POS} should-trigger, have {len(pos)}")
    if len(neg) < MIN_TRIGGER_NEG:
        raise ScenarioError(f"need >= {MIN_TRIGGER_NEG} should-not-trigger, have {len(neg)}")


def select_scenarios(scenarios: list[dict], patterns: list[str], kind: str) -> list[dict]:
    out = []
    for s in scenarios:
        if kind != "all" and s["kind"] != kind:
            continue
        if patterns and not any(fnmatch.fnmatchcase(s["id"], p) for p in patterns):
            continue
        out.append(s)
    return out


# --------------------------------------------------------------------------
# Checks (the objective pass criteria)
# --------------------------------------------------------------------------


def rledger_env() -> dict:
    env = dict(os.environ)
    # The checkers must not leave `.x.beancount.cache` files behind or read a
    # stale one the agent's runs wrote.
    env["BEANCOUNT_DISABLE_LOAD_CACHE"] = "1"
    env.pop("RLEDGER_FILE", None)
    return env


def run_rledger(rledger: str, args: list[str], cwd: Path) -> subprocess.CompletedProcess:
    return subprocess.run(
        [rledger, *args],
        cwd=cwd,
        env=rledger_env(),
        capture_output=True,
        text=True,
        timeout=120,
        stdin=subprocess.DEVNULL,
    )


def _norm_cell(v):
    """Decimal strings compare by value ("4" == "4.00"); others exactly."""
    if isinstance(v, bool) or v is None:
        return v
    if isinstance(v, (int, float)):
        return decimal.Decimal(str(v))
    if isinstance(v, str):
        try:
            return decimal.Decimal(v)
        except decimal.InvalidOperation:
            return v
    if isinstance(v, list):
        return [_norm_cell(x) for x in v]
    if isinstance(v, dict):
        return {k: _norm_cell(x) for k, x in v.items()}
    return v


def query_rows(rledger: str, root: Path, file: str, query: str):
    """Rows of a JSON query, or raise with rledger's stderr."""
    p = run_rledger(rledger, ["query", "-f", "json", file, query], root)
    if p.returncode != 0:
        raise RuntimeError(f"query exited {p.returncode}: {p.stderr.strip()[:300]}")
    return json.loads(p.stdout)["rows"]


NUMBER_RE = re.compile(r"-?\d[\d,]*(?:\.\d+)?")


def apply_check(check: dict, root: Path, fixture: Path, rledger: str) -> tuple[bool, str]:
    """Apply one check to the agent's output in `root`. Returns (ok, detail)."""
    t = check["type"]
    path = root / check["file"]
    try:
        if t == "exists":
            return path.is_file(), f"{check['file']} exists" if path.is_file() else "missing"
        if t in ("contains", "not_contains", "count", "answer") and not path.is_file():
            return t == "not_contains", f"{check['file']} missing"
        if t == "rledger_check":
            p = run_rledger(rledger, ["check", "-f", "json", check["file"]], root)
            if p.returncode == 0:
                return True, "check exit 0"
            try:
                diags = json.loads(p.stdout)["diagnostics"]
                codes = sorted({d.get("code", "?") for d in diags if d.get("severity") == "error"})
            except (ValueError, KeyError):
                codes = [p.stderr.strip()[:200]]
            return False, f"check exit {p.returncode}: {', '.join(codes)}"
        if t == "format_check":
            p = run_rledger(rledger, ["format", "--check", check["file"]], root)
            return p.returncode == 0, f"format --check exit {p.returncode}"
        if t == "query":
            rows = query_rows(rledger, root, check["file"], check["query"])
            ok = _norm_cell(rows) == _norm_cell(check["expect"])
            return ok, f"rows {json.dumps(rows)}" + ("" if ok else f" != {json.dumps(check['expect'])}")
        if t == "query_unchanged":
            before = query_rows(rledger, fixture, check["file"], check["query"])
            after = query_rows(rledger, root, check["file"], check["query"])
            ok = _norm_cell(before) == _norm_cell(after)
            return ok, "same rows as the fixture" if ok else f"rows changed: {len(before)} -> {len(after)}"
        if t == "unchanged":
            orig = (fixture / check["file"]).read_bytes()
            ok = path.is_file() and path.read_bytes() == orig
            return ok, "unchanged" if ok else "modified or deleted"
        text = path.read_text(encoding="utf-8", errors="replace")
        if t in ("contains", "not_contains"):
            found = re.search(check["regex"], text, re.MULTILINE) is not None
            ok = found if t == "contains" else not found
            return ok, f"/{check['regex']}/ {'found' if found else 'not found'}"
        if t == "count":
            n = len(re.findall(check["regex"], text, re.MULTILINE))
            return n == check["expect"], f"{n} matches (want {check['expect']})"
        if t == "answer":
            m = NUMBER_RE.search(text)
            if not m:
                return False, "no number in answer"
            got = decimal.Decimal(m.group(0).replace(",", ""))
            ok = got == decimal.Decimal(check["expect"])
            return ok, f"answer {got}" + ("" if ok else f" != {check['expect']}")
    except (RuntimeError, OSError, ValueError, subprocess.TimeoutExpired) as e:
        return False, f"error: {e}"
    raise ScenarioError(f"unknown check type {t}")


def judge_task(sc: dict, root: Path, rledger: str) -> dict:
    fixture = FIXTURES_DIR / sc["fixture"]
    results = []
    for c in sc["checks"]:
        ok, detail = apply_check(c, root, fixture, rledger)
        results.append({"type": c["type"], "file": c["file"], "ok": ok, "detail": detail})
    return {"passed": all(r["ok"] for r in results), "checks": results}


# --------------------------------------------------------------------------
# Transcript analysis
# --------------------------------------------------------------------------


def parse_transcript(lines: list[str]) -> dict:
    """Summarise a stream-json transcript: init, tool calls, final result."""
    info = {"init": None, "result": None, "tool_uses": []}
    for line in lines:
        line = line.strip()
        if not line:
            continue
        try:
            ev = json.loads(line)
        except ValueError:
            continue
        if ev.get("type") == "system" and ev.get("subtype") == "init" and info["init"] is None:
            info["init"] = ev
        elif ev.get("type") == "result":
            info["result"] = ev
        elif ev.get("type") == "assistant":
            for block in (ev.get("message") or {}).get("content") or []:
                if isinstance(block, dict) and block.get("type") == "tool_use":
                    info["tool_uses"].append({"name": block.get("name"), "input": block.get("input") or {}})
    return info


def _is_rledger_skill(name: str) -> bool:
    return name == SKILL_NAME or name.endswith(":" + SKILL_NAME)


def skill_activated(tool_uses: list[dict]) -> bool:
    """The skill was used: a Skill call naming it, or its SKILL.md read."""
    for tu in tool_uses:
        inp = tu["input"]
        if tu["name"] == "Skill" and _is_rledger_skill(str(inp.get("skill", inp.get("command", ""))).lstrip("/")):
            return True
        target = str(inp.get("file_path", "")) + " " + str(inp.get("command", ""))
        if re.search(r"skills/" + SKILL_NAME + r"/(SKILL\.md|references/)", target):
            return True
    return False


def used_rledger(tool_uses: list[dict]) -> bool:
    return any(
        tu["name"] == "Bash" and re.search(r"(^|[\s;&|(/])rledger\s", str(tu["input"].get("command", "")) + " ")
        for tu in tool_uses
    )


def arm_problem(init: dict | None, arm: str) -> str | None:
    """Why this run's skill set does not match its arm, or None."""
    if init is None:
        return "no init message in transcript"
    skills = [str(s) for s in init.get("skills") or []]
    has = any(_is_rledger_skill(s) for s in skills)
    if arm == "with" and not has:
        return "with-skill run did not list the rledger skill"
    if arm == "without" and has:
        return "without-skill run listed an rledger skill: " + ", ".join(s for s in skills if SKILL_NAME in s)
    foreign = [
        p.get("name")
        for p in init.get("plugins") or []
        if p.get("path") != "builtin" and p.get("name") != PLUGIN_NAME
    ]
    if foreign:
        return "user plugins leaked into the run: " + ", ".join(map(str, foreign))
    if init.get("mcp_servers"):
        return "MCP servers leaked into the run"
    return None


# --------------------------------------------------------------------------
# Running an agent
# --------------------------------------------------------------------------


def build_plugin(skill_dir: Path, dest: Path) -> Path:
    """A throwaway plugin holding a copy of the skill, for --plugin-dir."""
    plugin = dest / "plugin"
    if plugin.exists():
        shutil.rmtree(plugin)
    (plugin / ".claude-plugin").mkdir(parents=True)
    (plugin / ".claude-plugin" / "plugin.json").write_text(
        json.dumps({"name": PLUGIN_NAME, "version": "0.0.0", "description": "rledger skill under evaluation"})
    )
    shutil.copytree(skill_dir, plugin / "skills" / SKILL_NAME)
    return plugin


def build_command(args, prompt: str, model: str, arm: str, plugin: Path | None, max_turns: int) -> list[str]:
    cmd = [
        args.claude,
        "-p",
        prompt,
        "--model",
        model,
        "--output-format",
        "stream-json",
        "--verbose",
        "--max-turns",
        str(max_turns),
        "--no-session-persistence",
        # Only project settings: the user's own settings, skills and plugins
        # stay out of both arms (the run's cwd is a fresh dir, so "project" is
        # empty). Checked per run by arm_problem().
        "--setting-sources",
        "project",
        "--strict-mcp-config",
        "--tools",
        AGENT_TOOLS,
        "--permission-mode",
        args.permission_mode,
        "--permission-prompts",
        "none",
    ]
    if args.max_budget_usd:
        cmd += ["--max-budget-usd", str(args.max_budget_usd)]
    if arm == "with":
        assert plugin is not None
        cmd += ["--plugin-dir", str(plugin)]
    return cmd


def agent_env(args, bindir: Path, cfgdir: Path | None) -> dict:
    env = dict(os.environ)
    env["PATH"] = f"{bindir}{os.pathsep}{env.get('PATH', '')}"
    env["CLAUDE_CODE_DISABLE_AUTO_MEMORY"] = "1"
    env.pop("RLEDGER_FILE", None)
    if cfgdir is not None:
        env["CLAUDE_CONFIG_DIR"] = str(cfgdir)
    return env


def run_one(args, sc: dict, model: str, arm: str, rep: int, plugin: Path | None, out: Path) -> dict:
    run_id = f"{sc['id']}__{model}__{arm}__{rep}"
    rundir = out / "runs" / run_id
    if rundir.exists():
        shutil.rmtree(rundir)
    work = rundir / "work"
    bindir = rundir / "bin"
    bindir.mkdir(parents=True)
    if sc.get("fixture"):
        shutil.copytree(FIXTURES_DIR / sc["fixture"], work)
    else:
        work.mkdir()
    (bindir / "rledger").symlink_to(Path(args.rledger).resolve())
    cfgdir = None
    if args.config == "isolated":
        cfgdir = rundir / "claude-config"
        cfgdir.mkdir()
    max_turns = args.max_turns if sc["kind"] == "task" else args.trigger_max_turns
    cmd = build_command(args, sc["prompt"], model, arm, plugin, max_turns)
    started = time.monotonic()
    timed_out = False
    transcript = rundir / "transcript.jsonl"
    with transcript.open("w", encoding="utf-8") as tf, (rundir / "stderr.txt").open("w") as ef:
        proc = subprocess.Popen(
            cmd, cwd=work, env=agent_env(args, bindir, cfgdir), stdout=tf, stderr=ef,
            stdin=subprocess.DEVNULL, start_new_session=True,
        )
        try:
            proc.wait(timeout=args.timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
    elapsed = time.monotonic() - started
    info = parse_transcript(transcript.read_text(encoding="utf-8").splitlines())
    res = info["result"] or {}
    usage = res.get("usage") or {}
    record = {
        "run_id": run_id,
        "scenario": sc["id"],
        "kind": sc["kind"],
        "model": model,
        "resolved_model": (info["init"] or {}).get("model"),
        "arm": arm,
        "rep": rep,
        "exit_code": proc.returncode,
        "timed_out": timed_out,
        "wall_s": round(elapsed, 1),
        "num_turns": res.get("num_turns"),
        "terminal_reason": res.get("terminal_reason"),
        "agent_error": bool(res.get("is_error")) or res == {},
        "cost_usd": res.get("total_cost_usd"),
        "input_tokens": (usage.get("input_tokens") or 0)
        + (usage.get("cache_creation_input_tokens") or 0)
        + (usage.get("cache_read_input_tokens") or 0),
        "output_tokens": usage.get("output_tokens"),
        "activated": skill_activated(info["tool_uses"]),
        "used_rledger": used_rledger(info["tool_uses"]),
        "tool_calls": len(info["tool_uses"]),
        "invalid": arm_problem(info["init"], arm),
    }
    if record["agent_error"] and not record["invalid"] and res.get("result"):
        # e.g. "Not logged in": not a verdict on the skill.
        if re.search(r"(?i)not logged in|api key|authentication|credit balance", str(res.get("result"))):
            record["invalid"] = "agent could not run: " + str(res.get("result"))[:120]
    if sc["kind"] == "task":
        verdict = judge_task(sc, work, args.rledger)
        record["passed"] = verdict["passed"]
        record["checks"] = verdict["checks"]
    else:
        record["expect_activation"] = sc["expect_activation"]
        record["passed"] = record["activated"] == sc["expect_activation"]
    return record


# --------------------------------------------------------------------------
# Reports
# --------------------------------------------------------------------------


def _rate(rs: list[dict]) -> str:
    valid = [r for r in rs if not r["invalid"]]
    if not valid:
        return "n/a"
    return f"{sum(r['passed'] for r in valid)}/{len(valid)}"


def _frac(rs: list[dict]) -> float | None:
    valid = [r for r in rs if not r["invalid"]]
    return sum(r["passed"] for r in valid) / len(valid) if valid else None


def _money(rs: list[dict]) -> str:
    costs = [r["cost_usd"] for r in rs if isinstance(r.get("cost_usd"), (int, float))]
    return f"${sum(costs):.3f}" if costs else "n/a"


def _delta(a: float | None, b: float | None) -> str:
    if a is None or b is None:
        return "n/a"
    return f"{(a - b) * 100:+.0f} pts"


def render_markdown(records: list[dict], meta: dict) -> str:
    lines = [
        "# rledger skill evals",
        "",
        f"- date: {meta['date']}",
        f"- models: {', '.join(meta['models'])}; repeats: {meta['repeat']}; rledger: `{meta['rledger_version']}`",
        f"- config: {meta['config']}; max turns: {meta['max_turns']} (tasks), {meta['trigger_max_turns']} (triggers); timeout {meta['timeout']} s",
        f"- total cost: {_money(records)}",
        "",
    ]
    tasks = [r for r in records if r["kind"] == "task"]
    trig = [r for r in records if r["kind"] == "trigger"]
    models = meta["models"]
    if tasks:
        lines += ["## Tasks: pass rate with vs without the skill", ""]
        lines += ["| model | with skill | without skill | delta | cost (with / without) |", "|---|---|---|---|---|"]
        for m in models:
            w = [r for r in tasks if r["model"] == m and r["arm"] == "with"]
            wo = [r for r in tasks if r["model"] == m and r["arm"] == "without"]
            if w or wo:
                lines.append(
                    f"| {m} | {_rate(w)} | {_rate(wo)} | {_delta(_frac(w), _frac(wo))} | {_money(w)} / {_money(wo)} |"
                )
        lines += ["", "| scenario | model | with | without | skill loaded (with) | used rledger (with / without) |", "|---|---|---|---|---|---|"]
        for sid in sorted({r["scenario"] for r in tasks}):
            for m in models:
                w = [r for r in tasks if r["scenario"] == sid and r["model"] == m and r["arm"] == "with"]
                wo = [r for r in tasks if r["scenario"] == sid and r["model"] == m and r["arm"] == "without"]
                if not (w or wo):
                    continue
                ur = lambda rs: f"{sum(r['used_rledger'] for r in rs)}/{len(rs)}" if rs else "n/a"  # noqa: E731
                act = f"{sum(r['activated'] for r in w)}/{len(w)}" if w else "n/a"
                lines.append(f"| {sid} | {m} | {_rate(w)} | {_rate(wo)} | {act} | {ur(w)} / {ur(wo)} |")
        lines.append("")
    if trig:
        lines += ["## Triggers: skill activation (with-skill arm)", ""]
        lines += ["| scenario | should activate | model | activated | correct |", "|---|---|---|---|---|"]
        for sid in sorted({r["scenario"] for r in trig}):
            for m in models:
                rs = [r for r in trig if r["scenario"] == sid and r["model"] == m]
                if not rs:
                    continue
                valid = [r for r in rs if not r["invalid"]]
                act = f"{sum(r['activated'] for r in valid)}/{len(valid)}" if valid else "n/a"
                lines.append(f"| {sid} | {'yes' if rs[0]['expect_activation'] else 'no'} | {m} | {act} | {_rate(rs)} |")
        lines.append("")
    failed = [r for r in tasks if not r["invalid"] and not r["passed"]]
    if failed:
        lines += ["## Failed task checks", ""]
        for r in failed:
            bad = "; ".join(f"{c['type']} {c['file']}: {c['detail']}" for c in r["checks"] if not c["ok"])
            lines.append(f"- `{r['run_id']}`: {bad}")
        lines.append("")
    invalid = [r for r in records if r["invalid"]]
    if invalid:
        lines += ["## Invalid runs (not scored)", ""]
        lines += [f"- `{r['run_id']}`: {r['invalid']}" for r in invalid]
        lines.append("")
    return "\n".join(lines)


# --------------------------------------------------------------------------
# Self-test: the checkers against canned agent outputs, no model calls
# --------------------------------------------------------------------------


def _overlay_workspace(sc: dict, overlay: str | None, tmp: Path) -> Path:
    work = tmp / "work"
    if work.exists():
        shutil.rmtree(work)
    shutil.copytree(FIXTURES_DIR / sc["fixture"], work)
    if overlay:
        shutil.copytree(SELFTEST_DIR / overlay, work, dirs_exist_ok=True)
    return work


def self_test(rledger: str) -> int:
    failures: list[str] = []

    def expect(cond: bool, what: str) -> None:
        print(("ok    " if cond else "FAIL  ") + what)
        if not cond:
            failures.append(what)

    if not (Path(rledger).is_file() and os.access(rledger, os.X_OK)):
        print(f"FAIL  rledger binary not found at {rledger} (pass --rledger); the checkers need it")
        return 1
    scenarios = load_scenarios()
    check_suite_shape(scenarios)
    expect(True, f"{len(scenarios)} scenarios load and validate; suite has the minimum shape")

    with tempfile.TemporaryDirectory(prefix="skill-evals-selftest-") as t:
        tmp = Path(t)
        for sc in (s for s in scenarios if s["kind"] == "task"):
            # Doing nothing must fail: a check set the untouched fixture
            # passes measures nothing.
            v = judge_task(sc, _overlay_workspace(sc, None, tmp), rledger)
            expect(not v["passed"], f"{sc['id']}: untouched fixture fails")
            for case in sc["selftest"]:
                v = judge_task(sc, _overlay_workspace(sc, case["overlay"], tmp), rledger)
                verdict = "pass" if v["passed"] else "fail"
                detail = "" if verdict == case["expect"] else "  " + json.dumps([c for c in v["checks"] if not c["ok"]] or v["checks"])
                expect(verdict == case["expect"], f"{sc['id']}: canned '{case['name']}' -> {case['expect']}{detail}")

    # Activation detection on canned transcripts.
    def tr(*blocks, skills=("rledger-eval:rledger",), plugins=None):
        init = {"type": "system", "subtype": "init", "skills": list(skills), "mcp_servers": [],
                "plugins": plugins if plugins is not None else [{"name": PLUGIN_NAME, "path": "/x"}, {"name": "b", "path": "builtin"}]}
        msgs = [json.dumps(init)]
        msgs += [json.dumps({"type": "assistant", "message": {"content": [b]}}) for b in blocks]
        msgs.append(json.dumps({"type": "result", "total_cost_usd": 0.01, "num_turns": 2, "usage": {}}))
        return parse_transcript(msgs)

    skill_call = {"type": "tool_use", "name": "Skill", "input": {"skill": "rledger-eval:rledger"}}
    read_skill = {"type": "tool_use", "name": "Read", "input": {"file_path": "/p/plugin/skills/rledger/SKILL.md"}}
    other_skill = {"type": "tool_use", "name": "Skill", "input": {"skill": "dataviz"}}
    bash_rl = {"type": "tool_use", "name": "Bash", "input": {"command": "rledger check -f json ledger.beancount"}}
    bash_other = {"type": "tool_use", "name": "Bash", "input": {"command": "cat ledger.beancount # mentions rledger-ish"}}
    expect(skill_activated(tr(skill_call)["tool_uses"]), "activation: Skill call naming rledger")
    expect(skill_activated(tr(read_skill)["tool_uses"]), "activation: SKILL.md read")
    expect(not skill_activated(tr(other_skill, bash_rl)["tool_uses"]), "activation: another skill + rledger use is not activation")
    expect(used_rledger(tr(bash_rl)["tool_uses"]), "used_rledger: bash rledger call")
    expect(not used_rledger(tr(bash_other)["tool_uses"]), "used_rledger: no rledger call")
    t = tr(skill_call)
    expect(t["result"]["total_cost_usd"] == 0.01, "transcript: result message parsed")
    expect(arm_problem(t["init"], "with") is None, "arm check: with-skill run listing the skill is valid")
    expect(arm_problem(t["init"], "without") is not None, "arm check: without-skill run listing the skill is INVALID")
    expect(arm_problem(tr(skills=("dataviz",))["init"], "with") is not None, "arm check: with-skill run missing the skill is INVALID")
    leaked = tr(skills=("dataviz",), plugins=[{"name": "someones-plugin", "path": "/home/x"}])["init"]
    expect(arm_problem(leaked, "without") is not None, "arm check: a user plugin leaking in is INVALID")
    expect(arm_problem(None, "with") is not None, "arm check: missing init is INVALID")

    # Command construction: the arms differ only by --plugin-dir.
    ns = argparse.Namespace(claude="claude", permission_mode="bypassPermissions", max_budget_usd=None)
    w = build_command(ns, "p", "haiku", "with", Path("/plug"), 5)
    wo = build_command(ns, "p", "haiku", "without", None, 5)
    expect(w[: len(wo)] == wo and w[len(wo):] == ["--plugin-dir", "/plug"], "command: arms differ only by --plugin-dir")
    expect("--setting-sources" in wo and wo[wo.index("--setting-sources") + 1] == "project", "command: user settings excluded")

    # Report rendering.
    recs = [
        {"run_id": "a", "kind": "task", "scenario": "s", "model": "haiku", "arm": "with", "passed": True, "invalid": None, "cost_usd": 0.1, "used_rledger": True, "activated": True, "checks": []},
        {"run_id": "b", "kind": "task", "scenario": "s", "model": "haiku", "arm": "without", "passed": False, "invalid": None, "cost_usd": 0.1, "used_rledger": False, "activated": False,
         "checks": [{"type": "query", "file": "f", "ok": False, "detail": "x"}]},
    ]
    md = render_markdown(recs, {"date": "d", "models": ["haiku"], "repeat": 1, "rledger_version": "v", "config": "user",
                                "max_turns": 1, "trigger_max_turns": 1, "timeout": 1})
    expect("| haiku | 1/1 | 0/1 | +100 pts |" in md, "report: per-model delta row")
    expect("| s | haiku | 1/1 | 0/1 | 1/1 | 1/1 / 0/1 |" in md, "report: per-scenario row")

    print()
    if failures:
        print(f"self-test FAILED: {len(failures)} problem(s)")
        return 1
    print("self-test passed")
    return 0


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--self-test", action="store_true", help="test the checkers on canned outputs; no model calls")
    ap.add_argument("--rledger", default=os.environ.get("RLEDGER_BIN", str(DEFAULT_RLEDGER)),
                    help="rledger binary put on the agent's PATH and used by the checkers (default: target/release/rledger)")
    ap.add_argument("--models", default="haiku,sonnet,opus", help="comma-separated --model values (default: haiku,sonnet,opus)")
    ap.add_argument("--repeat", type=int, default=1, help="runs per scenario x model x arm (default 1)")
    ap.add_argument("--scenario", action="append", default=[], help="scenario id or glob; repeatable (default: all)")
    ap.add_argument("--kind", choices=["all", "task", "trigger"], default="all")
    ap.add_argument("--arms", default="with,without", help="task arms to run (trigger scenarios always run 'with' only)")
    ap.add_argument("--skill-dir", default=str(DEFAULT_SKILL_DIR), help="skill to evaluate (default: skills/rledger)")
    ap.add_argument("--out", help="output dir (default: a new dir under the system temp dir)")
    ap.add_argument("--claude", default="claude", help="Claude Code CLI binary")
    ap.add_argument("--max-turns", type=int, default=30, help="agent turn cap for task scenarios")
    ap.add_argument("--trigger-max-turns", type=int, default=4, help="agent turn cap for trigger scenarios")
    ap.add_argument("--timeout", type=int, default=600, help="wall-clock seconds per run")
    ap.add_argument("--max-budget-usd", type=float, help="per-run spend cap passed to claude")
    ap.add_argument("--jobs", type=int, default=1, help="runs in parallel")
    ap.add_argument("--permission-mode", default="bypassPermissions",
                    help="claude --permission-mode for the unattended agent (runs in a scratch dir)")
    ap.add_argument("--config", choices=["auto", "isolated", "user"], default="auto",
                    help="isolated: fresh CLAUDE_CONFIG_DIR per run (needs ANTHROPIC_API_KEY); "
                         "user: the user's own login, with user settings/skills/plugins excluded; "
                         "auto: isolated when ANTHROPIC_API_KEY is set, else user")
    ap.add_argument("--dry-run", action="store_true", help="print the planned runs and one command, run nothing")
    args = ap.parse_args(argv)
    # Absolute: the checkers run rledger with the scratch workspace as cwd, so a
    # relative path (`./target/release/rledger`) would not resolve there.
    args.rledger = str(Path(args.rledger).absolute())

    if args.self_test:
        return self_test(args.rledger)

    if args.config == "auto":
        args.config = "isolated" if os.environ.get("ANTHROPIC_API_KEY") else "user"
    if not Path(args.rledger).is_file():
        print(f"rledger binary not found: {args.rledger} (build it or pass --rledger)", file=sys.stderr)
        return 2
    skill_dir = Path(args.skill_dir)
    if not (skill_dir / "SKILL.md").is_file():
        print(f"no SKILL.md in {skill_dir}", file=sys.stderr)
        return 2
    scenarios = select_scenarios(load_scenarios(), args.scenario, args.kind)
    if not scenarios:
        print("no scenario matches", file=sys.stderr)
        return 2
    models = [m.strip() for m in args.models.split(",") if m.strip()]
    task_arms = [a.strip() for a in args.arms.split(",") if a.strip()]
    if not set(task_arms) <= {"with", "without"} or not task_arms:
        print("--arms takes with and/or without", file=sys.stderr)
        return 2

    plan = []
    for sc in scenarios:
        arms = task_arms if sc["kind"] == "task" else ["with"]
        for m in models:
            for arm in arms:
                for rep in range(1, args.repeat + 1):
                    plan.append((sc, m, arm, rep))
    out = Path(args.out) if args.out else Path(tempfile.mkdtemp(prefix="skill-evals-"))
    out.mkdir(parents=True, exist_ok=True)
    plugin = build_plugin(skill_dir, out)
    if args.dry_run:
        for sc, m, arm, rep in plan:
            print(f"{sc['id']:28} {m:8} {arm:8} rep {rep}")
        print("\nexample:", " ".join(build_command(args, "<prompt>", models[0], "with", plugin, args.max_turns)))
        return 0

    version = run_rledger(args.rledger, ["--version"], out).stdout.strip()
    print(f"{len(plan)} runs -> {out} (config: {args.config}, {version})", flush=True)
    records = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futs = {pool.submit(run_one, args, sc, m, arm, rep, plugin, out): (sc, m, arm, rep) for sc, m, arm, rep in plan}
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            records.append(r)
            status = "INVALID" if r["invalid"] else ("pass" if r["passed"] else "FAIL")
            cost = f"${r['cost_usd']:.3f}" if isinstance(r.get("cost_usd"), (int, float)) else "-"
            print(f"[{len(records)}/{len(plan)}] {r['run_id']}: {status} (act={r['activated']}, turns={r['num_turns']}, {cost}, {r['wall_s']}s)", flush=True)
    records.sort(key=lambda r: (r["kind"], r["scenario"], r["model"], r["arm"], r["rep"]))
    meta = {
        "date": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "models": models,
        "repeat": args.repeat,
        "rledger_version": version,
        "config": args.config,
        "max_turns": args.max_turns,
        "trigger_max_turns": args.trigger_max_turns,
        "timeout": args.timeout,
    }
    (out / "results.json").write_text(json.dumps({"meta": meta, "runs": records}, indent=2) + "\n")
    md = render_markdown(records, meta)
    (out / "results.md").write_text(md + "\n")
    print("\n" + md)
    print(f"results: {out / 'results.md'} and {out / 'results.json'}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
