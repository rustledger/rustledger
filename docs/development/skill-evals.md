---
title: Agent skill evals
description: Measuring whether the rledger agent skill helps, with and without it, on several models
---

# Agent skill evals

The repository ships an agent skill, [`skills/rledger/`](https://github.com/rustledger/rustledger/tree/main/skills/rledger), that teaches a coding agent to use `rledger`. Two things keep it honest:

| What | Proves | Where |
|------|--------|-------|
| `skill_drift_test` | The skill is **accurate**: every command and flag it names exists, its sample ledger checks clean | `crates/rustledger/tests/skill_drift_test.rs`, in CI |
| Skill evals | The skill **helps**: agents given it do the tasks better than agents without it, and it loads when it should and only then | `tests/skill-evals/`, run by hand |

The evals follow the "Evaluation and iteration" section of Anthropic's [skill authoring best practices](https://platform.claude.com/docs/en/agents-and-tools/agent-skills/best-practices): several evaluation scenarios, a baseline without the skill, the same scenarios on Haiku, Sonnet and Opus, and prompts that should and should not trigger the skill.

## What is measured

**Task scenarios** (`kind: "task"`) are jobs a user would give an agent, drawn from what the skill teaches and the mistakes it warns about:

| Scenario | The task | What it catches |
|----------|----------|-----------------|
| `fix-unbalanced-unopened` | Make a ledger with an `E3001` and an `E1001` validate | A plug posting, or an edited balance assertion, instead of the real fix |
| `bql-food-total` | Total `Expenses:Food` for 2024 into `answer.txt` | An unanchored `~ 'Food'` (matches `Expenses:Charity:Food-Bank`), wrong year, a missed refund |
| `add-txn-balance` | Add a forgotten purchase | An invented account name, an assertion edited to match |
| `format-ledger` | Align a messy file | Hand-alignment that changes an amount or drops a comment |
| `ambiguous-lot` | Explain `E4003`, sell from the oldest lot | Picking the wrong lot, no explanation |
| `balance-same-day` | Fix an assertion dated the day of the transfer it should include | Changing the amount, moving the transfer, adding a `pad` |
| `included-file` | Fix "never opened" errors from checking an included file | Adding `open`s to the included file instead of checking the root |

Each one is run twice per model: **with** the skill and **without** it. Pass or fail is decided by the scenario's checks against the files the agent left, never by reading its answer: `rledger check` exits 0, a BQL query returns exactly the expected rows, `rledger format --check` passes, a file is unchanged, a query's rows are the same as on the original fixture (nothing else changed), a line is or is not present, the first number in `answer.txt` is the expected one.

**Trigger scenarios** (`kind: "trigger"`) are prompts that should load the skill (a Beancount error message, a BQL request, a bank CSV import, a `.bean` file) and prompts that should not (a Python function, a Rust borrow-checker question, summing a plain CSV, a git question). They run only with the skill, with a small turn cap, and pass when the skill's activation matches `expect_activation`.

**Activation** is read from the run's transcript: a `Skill` tool call naming the skill, or a `Read` (or `Bash`) of its `SKILL.md` or `references/`. The task tables report it too, so a "with" run that passed without ever loading the skill shows as such.

## How a run is isolated

Every run copies the scenario's fixture into a fresh directory and runs `claude -p` there with `--output-format stream-json`, a turn cap and a wall-clock timeout. `rledger` is put first on the agent's `PATH` from the binary under test.

- **With skill**: a throwaway plugin holding a copy of `skills/rledger` is passed with `--plugin-dir`. **Without**: the same command minus that flag. The self-test asserts the two commands differ by nothing else.
- `--setting-sources project` (the run directory has no project settings), `--strict-mcp-config` and `CLAUDE_CODE_DISABLE_AUTO_MEMORY=1` keep the user's own skills, plugins, MCP servers, `CLAUDE.md` and memory out of both arms. `--config isolated` goes further, with an empty `CLAUDE_CONFIG_DIR` per run; it needs `ANTHROPIC_API_KEY`, since a fresh config has no login. Without a key, `--config user` (the default then) reuses the logged-in config with those exclusions.
- Each run's init message lists the skills and plugins the agent was given. A "with" run that did not get the skill, a "without" run that did, or a run that saw a user plugin or MCP server is reported **INVALID** and not scored, as is a run that could not authenticate.
- The agent's tools are `Bash, Read, Edit, Write, Glob, Grep, Skill` in both arms, with `--permission-mode bypassPermissions` so nothing waits for a prompt. It runs in a scratch directory, but it can run commands: run the live evals on a machine or runner you are happy to give an agent.

## Running it

The checkers need an `rledger` binary; build one (`cargo build --release --bin rledger`) or pass `--rledger PATH`.

### Self-test (free, no model calls)

```bash
python3 -I tests/skill-evals/run.py --self-test --rledger target/release/rledger
```

It validates every scenario file, then runs each task's checks on canned agent outputs under `tests/skill-evals/selftest/`: the untouched fixture must fail, each `expect: pass` output (a correctly fixed ledger, the right answer) must pass, and each `expect: fail` output (a plug posting, a still-broken ledger, the unanchored-regex answer) must fail. It also tests activation detection, the arm isolation check, command construction and the report on canned transcripts. CI runs it in `ci.yml`'s `regressions` job.

### A live run

Needs the Claude Code CLI (`claude`) logged in, or `ANTHROPIC_API_KEY`.

```bash
# Smoke: two tasks and two triggers on Haiku
python3 -I tests/skill-evals/run.py --rledger target/release/rledger --models haiku \
  --scenario bql-food-total --scenario balance-same-day \
  --scenario trigger-bql-query --scenario no-trigger-python --jobs 3

# The full matrix: every scenario, three models, three repeats
python3 -I tests/skill-evals/run.py --rledger target/release/rledger \
  --models haiku,sonnet,opus --repeat 3 --jobs 4 --max-budget-usd 2 --out ~/skill-evals-$(date +%F)
```

| Flag | Default | Meaning |
|------|---------|---------|
| `--models` | `haiku,sonnet,opus` | `claude --model` values |
| `--repeat N` | 1 | runs per scenario × model × arm; more than one shows the variance |
| `--scenario ID` | all | id or glob, repeatable |
| `--kind` | `all` | `task` or `trigger` only |
| `--arms` | `with,without` | task arms; trigger scenarios always run with the skill |
| `--rledger` | `target/release/rledger` | the binary on the agent's `PATH` and used by the checkers |
| `--skill-dir` | `skills/rledger` | the skill under test, for evaluating a draft |
| `--max-turns` / `--trigger-max-turns` | 30 / 4 | agent turn caps |
| `--timeout` | 600 | wall-clock seconds per run |
| `--max-budget-usd` | none | per-run spend cap, passed to `claude` |
| `--config` | `auto` | `isolated`, `user`, or `auto` (isolated when `ANTHROPIC_API_KEY` is set) |
| `--jobs` | 1 | runs in parallel |
| `--dry-run` | | list the runs and print one command |

The manual [Skill evals workflow](https://github.com/rustledger/rustledger/actions/workflows/skill-evals.yml) (`workflow_dispatch` only) runs the same thing on a runner when the repository has an `ANTHROPIC_API_KEY` secret, puts the table in the job summary and uploads the transcripts. Without the secret it skips with a notice.

## Reading the results

The output directory holds `results.md`, `results.json` (one record per run: verdict, each check's detail, activation, turns, tokens, cost) and `runs/<scenario>__<model>__<arm>__<rep>/` with the transcript and the files the agent left.

- **The per-model delta** (with-skill pass rate minus without) is the headline: positive means the skill helps that model. A skill can matter on Haiku and not on Opus; that is the reason to test all three.
- **Skill loaded (with)** in the per-scenario table: a with-skill pass where the skill never loaded is a baseline pass, not the skill's. A low rate on task scenarios means the description is not making agents reach for it.
- **Used rledger**: whether the agent ran `rledger` at all. Without the skill an agent often reasons by hand, which can pass a small fixture but does not scale.
- **Triggers**: every should-trigger row should be activated, every should-not row not. A should-not that activates means the description is too broad.
- **Failed task checks** list each failing check with what it saw, which usually names the mistake (`answer 392.60 != 252.61` is the unanchored regex).

With `--repeat 1`, one flip is noise; rerun the scenario with `--repeat 5` before acting on a single difference.

## Adding a scenario

1. Put the starting files under `tests/skill-evals/fixtures/<name>/`.

1. Write `tests/skill-evals/scenarios/<id>.json` (the file name is the id):

   ```json
   {
     "id": "my-scenario",
     "kind": "task",
     "description": "What it tests and which wrong answers it catches.",
     "fixture": "my-scenario",
     "prompt": "What a user would type.",
     "checks": [
       {"type": "rledger_check", "file": "ledger.beancount"},
       {"type": "query", "file": "ledger.beancount", "query": "SELECT sum(number) WHERE account = 'Expenses:Food'", "expect": [["12.50"]]}
     ],
     "selftest": [
       {"name": "right", "overlay": "my-scenario/right", "expect": "pass"},
       {"name": "plausible-wrong", "overlay": "my-scenario/plausible-wrong", "expect": "fail"}
     ]
   }
   ```

   Check types: `rledger_check` (exit 0), `format_check`, `query` (rows equal `expect`; decimals compare by value), `query_unchanged` (same rows as on the fixture), `unchanged` (byte-identical to the fixture), `contains` / `not_contains` (multiline regex), `count` (regex matches equal `expect`), `answer` (the file's first number equals `expect`), `exists`.

1. Under `tests/skill-evals/selftest/<id>/<case>/`, put the files a correct agent would leave and the files a plausible wrong one would (only the changed files: they are laid over the fixture). Every task needs at least one of each, and the untouched fixture must fail; the self-test enforces all three.

1. Run the self-test.

A trigger scenario needs only `id`, `kind: "trigger"`, `description`, `prompt`, `expect_activation` and a `fixture` (or `null`).
