#!/usr/bin/env bash
# Run regression tests against rledger
#
# Supports inline assertions in beancount files via ; ASSERT: comments:
#
#   ; ASSERT: no_errors
#   ; ASSERT: error_count == 0
#   ; ASSERT: check_stderr !contains "ambiguous"
#   ; ASSERT: check_stderr contains "warning"
#   ; ASSERT: check_stdout contains "Potential duplicate"
#   ; ASSERT: query "SELECT DISTINCT account" contains "Equity:Currency:USD"
#   ; ASSERT: query "SELECT DISTINCT account" row_count == 4
#
# Files without ASSERT comments fall back to exit-code-only checking (exit 0 = pass).
#
# Usage: ./scripts/test-regressions.sh [rledger-binary [FILE...]]
#
# With FILEs, runs those ledgers instead of tests/regressions/issue-*.beancount
# (CI runs the example plugins' `example.beancount` ledgers this way, #3624).

set -e

RLEDGER="${1:-./target/release/rledger}"
shift || true
TESTS_DIR="tests/regressions"
if [ "$#" -gt 0 ]; then
  TEST_FILES=("$@")
else
  TEST_FILES=("$TESTS_DIR"/issue-*.beancount)
fi
PASSED=0
FAILED=0
FAILED_TESTS=""

# Create temp files for output capture; clean up on exit
STDERR_TMP=$(mktemp)
QUERY_STDERR_TMP=$(mktemp)
trap 'rm -f "$STDERR_TMP" "$QUERY_STDERR_TMP"' EXIT

# Build if binary doesn't exist
if [ ! -f "$RLEDGER" ]; then
  echo "Building rledger..."
  cargo build --release --bin rledger
fi

echo "Running regression tests..."
echo "Binary: $RLEDGER"
echo "Tests:  ${TEST_FILES[*]}"
echo ""

# Run a query and validate it succeeded. Sets query_out on success.
# Returns 1 if the query command itself failed.
run_query() {
  local file="$1"
  local bql="$2"
  local query_exit=0
  query_out=$("$RLEDGER" query "$file" "$bql" 2>"$QUERY_STDERR_TMP") || query_exit=$?
  local query_stderr
  query_stderr=$(cat "$QUERY_STDERR_TMP" 2>/dev/null || true)
  if [ "$query_exit" -ne 0 ]; then
    echo "    FAIL: query command failed (exit $query_exit)"
    echo "    query: $bql"
    if [ -n "$query_stderr" ]; then
      echo "    stderr: $(head -3 <<<"$query_stderr")"
    fi
    return 1
  fi
  return 0
}

# Run a single assertion. Returns 0 on success, 1 on failure.
# Globals: RLEDGER, check_stdout, check_stderr, check_exit, check_json
run_assertion() {
  local file="$1"
  local assertion="$2"

  # no_errors: exit code must be 0
  if [[ $assertion == "no_errors" ]]; then
    if [ "$check_exit" -ne 0 ]; then
      echo "    FAIL: expected no errors, got exit $check_exit"
      echo "    stderr: $(head -5 <<<"$check_stderr")"
      return 1
    fi
    return 0
  fi

  # error_count == N (uses cached JSON output from the main check run)
  if [[ $assertion =~ ^error_count\ *==\ *([0-9]+)$ ]]; then
    local expected="${BASH_REMATCH[1]}"
    local actual
    actual=$(echo "$check_json" | grep -oE '"error_count"[[:space:]]*:[[:space:]]*[0-9]+' | grep -oE '[0-9]+' | head -n1 || echo "")
    if [ -z "$actual" ]; then
      # Fallback: count error lines in text output
      actual=$(echo "$check_stdout" | grep -cE '(^error\[|: error\[)' || echo "0")
    fi
    if [ "$actual" != "$expected" ]; then
      echo "    FAIL: error_count == $expected, got $actual"
      return 1
    fi
    return 0
  fi

  # check_stderr / check_stdout contains "TEXT" (`check` prints its
  # diagnostics, warnings included, on stdout)
  if [[ $assertion =~ ^check_(stderr|stdout)\ +contains\ +\"(.+)\"$ ]]; then
    local stream="${BASH_REMATCH[1]}"
    local pattern="${BASH_REMATCH[2]}"
    local text="$check_stderr"
    [ "$stream" = stdout ] && text="$check_stdout"
    if ! echo "$text" | grep -qF -- "$pattern"; then
      echo "    FAIL: $stream should contain \"$pattern\""
      echo "    $stream: $(head -5 <<<"$text")"
      return 1
    fi
    return 0
  fi

  # check_stderr / check_stdout !contains "TEXT"
  if [[ $assertion =~ ^check_(stderr|stdout)\ +\!contains\ +\"(.+)\"$ ]]; then
    local stream="${BASH_REMATCH[1]}"
    local pattern="${BASH_REMATCH[2]}"
    local text="$check_stderr"
    [ "$stream" = stdout ] && text="$check_stdout"
    if echo "$text" | grep -qF -- "$pattern"; then
      echo "    FAIL: $stream should NOT contain \"$pattern\""
      echo "    found: $(grep -F -- "$pattern" <<<"$text" | head -3)"
      return 1
    fi
    return 0
  fi

  # query "BQL" contains "TEXT"
  if [[ $assertion =~ ^query\ +\"(.+)\"\ +contains\ +\"(.+)\"$ ]]; then
    local bql="${BASH_REMATCH[1]}"
    local pattern="${BASH_REMATCH[2]}"
    if ! run_query "$file" "$bql"; then
      return 1
    fi
    if ! echo "$query_out" | grep -qF -- "$pattern"; then
      echo "    FAIL: query output should contain \"$pattern\""
      echo "    query: $bql"
      echo "    output: $(head -10 <<<"$query_out")"
      return 1
    fi
    return 0
  fi

  # query "BQL" !contains "TEXT"
  if [[ $assertion =~ ^query\ +\"(.+)\"\ +\!contains\ +\"(.+)\"$ ]]; then
    local bql="${BASH_REMATCH[1]}"
    local pattern="${BASH_REMATCH[2]}"
    if ! run_query "$file" "$bql"; then
      return 1
    fi
    if echo "$query_out" | grep -qF -- "$pattern"; then
      echo "    FAIL: query output should NOT contain \"$pattern\""
      echo "    query: $bql"
      echo "    found: $(grep -F -- "$pattern" <<<"$query_out" | head -3)"
      return 1
    fi
    return 0
  fi

  # query "BQL" row_count == N
  if [[ $assertion =~ ^query\ +\"(.+)\"\ +row_count\ *==\ *([0-9]+)$ ]]; then
    local bql="${BASH_REMATCH[1]}"
    local expected="${BASH_REMATCH[2]}"
    if ! run_query "$file" "$bql"; then
      return 1
    fi
    # Every line after the header and its rule is one row (the table has
    # no footer, and a row of NULLs is a line of spaces, not an empty line);
    # an empty result prints nothing at all.
    local actual
    actual=$(printf '%s' "$query_out" | tail -n +3 | grep -c '' || true)
    if [ "$actual" != "$expected" ]; then
      echo "    FAIL: query row_count == $expected, got $actual"
      echo "    query: $bql"
      echo "    output: $(head -10 <<<"$query_out")"
      return 1
    fi
    return 0
  fi

  echo "    FAIL: unknown assertion syntax: $assertion"
  return 1
}

for f in "${TEST_FILES[@]}"; do
  if [ ! -f "$f" ]; then
    # The glob matched nothing, or a named file is missing. A suite that
    # finds no tests must not pass (AGENTS.md: availability-gated tests fail
    # loudly).
    echo "No such test ledger: $f" >&2
    exit 1
  fi

  BASENAME=$(basename "$f")
  if [[ $BASENAME == issue-* ]]; then
    LABEL="#$(echo "$BASENAME" | sed 's/issue-\([0-9]*\).*/\1/')"
  else
    # Not an issue file: label it by its path.
    LABEL=$f
  fi

  # Extract ASSERT lines from the file
  assertions=()
  while IFS= read -r line; do
    assertions+=("$line")
  done < <(grep '^; ASSERT: ' "$f" | sed 's/^; ASSERT: //')

  # Run rledger check and capture output (text mode)
  check_stdout=""
  check_stderr=""
  check_exit=0
  check_stdout=$("$RLEDGER" check --no-cache "$f" 2>"$STDERR_TMP") || check_exit=$?
  check_stderr=$(cat "$STDERR_TMP" 2>/dev/null || true)

  # Also run in JSON mode once (cached for error_count assertions)
  check_json=$("$RLEDGER" check --format json --no-cache "$f" 2>/dev/null || true)

  if [ ${#assertions[@]} -eq 0 ]; then
    # No assertions — fall back to exit-code-only
    if [ "$check_exit" -eq 0 ]; then
      echo "✓ $LABEL passed (exit-code only)"
      PASSED=$((PASSED + 1))
    else
      echo "✗ $LABEL FAILED (exit $check_exit)"
      FAILED=$((FAILED + 1))
      FAILED_TESTS="$FAILED_TESTS $LABEL"
    fi
  else
    # Run each assertion
    test_failed=0
    for assertion in "${assertions[@]}"; do
      if ! run_assertion "$f" "$assertion"; then
        test_failed=1
      fi
    done

    if [ "$test_failed" -eq 0 ]; then
      echo "✓ $LABEL passed (${#assertions[@]} assertions)"
      PASSED=$((PASSED + 1))
    else
      echo "✗ $LABEL FAILED"
      FAILED=$((FAILED + 1))
      FAILED_TESTS="$FAILED_TESTS $LABEL"
    fi
  fi
done

echo ""
echo "Results: $PASSED passed, $FAILED failed"

if [ $FAILED -gt 0 ]; then
  echo "Failed tests:$FAILED_TESTS"
  exit 1
fi
