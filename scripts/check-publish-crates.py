#!/usr/bin/env python3
"""Guardrail: every publishable workspace crate reaches crates.io.

`release-publish.yml` publishes with `cargo publish --workspace`, which takes
every crate whose `publish` setting allows it, in dependency order. It replaced
a hand-maintained, hand-ordered `CRATES=( ... )` array that broke two
releases, v0.14.0 (`rustledger-ops` listed after a crate that needed it) and
v0.16.0 (`rustledger-completion` missing), and whose last order held only
because its one out-of-order dependency was a dev-dependency. This checks the workflow still
publishes that way, so membership and order cannot drift again.

With `--check-registry`, also verifies every publishable crate already EXISTS
on crates.io. Off by default so the per-PR run stays offline; RELEASING.md
calls it with the flag at release pre-flight.

Pure stdlib so it runs identically in CI and locally.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request

WORKFLOW = ".github/workflows/release-publish.yml"

# crates.io rejects requests without one, with 403 — which reads as "exists"
# to a naive status check. Send a real one and treat only 404 as absent.
USER_AGENT = "rustledger release pre-flight (https://github.com/rustledger/rustledger)"

# Retried rather than treated as an answer: rate limiting and gateway errors
# say nothing about whether the crate exists.
RETRYABLE = frozenset({408, 425, 429, 500, 502, 503, 504})
ATTEMPTS = 4
BACKOFF_SECONDS = 1.5


def publishable_crates() -> set[str]:
    out = subprocess.check_output(
        ["cargo", "metadata", "--format-version", "1", "--no-deps"]
    )
    meta = json.loads(out)
    # `publish == []` means `publish = false`; anything else is publishable.
    return {p["name"] for p in meta["packages"] if p.get("publish") != []}


def publishes_whole_workspace() -> bool:
    """The publish job runs `cargo publish --workspace` and no crate list."""
    with open(WORKFLOW, encoding="utf-8") as f:
        text = f.read()
    return "cargo publish --workspace" in text and not re.search(r"CRATES=\(", text)


def unpublished(crates: set[str]) -> list[str]:
    """Which of `crates` crates.io has never seen.

    Trusted-publishing OIDC tokens cannot CREATE a crate, only push new
    versions of one that exists, so a crate that has never been published by
    hand fails the release with `403 Trusted Publishing tokens do not support
    creating new crates` — and every crate depending on it then fails with
    `no matching package`. That is v0.22.0, where `rustledger-returns` and
    `rustledger-budget` were both correctly listed in the array and neither
    had ever been published, so this script passed and the release broke
    half-way through distributing.
    """
    absent = []
    for crate in sorted(crates):
        req = urllib.request.Request(
            f"https://crates.io/api/v1/crates/{crate}",
            headers={"User-Agent": USER_AGENT},
        )
        # 404 is the answer we are here for and never retried. Everything else
        # that is not a definitive answer — rate limiting, a bad gateway, a
        # dropped connection — is retried, because failing pre-flight on a
        # transient blip would train people to ignore this check, which is
        # worse than not having it.
        last = None
        for attempt in range(ATTEMPTS):
            try:
                with urllib.request.urlopen(req, timeout=30) as resp:
                    resp.read()
                last = None
                break
            except urllib.error.HTTPError as e:
                if e.code == 404:
                    absent.append(crate)
                    last = None
                    break
                if e.code not in RETRYABLE:
                    sys.exit(f"::error::crates.io returned {e.code} for {crate}; cannot verify")
                last = f"HTTP {e.code}"
            except urllib.error.URLError as e:
                last = str(e.reason)
            if attempt + 1 < ATTEMPTS:
                time.sleep(BACKOFF_SECONDS * (2**attempt))
        if last is not None:
            sys.exit(
                f"::error::crates.io unreachable for {crate} after {ATTEMPTS} attempts "
                f"({last}); cannot verify"
            )
    return absent


def main() -> int:
    check_registry = "--check-registry" in sys.argv[1:]
    publishable = publishable_crates()

    if not publishes_whole_workspace():
        print(f"::error::{WORKFLOW} must publish with `cargo publish --workspace`")
        print("and no hand-maintained CRATES=( ... ) list: cargo then publishes every")
        print("publishable crate, in dependency order. A list drifts (v0.14.0, v0.16.0).")
        return 1
    print(f"✓ {WORKFLOW} publishes the whole workspace ({len(publishable)} publishable crates)")

    if check_registry:
        absent = unpublished(publishable)
        if absent:
            print("::error::Publishable crate(s) have never been published to crates.io:")
            for c in absent:
                print(f"  - {c}")
            print()
            print("Trusted publishing cannot create a crate. Publish each ONCE by hand:")
            print("  cargo login <token from https://crates.io/settings/tokens>")
            for c in absent:
                print(f"  cargo publish -p {c}")
            print("then configure trusted publishing at")
            for c in absent:
                print(f"  https://crates.io/crates/{c}/settings")
            print()
            print("Doing this BEFORE the release is the whole point: left until the")
            print("release runs, the crates.io job fails part-way through and every")
            print("dependent crate cascades behind it.")
            return 1
        print(f"✓ all {len(publishable)} publishable crates exist on crates.io")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
