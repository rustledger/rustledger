---
title: Code signing policy
description: How rustledger's Windows release binaries are built and Authenticode-signed, who approves a signing, and what the programs send over the network
---

# Code signing policy

Free code signing provided by [SignPath.io](https://about.signpath.io/), certificate by [SignPath Foundation](https://signpath.org/).

The Windows executables in rustledger's GitHub Releases (`rledger.exe`,
`rledger-lsp.exe` and `ag-rledger.exe`, in the `x86_64-pc-windows-msvc` and
`aarch64-pc-windows-msvc` zips) are Authenticode-signed with a certificate
issued to the SignPath Foundation. The signature lets Windows, including Smart
App Control, see who published a binary and that it has not been changed
since. Signing is being introduced
([#3355](https://github.com/rustledger/rustledger/issues/3355)): releases
published before the first signed one carry unsigned binaries.

## What is signed

Only binaries built from this repository's own source code, by its release
workflow. Nothing built elsewhere, and no third-party program, is signed with
this certificate. Nightly builds
(rustledger/rustledger-nightly) and dry runs of the release workflow are not
signed.

## How a release is built

- Every release binary is built by GitHub Actions on GitHub-hosted runners,
  by [`release-build.yml`](https://github.com/rustledger/rustledger/blob/main/.github/workflows/release-build.yml),
  from the public source of [rustledger/rustledger](https://github.com/rustledger/rustledger)
  at the release's tag. No binary is built or signed on a personal machine.
- The Windows jobs upload the freshly built executables to SignPath, which
  verifies through GitHub that they came from that workflow run of this
  repository, and returns them signed. They are zipped, checksummed and
  attested only after signing, so the published checksums and attestations
  describe the signed files. What SignPath may sign is pinned in
  [`.github/signpath/artifact-configuration.xml`](https://github.com/rustledger/rustledger/blob/main/.github/signpath/artifact-configuration.xml):
  each executable must carry the product name `rustledger` and its version in
  its Windows version information (Properties, Details).
- Every release asset, and every binary inside the archives, has a signed
  [build provenance attestation](https://docs.github.com/en/actions/security-guides/using-artifact-attestations-to-establish-provenance-for-builds)
  linking it to the workflow run and commit that built it. Check one with
  `gh attestation verify rledger.exe --repo rustledger/rustledger`; see
  [Verify a download](../getting-started/installation.md#verify-a-download).

## Team roles

| Role | Members | What the role does |
|------|---------|--------------------|
| Committers | [robcohen](https://github.com/robcohen) | May change the source code directly |
| Reviewers | [robcohen](https://github.com/robcohen) | Review every change from anyone who is not a committer (every pull request) before it is merged |
| Approvers | [robcohen](https://github.com/robcohen) | Approve each signing request in SignPath; every release is approved by hand |

All members use multi-factor authentication for both GitHub and SignPath.

## Privacy

This program will not transfer any information to other networked systems
unless specifically requested by the user or the person installing or
operating it.

rustledger collects nothing: no analytics, no telemetry, no accounts, no data
sent to the project. `rledger` runs on your machine and reads only the files
it is given. It uses the network in two cases, both started by you:

- `rledger price` fetches commodity prices from the online sources named in
  your commodities' `price:` metadata. It sends commodity symbols (such as
  `AAPL`), never ledger contents, to the price sources you configured, under
  those services' own privacy policies.
- The first time a ledger loads a Python plugin, a build with the plugin
  runtime downloads a sandboxed CPython-WASI runtime from GitHub
  (checksum-verified) and caches it. This is a plain file download, under
  [GitHub's privacy statement](https://docs.github.com/en/site-policy/privacy-policies/github-general-privacy-statement).
  The release binaries are built without the Python plugin runtime, so they
  never make this download.

`ag-rledger` offers the same `price` command, with the same behavior.
`rledger-lsp` makes no network connections.
