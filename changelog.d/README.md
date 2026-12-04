# Changelog fragments

Changelog entries that have not been folded into
[CHANGELOG.md](../CHANGELOG.md) yet. Every change adds one file here instead
of editing `CHANGELOG.md`, so two PRs never touch the same file and never
conflict over the changelog.

## Adding an entry

Create `changelog.d/<section-key>/<slug>.md`:

| Section key | `CHANGELOG.md` section |
|-------------|------------------------|
| `breaking` | Breaking |
| `added` | Added |
| `fixed` | Fixed |
| `performance` | Performance |
| `plugins` | Plugins |
| `importing` | Importing & Ingestion |
| `ledger-tools` | Ledger Tools |
| `testing` | Testing & Engineering Quality |
| `formal-verification` | Formal Verification |

`<slug>` is anything unique: the issue or PR number, the branch name, or a
short phrase. It may hold letters, digits, `.`, `_` and `-`.

The file holds exactly the bullet as it will appear in `CHANGELOG.md`: one
top-level `- **Bold summary**: prose…` bullet. Continuation lines and
sub-bullets are indented:

```markdown
- **`rledger check` reports X as beancount does**: it reported Y (#1234).
  - A detail worth its own line.
```

Check it with:

```bash
nix shell nixpkgs#python3 -c python3 -I scripts/changelog.py check
```

CI runs the same check, and fails a PR that edits `CHANGELOG.md` directly. A
deliberate direct edit, such as correcting an entry already in
`CHANGELOG.md`, needs the `changelog-direct` label on the PR.

## Release notes

Your fragment is also your change's entry in the release notes: the release PR
renders the pending fragments with `scripts/changelog.py notes` (Breaking
first, then Added, Fixed, Performance and the rest) before assembling them, and
that text is the GitHub release's body. A Breaking fragment should say what a
user has to change.

## Assembling

The maintainer folds the fragments into `CHANGELOG.md` in the release PR (see
[RELEASING.md](../RELEASING.md)), and may do so by hand between releases:

```bash
nix shell nixpkgs#python3 -c python3 -I scripts/changelog.py assemble --dry-run
nix shell nixpkgs#python3 -c python3 -I scripts/changelog.py assemble
```

`assemble` puts each fragment at the top of its section, newest first by the
date of the commit that added it (uncommitted fragments first, ties by file
name), and deletes the fragments it used.
