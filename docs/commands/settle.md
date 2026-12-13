---
title: rledger settle
description: Link the entries a bank statement settles (experimental)
---

# rledger settle

::: warning Experimental
`rledger settle` is a prototype of the statement settlement designed in
[#3399](https://github.com/rustledger/rustledger/issues/3399). Its flags
and its output may change in any release.
:::

Settle ledger periods against bank statements. `settle` runs the same check
as [`rledger verify`](verify.md). For each statement that **would settle**, it
adds the statement's link to every entry the statement settles. After that,
`verify`, Fava and Beancount all see those entries as settled.

`settle` is safe by default. Without `--write` it only prints the change, as
a unified diff per file.

## Usage

```bash
rledger settle <FILE> [--account ACCOUNT] [--statement FILE]
               [--date-tolerance DAYS] [--prune-feed-links] [--write]
```

| Option | Meaning |
|--------|---------|
| `--account ACCOUNT` | Settle only this account's statements |
| `--statement FILE` | Settle only the statement this statement-record file stands for, reading its lines from it. It is matched to the document by path, else by period (add `--account` when several statements share the period) |
| `--date-tolerance DAYS` | How many days a statement line's date may be from its entry's (default 3) |
| `--prune-feed-links` | Also remove the feed links (`^simplefin-…`) from the entries the statements settle (see below) |
| `--write` | Add the links. Without it, `settle` prints the diff and writes nothing |

See [`rledger verify`](verify.md) for how statements are written in the
ledger, the statement file, and what is checked.

## What it changes

Settling is all or nothing for each statement. Only a statement that would
settle is linked. That means every line matched exactly one entry, nothing is
extra or ambiguous, and the closing balance holds.

- For a statement with lines, the matched entries get its link.
- For a balance-only statement, the period's entries on its account get it.
- A statement in several commodities (currencies or securities) settles only
  when every commodity passes. An entry with postings in several of them
  gets the link once.

Entries that already carry the link are left alone, so running `settle`
again changes nothing.

A statement that would not settle is reported exactly as `verify` reports
it, and none of its entries is touched.

A statement that would settle but has an entry `settle` cannot edit (one a
plugin made or changed) is not linked either. The report names it and the
entry (`file:line` when there is one, else its date and description), and
`settle` exits with code 1. The other statements are linked as usual.

The link is added to the end of the transaction's header line. It goes after
the narration and any tags and links, and before an inline `;` comment:

```diff
-2026-11-14 * "Grocer" "" ^simplefin-card/TRN-0001  ; weekly shop
+2026-11-14 * "Grocer" "" ^simplefin-card/TRN-0001 ^stmt-card-2026-11  ; weekly shop
```

All other bytes stay exactly as they were, in every file. That includes line
endings (CRLF too), comments, spacing and the order of entries. `settle` edits
an included file only when one of its entries needs a link.

`--write` changes every file or none, the way `rledger split` and `merge`
do:

- If git can restore every file it will change (the bytes of each are
  exactly its version in `HEAD`, which is also its version in the index,
  and no index flag such as `skip-worktree` or `assume-unchanged` is set),
  it writes no backup and says how to undo instead, a command that works
  from any directory:
  `originals are in git (HEAD <sha>); undo with: git -C <repository> checkout -- <files>`.
  To decide, `--write` runs only read-only git plumbing (`rev-parse`,
  `ls-files`, `cat-file`) with `core.fsmonitor` off, never `git status`,
  so no program named in the repository's configuration (an fsmonitor
  hook, a clean filter) runs.
  Otherwise (a file is untracked, modified, staged or flagged, there is no
  git repository, or git cannot run) it copies each file it will change into a backup
  directory, `.rledger-backup/<time>-settle/` next to the ledger, and says
  where. The `.rledger-backup/` folder ignores itself in git (it holds a
  `.gitignore` with `*`, written whenever it is missing; an existing one is
  kept), so backups never show up as untracked files.
- It writes each new file to a temporary file next to the original, with
  the original's permissions.
- It checks that no file changed on disk since `settle` loaded it (by
  content hash). If one did, it writes nothing and says which file.
- It renames all the new files into place.
- It loads the ledger again and checks the result. Each statement whose
  entries it edited must still settle and report all its entries linked,
  the feed links `--prune-feed-links` removed must be gone, and the ledger
  must have no error it did not have before.

If any step fails, including a rename part way through or that last check,
every file is put back exactly as it was, and `settle` exits with code 2.
A statement chain that is broken around a statement (a gap, or an opening
balance that does not match) does not stop that statement from settling;
the break is still reported.

`settle` never writes a statement's `document` or its closing `balance`
assertion. If one is missing, the report shows what to add:

```text
  ^stmt-savings-2026-11  2026-11-01..2026-11-30  statements/savings-2026-11.json  balance only  would NOT settle
    balance: 5508.68 USD holds
    issue: no closing `balance` assertion on 2026-12-01 with `rledger-statement: "stmt-savings-2026-11"`
    to add:
      2026-12-01 balance Assets:Bank:Savings  5508.68 USD
        rledger-statement: "stmt-savings-2026-11"
```

## Removing feed links (`--prune-feed-links`)

Feed entries keep their feed links (`^simplefin-…`) after they are settled,
so a later import still recognizes them. If you do not want them once a
statement settles the entry, `--prune-feed-links` removes them, in the same
run and with the same dry run, diff and `--write` as the statement links:

```diff
-2026-11-17 * "Example Corp" "Payroll" ^simplefin-checking/TRN-cda016d0
+2026-11-17 * "Example Corp" "Payroll" ^stmt-checking-2026-11
```

- Only entries of statements that settle lose their feed links.
- A feed link does not say which account it belongs to, so an entry loses
  its feed links only when it is settled for every feed account it posts to
  (every account whose `open` has `simplefin-id:`). A transfer settled on
  one side only keeps both feed links until the other side settles too; the
  report says how many entries were held back.
- Only links on the header line are removed. A feed link on a tag-and-link
  continuation line stays, and is reported.
- Each link goes with the blank before it; every other byte is kept.

## Exit codes

| Code | Meaning |
|------|---------|
| 0 | Everything in scope verifies: each statement is settled or would settle, and the chain is unbroken |
| 1 | Something in scope does not verify, or there is no statement to settle |
| 2 | `settle` could not run, or `--write` was refused or failed. Causes: a missing or unloadable ledger, an unknown `--account`, an unusable `--statement`, a file changed since it was loaded, a failed write, or a failed check after writing |

## Example

```text
$ rledger settle ledger.beancount --account Assets:Bank:Checking
rledger settle (experimental, dry run): date tolerance 3 days

Assets:Bank:Checking  ok
  entries: 2 settled, 3 provisional, 0 unaccounted (1 before the first statement)
  ^stmt-checking-2026-10  2026-10-01..2026-10-31  statements/checking-2026-10.json  2 lines  would settle (2 entries already linked)
    matched: 2
    balance: 4000.00 USD holds
    account id: ACT-6cc0eaf2-661c-4549-92f7-2731e2b316e1 agrees with `simplefin-id:`
  ^stmt-checking-2026-11  2026-11-01..2026-11-30  statements/checking-2026-11.json  3 lines  would settle
    matched: 3
    balance: 7028.86 USD holds
    account id: ACT-6cc0eaf2-661c-4549-92f7-2731e2b316e1 agrees with `simplefin-id:`

2 of 2 statement(s) would settle; everything verifies.

^stmt-checking-2026-11: link 3 entries

--- ledger.beancount
+++ ledger.beancount
@@ -379,3 +379,3 @@
 
-2026-11-17 * "Example Corp" "Payroll" ^simplefin-checking/TRN-cda016d0-5952-4c5a-872f-7e358cefe350
+2026-11-17 * "Example Corp" "Payroll" ^simplefin-checking/TRN-cda016d0-5952-4c5a-872f-7e358cefe350 ^stmt-checking-2026-11
   rledger-transacted: 2026-11-16
…

Dry run: nothing written. Run with --write to add these links.
```
