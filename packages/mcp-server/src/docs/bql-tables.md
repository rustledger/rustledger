# BQL Tables

A query with no `FROM` reads the postings table. `FROM #name` reads one of the
system tables instead.

## Postings (default)

One row per posting of every transaction. Common columns:

| Column | Type | Description |
|--------|------|-------------|
| date | date | Transaction date |
| flag | string | Transaction flag (\* or !) |
| payee | string | Transaction payee |
| narration | string | Transaction narration |
| account | string | Posting account |
| position | position | Posting amount with cost |
| balance | inventory | Running balance |
| tags | set | Transaction tags |
| links | set | Transaction links |

`FROM #postings` reads the same rows.

## System Tables

| Table | Rows |
|-------|------|
| `#entries` | Every directive |
| `#transactions` | Every transaction |
| `#accounts` | Every account, with its `open` and `close` directives |
| `#balances` | `balance` assertions: `date`, `account`, `amount`, `tolerance`, `discrepancy` |
| `#commodities` | `commodity` directives |
| `#documents` | `document` directives |
| `#events` | `event` directives |
| `#notes` | `note` directives |
| `#prices` | `price` directives |

In the `rledger query` shell, `.describe <table>` lists a table's columns.

For account balances, use the `BALANCES` statement or
`SELECT account, sum(position) GROUP BY account`.
