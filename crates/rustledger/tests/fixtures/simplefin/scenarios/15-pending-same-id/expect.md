The pending charge posts under the SAME id. Snapshot 1 with `--include-pending`:
imported `!`, dated 2026-12-06 (transacted_at), `rledger-pending: TRUE`. Snapshot 2: matched
by its id link and updated in place: date 2026-12-08, `!` -> `*`, the marker removed, no
second link, nothing duplicated. The card balance includes the pending charge, so neither
snapshot warns about the balance.
