Pending only appears when requested with `pending=1`. Snapshot 1: two pending
(`posted: 0`), skipped by default; with `--include-pending` kept flagged `!` dated from
`transacted_at`. Snapshot 2: the fuel charge posts under a NEW id (no pending->posted link
in SimpleFIN) -> fuzzy-linked/flagged, not duplicated. The $1 hotel hold never posts ->
reported as extra by verify once a statement covers it.
