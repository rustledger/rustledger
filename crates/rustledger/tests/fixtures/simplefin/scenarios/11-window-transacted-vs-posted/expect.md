Request start-date 2026-11-01 filters on transacted_at (bridge-issues #19), yet
this transaction has transacted_at 2026-10-31 and posted 2026-11-03: Bridge filtering is
day-precision and inconsistent. The feed window used for gap detection must be derived
from returned POSTED dates, not trusted from the request parameters. (`x-request` here is a
fixture annotation, not a Bridge field.)
