"""rledger's DELIBERATE semantic differences from beancount 3.2.3, declared
as data for pta-standards' semantic differential (`ptadiff.semantic`).

Loaded by `scripts/compat-semantic-parity.py`, and by ptadiff itself with
`python -m ptadiff run --semantic ... --hooks scripts/semantic_parity_hooks.py`.

Two kinds of declaration (see `ptadiff.pipeline.load_hooks`):

* `normalize_impl_snapshot` / `normalize_oracle_snapshot`: a REPRESENTATION
  difference, where both sides mean the same and say it differently. The
  snapshot is rewritten so the difference is not seen at all.
* `DEVIATIONS`: a SEMANTIC difference rledger makes on purpose, each with
  the section of `docs/reference/compatibility.md` that documents it. A
  ledger whose first difference one of them explains is counted as that
  deviation, apart from the mismatches, so the metric measures only what
  is not decided. A predicate is narrow on purpose: it must not swallow a
  bug that happens to share a ledger with a deliberate difference.

Every entry here must name its documentation. A difference that has none
is not deliberate yet: it is a mismatch, and it stays in the metric.
"""

from __future__ import annotations

import re
from decimal import Decimal, InvalidOperation

from ptadiff.formats.beancount.semantic import MAIN
from ptadiff.semantic import Deviation

COMPAT = "docs/reference/compatibility.md"


# -- representation ------------------------------------------------------------


#: Known Difference 3 (Push/Pop Meta and Tag Validation): an unpopped
#: `pushtag` / `pushmeta` is reported by beancount at the end of the file
#: (`<load>:0`), by rledger on the push's own line.
UNPOPPED_PUSH = frozenset({"P0021", "P0023"})

#: A missing include (`E0001`), an include glob that matches nothing
#: (`E0005`) or cannot be expanded (`E0006`, #3238), and a document root that
#: does not exist (`E7006`): rledger reports each on the `include` or
#: `option "documents"` line that names it, beancount nowhere (`<load>:0`,
#: `File glob "..." does not match any files` for all three include cases,
#: or its file at line 0). Same finding, placed where beancount places it:
#: a documented difference of place only (compatibility.md L-10, #3234).
LOCATED_LOAD_ERRORS = frozenset({"E0001", "E0005", "E0006", "E7006"})

#: A plugin that cannot be found, loaded or run: rledger reports it on the
#: `plugin` line that declares it (#3624), beancount at `<load>:0`
#: (`Error importing ...`, `Error applying plugin ...`). Any error rledger
#: puts on a `plugin` line is one: a plugin's findings are located on the
#: entries they are about. Same finding, placed where beancount places it:
#: compatibility.md L-13.
_PLUGIN_LINE = re.compile(r"[ \t]*plugin[ \t]")


def _on_plugin_line(ledger, e: dict) -> bool:
    text = {MAIN: ledger.text, **ledger.files}.get(e["file"])
    if text is None or e["line"] <= 0:
        return False
    lines = text.split("\n")
    return e["line"] <= len(lines) and bool(_PLUGIN_LINE.match(lines[e["line"] - 1]))


#: Plugin Differences, `effective_date`: beancount's plugin links a moved
#: entry `edate-<yymmdd>-<three random letters>`, rledger's
#: `edate-<yymmdd>-<n>`, deterministic. The suffix is compared as one.
_EDATE_LINK = re.compile(r"^(edate-\d{6}-)\w+$")


def _edate_links(snap: dict) -> dict:
    entries = []
    for e in snap["entries"]:
        links = e.get("links")
        if links and any(_EDATE_LINK.match(x) for x in links):
            e = {**e, "links": [_EDATE_LINK.sub(r"\1*", x) for x in links]}
        entries.append(e)
    return {**snap, "entries": entries}


def normalize_oracle_snapshot(ledger, snap: dict) -> dict:
    """The `effective_date` link suffix (`_EDATE_LINK`)."""
    return _edate_links(snap)


def normalize_impl_snapshot(ledger, snap: dict) -> dict:
    """Two representation differences of rledger's errors:

    * Known Difference 1 (Multi-Currency Transactions): beancount gives an
      unbalanced transaction ONE error listing every residual, rledger one
      `E3001` per unbalanced currency, on the same line. Same finding, so
      the `E3001`s of one line count once.
    * Known Difference 3: an unpopped push is placed where beancount places
      it, nowhere (`UNPOPPED_PUSH`); so are a missing include and a missing
      document root (`LOCATED_LOAD_ERRORS`), and a plugin that cannot be
      found, loaded or run (`_on_plugin_line`).

    And the `effective_date` link suffix, as on the oracle's side."""
    seen: set[tuple[str, int]] = set()
    errors = []
    for e in snap["errors"]:
        if e["code"] == "E3001":
            where = (e["file"], e["line"])
            if where in seen:
                continue
            seen.add(where)
        if e["code"] in UNPOPPED_PUSH | LOCATED_LOAD_ERRORS or _on_plugin_line(ledger, e):
            e = {**e, "file": "", "line": 0}
        errors.append(e)
    return _edate_links({**snap, "errors": errors})


# -- deliberate semantics ---------------------------------------------------------


def _oracle_msgs(m) -> list[str]:
    return [e["msg"] for e in m.oracle["errors"]]


def _average_accounts(m) -> set[str]:
    out = {
        e["account"]
        for e in m.oracle["entries"]
        if e.get("type") == "open" and e.get("booking") == "AVERAGE"
    }
    if (m.oracle.get("options") or {}).get("booking_method") == "AVERAGE":
        out |= set(m.oracle["balances"]) | set(m.impl["balances"])
        for e in m.oracle["entries"]:
            if e.get("type") == "open" and not e.get("booking"):
                out.add(e["account"])
    return out


#: beancount's refusals of what it does not implement.
_AVERAGE_REFUSALS = ("AVERAGE method is not supported", "Cost merging is not supported")
#: The errors a refused reduction leaves behind in beancount: the sale's
#: other legs move no balance (a later assertion on them fails), its gains
#: account is never used, and the lots it would have reduced stay, in more
#: than one currency.
_AVERAGE_CASCADES = ("Balance failed for ", "Unused account ", "More than one currency in account ")


def _units_totals(lots) -> dict:
    out: dict = {}
    for lot in lots or ():
        units = lot.get("units") or {}
        try:
            n = Decimal(str(units.get("number")))
        except (InvalidOperation, TypeError):
            return {"?": lots}
        out[units.get("currency")] = out.get(units.get("currency"), Decimal(0)) + n
    return out


def _average(m) -> bool:
    """Known Difference 20: beancount implements neither AVERAGE booking nor
    cost merging (`{*}`). A reduction from an AVERAGE account fails there
    (`AVERAGE method is not supported`) and the refused entry's effects
    cascade; rledger books it at the pool's average cost and presents an
    AVERAGE account as its pools.

    Narrow on purpose (#3234), so a real bug on such a ledger is not counted
    as this deviation:

    * an error only beancount reports, in a ledger where beancount refused an
      AVERAGE or merge reduction, each of which is that refusal or one of
      the errors it leaves behind (`_AVERAGE_CASCADES`);
    * an AVERAGE account's lots, where the two tools hold the same units of
      each currency and differ only in how they are split into lots (pools
      against per-purchase lots)."""
    d = m.diff
    if d.field == "errors" and d.path == "impl-fewer":
        if not any(r in msg for msg in _oracle_msgs(m) for r in _AVERAGE_REFUSALS):
            return False
        return all(
            any(r in e["msg"] for r in _AVERAGE_REFUSALS)
            or e["msg"].startswith(_AVERAGE_CASCADES)
            for e in d.oracle or ()
        )
    if d.field == "balances" and d.path == "lots" and d.subject in _average_accounts(m):
        return _units_totals(d.oracle) == _units_totals(d.impl)
    return False


_RESIDUAL = re.compile(r"does not balance: \(([^)]*)\)")


def _tiny_total_price_residual(m) -> bool:
    """Known Difference 18: beancount divides an `@@` total into a per-unit
    price rounded to 28 digits and multiplies it back, leaving a residual
    like `-0.0000000000000000000000001 USD` on a total that does not divide
    evenly; rledger weighs the total as written. Explains a ledger whose
    first difference is an unbalanced-transaction error only beancount
    reports, every residual of which is below 1e-20, on a transaction with
    an `@@` price."""
    d = m.diff
    if d.field != "errors" or d.path != "impl-fewer":
        return False
    for e in d.oracle or ():
        match = _RESIDUAL.search(e["msg"])
        if not match:
            return False
        for part in match.group(1).split(","):
            number = part.strip().split(" ")[0]
            try:
                if abs(Decimal(number)) >= Decimal("1e-20"):
                    return False
            except InvalidOperation:
                return False
    text = m.text_of(d.file)
    lines = text.split("\n")[d.line - 1 : d.line + 12]
    return any("@@" in ln for ln in lines)


_TOTAL_COST = re.compile(r"\{\{|\{[^}]*#")


def _half_cent_tie(m) -> bool:
    """Known Difference 18, its cost half: a lot bought at a total or
    compound cost and sold whole is weighed at its exact total here, at
    beancount's rounded per-unit cost there, so an elided gain falling
    exactly on a half-cent rounds the other way (`3527.24` here, `3527.25`
    there). Explains a ledger holding a total or compound cost whose first
    difference is a booked posting's units, the two numbers one unit of
    their last decimal place apart."""
    d = m.diff
    if d.field != "entries" or d.path != "postings.units.number":
        return False
    try:
        a, b = Decimal(str(d.oracle)), Decimal(str(d.impl))
    except (InvalidOperation, TypeError):
        return False
    places = max(-a.as_tuple().exponent, -b.as_tuple().exponent, 0)
    if abs(a - b) != Decimal(1).scaleb(-places):
        return False
    return any(_TOTAL_COST.search(t) for t in (m.ledger.text, *m.ledger.files.values()))


def _cost_currency_categorize(m) -> bool:
    """Known Difference 17: a cost spec with no currency (`{}`) whose
    currency beancount's categorization cannot resolve fails there (`Failed
    to categorize posting`), and rledger books it with the currency it
    infers. Explains a ledger whose first difference is that error, which
    only beancount reports."""
    d = m.diff
    return (
        d.field == "errors"
        and d.path == "impl-fewer"
        and all("categorize" in e["msg"] for e in d.oracle or ())
    )


#: beancount's booking errors: what the order of a sale and its lots decides.
_BOOKING_ERRORS = (
    "Too many missing numbers",
    "No position matches",
    "Ambiguous",
    "ambiguous",
    "Not enough",
)

_TXN_DATE = re.compile(r"^(\d{4}-\d\d-\d\d)[ \t]+(?:[*!&#?%PSTCURM]|txn)(?=[ \t]|$)", re.M)


def _same_date_across_files(m) -> bool:
    """Known Difference 7 (Cross-File Booking Order): directives sharing a
    date keep include order in rledger, where beancount compares line
    numbers taken from different files; a sale and the purchase it sells
    from, or two lots a sale chooses between, then come in a different
    order. Explains a multi-file ledger whose first difference is in a
    booked posting's cost or units, a lot-level balance, or an error on a
    transaction holding a cost spec, when two files hold transactions of
    one date."""
    if not m.ledger.files:
        return False
    texts = {m.main: m.ledger.text, **m.ledger.files}
    dates: dict[str, set[str]] = {}
    for path, text in texts.items():
        for date in _TXN_DATE.findall(text):
            dates.setdefault(date, set()).add(path)
    if not any(len(files) > 1 for files in dates.values()):
        return False
    d = m.diff
    if d.field == "errors":
        # A booking error only (#3234): which lot a sale reduces, or whether
        # an elided amount can be solved, is what the order changes.
        if not all(
            any(k in e["msg"] for k in _BOOKING_ERRORS) for e in (d.oracle or d.impl or ())
        ):
            return False
        text = m.text_of(d.file)
        lines = text.split("\n")[max(d.line - 1, 0) : d.line + 12]
        body = []
        for n, line in enumerate(lines):
            if n and not line.startswith((" ", "\t")):
                break
            body.append(line)
        return d.line > 0 and any("{" in line for line in body)
    return (d.field == "entries" and d.path.startswith(("postings.cost", "postings.units"))) or (
        d.field == "balances" and d.path in ("lots", "units")
    )


_PLUGIN = re.compile(r'^plugin[ \t]+("[^"]*")(?:[ \t]+("[^"]*"))?', re.M)


def _included_file_plugins(m) -> bool:
    """Known Difference 21 (Plugins Declared in Included Files): beancount
    3.2.3 runs the plugins of the top-level file only and ignores a
    `plugin` an included file declares; rledger runs an included file's
    plugins too, each distinct plugin once, from the first file that
    declares it (`rustledger_loader::plugins_in_run_order`). Explains any
    difference in a ledger where an included file declares a plugin the
    main file does not: the two tools run different plugins over it.

    Broader than the others, and knowingly (#3234): which differences a
    plugin causes depends on the plugin, so no shape of difference can be
    told apart from a bug here. Making it narrow needs beancount's side run
    with the included plugins declared in the main file (the oracle's input
    rewritten, not its snapshot), which the hooks cannot do."""
    main = set(_PLUGIN.findall(m.ledger.text))
    return any(
        set(_PLUGIN.findall(text)) - main for text in m.ledger.files.values()
    )


def _weight_currency(p: dict) -> str | None:
    for part in ("cost", "price", "units"):
        v = p.get(part)
        if isinstance(v, dict) and v.get("currency"):
            return v["currency"]
    return None


def _grouped_by_weight_currency(postings: list) -> list:
    order: list = []
    groups: dict = {}
    for p in postings:
        c = _weight_currency(p)
        if c not in groups:
            order.append(c)
            groups[c] = []
        groups[c].append(p)
    return [p for c in order for p in groups[c]]


def _currency_group_order(m) -> bool:
    """Known Difference 22 (Posting Order in a Multi-Currency Transaction):
    beancount's booking regroups a transaction's postings by the currency
    they weigh in, groups in the order they first appear, while rledger keeps
    them as written. Same postings, same amounts. Explains a first
    difference that is only the order of a transaction's postings, when
    regrouping rledger's postings that way gives beancount's order exactly."""
    d = m.diff
    if d.path != "postings.order" or not isinstance(d.impl, list):
        return False
    return _grouped_by_weight_currency(d.impl) == d.oracle


def _currency_accounts_order(m) -> bool:
    """Plugin Differences, `currency_accounts`: rledger appends the
    neutralizing postings after the written ones, where beancount moves
    each currency group's postings together ahead of its neutralizer. Same
    postings, same amounts. Explains a ledger running that plugin whose
    first difference is only the order of a transaction's postings."""
    return m.diff.path == "postings.order" and any(
        "currency_accounts" in plugin for plugin, _ in _PLUGIN.findall(m.ledger.text)
    )


_CUSTOM_AMOUNT = re.compile(r"^\d{4}-\d\d-\d\d[ \t]+custom\b.*\d[ \t]+[A-Z][A-Z0-9'._-]*", re.M)


def _custom_display_precision(m) -> bool:
    """Known Difference 5 (BQL Display Precision): an amount in a `custom`
    directive does not inform rledger's display precision (a budget line's
    scale is a choice about the declaration; see
    `DisplayContext::from_directives`), where beancount's parser counts it.
    Explains a ledger with an amount in a `custom` directive whose first
    difference is the display precision."""
    return m.diff.field == "options" and m.diff.path == "display_precision" and any(
        _CUSTOM_AMOUNT.search(text) for text in (m.ledger.text, *m.ledger.files.values())
    )


#: A directive's own metadata line: `  key: value`, indented, the key as
#: beancount's lexer reads one.
_META_LINE = re.compile(r"^[ \t]+([a-z][a-zA-Z0-9_-]*):[ \t]*(.*?)[ \t]*$")
_DIRECTIVE = re.compile(r"^\d{4}-\d\d-\d\d[ \t]")
_LOCATION_KEYS = ("filename", "lineno")


def _meta_value(raw: str) -> str:
    """A written location value as beancount holds it: the text of a
    string, else the token (a number such as `999`)."""
    if raw.startswith('"'):
        end = raw.find('"', 1)
        return raw[1:end] if end > 0 else raw[1:]
    words = raw.split(";", 1)[0].split()
    return words[0] if words else ""


def _written_locations(texts: dict) -> list[tuple[str, int, str | None, str | None]]:
    """Every directive whose own metadata (before its first posting) writes
    `filename:` or `lineno:`: `(file, line, written filename, written
    lineno)`, a value None where it is not written."""
    out = []
    for path, text in texts.items():
        lines = text.split("\n")
        for n, line in enumerate(lines):
            if not _DIRECTIVE.match(line):
                continue
            written: dict[str, str] = {}
            for follow in lines[n + 1 :]:
                if not follow.strip() or follow[:1] not in (" ", "\t"):
                    break
                if follow.lstrip().startswith(";"):
                    continue
                meta = _META_LINE.match(follow)
                if not meta:
                    break  # a posting: the metadata after it is the posting's
                if meta.group(1) in _LOCATION_KEYS:
                    written.setdefault(meta.group(1), _meta_value(meta.group(2)))
            if written:
                out.append((path, n + 1, written.get("filename"), written.get("lineno")))
    return out


def _written_location(m) -> bool:
    """Validation and Loading L-11, Known Difference 23 (A Written
    `filename` or `lineno`): beancount takes an entry's location from its
    metadata, so a directive that writes `filename:` / `lineno:` is placed
    there, its errors included, while rledger always places it at its real
    position. The snapshots pair entries and errors by location, so every
    such directive is unpaired.

    Explains a ledger only when that relocation is the WHOLE difference.
    beancount's entries and errors at each written location (as the
    format's normalizers leave it: an unknown file is nowhere, an error is
    on its directive's first line) and rledger's at the real position of
    the directive that writes it are given one shared location per
    directive; an entry its side reports an error at that location in is
    left out, as `drop-errored-entries` does; and the two snapshots must
    then be identical. Any other difference, or a written location that
    lands on another directive, stays a mismatch."""
    texts = {m.main: m.ledger.text, **m.ledger.files}
    written = _written_locations(texts)
    if not written:
        return False
    import ptadiff
    from ptadiff.snapshot import canonicalize, first_diff

    fmt = ptadiff.get_format("beancount")

    def nowhere(f: str) -> bool:
        return not f or f.startswith("<") or (f != m.main and f not in m.ledger.files)

    def oracle_loc(path, line, wfile, wline, *, error):
        f = path if wfile is None else wfile
        try:
            n = line if wline is None else int(wline)
        except ValueError:
            n = 0
        if error and f in texts and n > 0:
            n = fmt.directive_lines(texts[f], n)[0]
        return ("", 0) if nowhere(f) or (error and not n) else (f, n)

    # (oracle's location -> shared, rledger's location -> shared), per kind.
    entries_to: tuple[dict, dict] = ({}, {})
    errors_to: tuple[dict, dict] = ({}, {})
    for path, line, wfile, wline in written:
        at = oracle_loc(path, line, wfile, wline, error=False)
        shared = f"<written {at[0]}:{at[1]}>"
        entries_to[0].setdefault(at, shared)
        errors_to[0].setdefault(oracle_loc(path, line, wfile, wline, error=True), shared)
        entries_to[1].setdefault((path, line), shared)
        errors_to[1].setdefault((path, line), shared)

    def relocate(snap, side):
        errors = []
        for e in snap["errors"]:
            shared = errors_to[side].get((e["file"], e["line"]))
            errors.append(e if shared is None else {**e, "file": shared, "line": 0})
        errored = {e["file"] for e in errors if e["line"] == 0}
        entries = []
        for e in snap["entries"]:
            shared = entries_to[side].get((e.get("file", ""), e.get("line", 0)))
            if shared is not None:
                if shared in errored:
                    continue
                e = {**e, "file": shared, "line": 0}
            entries.append(e)
        return canonicalize({**snap, "errors": errors, "entries": entries})

    return first_diff(relocate(m.oracle, 0), relocate(m.impl, 1)) is None


DEVIATIONS = [
    Deviation(
        "written-location",
        f"{COMPAT} #23 (A Written `filename` or `lineno`)",
        _written_location,
        "an entry placed at its real position, not at a written filename/lineno",
    ),
    Deviation(
        "custom-display-precision",
        f"{COMPAT} #5 (BQL Display Precision)",
        _custom_display_precision,
        "a custom directive's amounts do not inform display precision",
    ),
    Deviation(
        "included-file-plugins",
        f"{COMPAT} #21 (Plugins Declared in Included Files)",
        _included_file_plugins,
        "an included file's plugins run too, each once",
    ),
    Deviation(
        "currency-accounts-posting-order",
        f"{COMPAT} Plugin Differences (The `currency_accounts` Plugin)",
        _currency_accounts_order,
        "neutralizing postings appended after the written ones",
    ),
    Deviation(
        "currency-group-posting-order",
        f"{COMPAT} #22 (Posting Order in a Multi-Currency Transaction)",
        _currency_group_order,
        "postings kept as written, not regrouped by weight currency",
    ),
    Deviation(
        "average-booking",
        f"{COMPAT} #20 (AVERAGE Booking and Cost Merging); ADR 0007",
        _average,
        "AVERAGE booking and {*} merging, which beancount does not implement",
    ),
    Deviation(
        "total-price-residual",
        f"{COMPAT} #18 (Total Prices and Total Costs That Do Not Divide Evenly)",
        _tiny_total_price_residual,
        "an @@ total weighed as written, not as a rounded per-unit price",
    ),
    Deviation(
        "total-cost-half-cent",
        f"{COMPAT} #18 (Total Prices and Total Costs That Do Not Divide Evenly)",
        _half_cent_tie,
        "an elided gain on a half-cent tie, from a lot's exact total",
    ),
    Deviation(
        "cost-currency-categorize",
        f"{COMPAT} #17 (Cost Currencies Beancount Refuses to Categorize)",
        _cost_currency_categorize,
        "a {} cost's currency inferred where beancount cannot categorize it",
    ),
    Deviation(
        "cross-file-booking-order",
        f"{COMPAT} #7 (Cross-File Booking Order)",
        _same_date_across_files,
        "same-date directives across files kept in include order",
    ),
]
