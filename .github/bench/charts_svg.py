"""The benchmark charts as plain SVG, in a light and a dark variant.

Used by `render_charts.py`; no dependencies beyond the standard library.
Every chart is drawn twice from the same layout, once per `THEMES` entry,
so the two variants differ only in color.

Visual language (shared by every chart):

- The title states the result (computed by `render_charts.py` from the
  data); the descriptive line below it says what was measured.
- One series is highlighted: rustledger in the accent hue, every other tool
  in one neutral gray. The row labels carry identity; color only says
  "this is us". Text always wears the text inks, never a series color.
- Times are dots on one shared log axis, never bars: a bar's length means
  nothing on a log axis, which has no zero. On the command chart a tool
  with a load cache is a dumbbell, a hollow dot for its cold (first) run
  joined by a thin line to a solid dot for its warm (cache hit) run; a tool
  without one is a single hollow dot. Dots are 10 px across.
- Values are labeled next to their dot (the smaller one to its left, the
  larger to its right, with the multiplier after it), never in a far column.
- Gridlines are solid hairlines one step off the surface; one axis only.
- Each image ends with one footer line: build, runner, date, versions.

The palette was checked with the dataviz skill's `validate_palette.js`
against both surfaces (see docs/reference/performance.md, "Charts"):
accent vs gray as a categorical pair.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from xml.sax.saxutils import escape

FONT = ("-apple-system, BlinkMacSystemFont, 'Segoe UI', Helvetica, Arial, "
        "'Liberation Sans', 'Noto Sans', sans-serif")

THEMES = {
    "light": {
        "surface": "#ffffff",
        "ink": "#1f2328",       # primary text
        "ink2": "#59636e",      # secondary text: axis ticks, notes, footer
        "grid": "#eaeef2",      # gridline hairline
        "axis": "#d1d9e0",      # leader lines, booking connectors
        "accent": "#d9480f",    # rustledger
        "neutral": "#6b6b6b",   # every other tool
    },
    "dark": {
        "surface": "#0d1117",
        "ink": "#e6edf3",
        "ink2": "#9198a1",
        "grid": "#21262d",
        "axis": "#3d444d",
        "accent": "#ec6a2c",
        "neutral": "#9e9e9e",
    },
}

WIDTH = 960
PAD = 24
DOT_R = 5         # dot radius: 10 px across
RING = 2          # hollow dot stroke; the surface ring around a solid dot is half that
LABEL_GAP = 5     # dot edge -> its label
TITLE_PX = 17
TITLE_MIN_PX = 14
SUB_PX = 12.5
TEXT_PX = 12
SMALL_PX = 11
FOOT_PX = 10.5

# Helvetica / Arial advance widths (1/1000 em) for printable ASCII, used to
# lay text out without a font engine. Other characters fall back to 600.
_W = [278, 278, 355, 556, 556, 889, 667, 191, 333, 333, 389, 584, 278, 333, 278, 278,
      556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 278, 278, 584, 584, 584, 556,
      1015, 667, 667, 722, 722, 667, 611, 778, 722, 278, 500, 667, 556, 833, 722, 778,
      667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611, 278, 278, 278, 469, 556,
      333, 556, 556, 500, 556, 556, 278, 556, 556, 222, 222, 500, 222, 833, 556, 556,
      556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500, 334, 260, 334, 584]
_EXTRA = {"·": 278, "×": 584, "–": 556, "—": 1000, "µ": 556, "→": 1000, "…": 1000}
# Segoe UI and Noto Sans run a few percent wider than Helvetica.
_SLACK = 1.08


def text_width(s: str, px: float, bold: bool = False) -> float:
    units = sum(_W[ord(c) - 32] if 32 <= ord(c) < 127 else _EXTRA.get(c, 600) for c in s)
    return units / 1000 * px * _SLACK * (1.06 if bold else 1.0)


# --------------------------------------------------------------------------
# Formatting
# --------------------------------------------------------------------------


def fmt_ms(ms: float) -> str:
    """142 ms, 1.4 s, 58 s, 3.2 min: two significant figures, plain units."""
    if ms < 1:
        return f"{ms:.1f} ms"
    if ms < 1000:
        return f"{ms:.0f} ms"
    s = ms / 1000
    if s < 10:
        return f"{s:.1f} s"
    if s < 120:
        return f"{s:.0f} s"
    return f"{s / 60:.1f} min"


def fmt_ratio(r: float) -> str:
    if r >= 10:
        return f"×{r:.0f}"
    if r >= 1:
        return f"×{r:.1f}"
    return f"×{r:.2f}"


def tick_ms(ms: float) -> str:
    """An axis tick: 10 ms, 1 s, 1,000 s (seconds all the way up, so the
    decades stay round).

    >>> [tick_ms(v) for v in (20, 1000, 100000, 10000000)]
    ['20 ms', '1 s', '100 s', '10,000 s']
    """
    if ms < 1000:
        return f"{ms:g} ms"
    s = ms / 1000
    return f"{s:,.0f} s" if s == int(s) else f"{s:g} s"


def fmt_count(v: float) -> str:
    if v >= 1e6:
        return f"{v / 1e6:g}M"
    if v >= 1e3:
        return f"{v / 1e3:g}k"
    return f"{v:g}"


def fmt_bytes_mb(mb: float) -> str:
    return f"{mb / 1024:.1f} GB" if mb >= 1024 else f"{mb:.0f} MB"


# --------------------------------------------------------------------------
# SVG primitives
# --------------------------------------------------------------------------


class Svg:
    def __init__(self, width: float, height: float, theme: dict, title: str, desc: str):
        self.w, self.h, self.t = width, height, theme
        self.parts: list[str] = []
        self.title, self.desc = title, desc

    def add(self, s: str) -> None:
        self.parts.append(s)

    def text(self, x: float, y: float, s: str, px: float = TEXT_PX, ink: str = "ink",
             anchor: str = "start", bold: bool = False, tabular: bool = False) -> None:
        weight = ' font-weight="600"' if bold else ""
        num = ' style="font-variant-numeric: tabular-nums"' if tabular else ""
        self.add(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{px:g}" fill="{self.t[ink]}" '
                 f'text-anchor="{anchor}"{weight}{num}>{escape(s)}</text>')

    def line(self, x1: float, y1: float, x2: float, y2: float, color: str, width: float = 1) -> None:
        self.add(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
                 f'stroke="{self.t[color]}" stroke-width="{width}"/>')

    def dot(self, x: float, y: float, color: str, hollow: bool = False, tip: str = "") -> None:
        """A data dot centred on (x, y): solid with a surface ring (so it
        stays distinct where it overlaps another mark), or hollow, a ring
        in the series color with a transparent middle."""
        title = f"<title>{escape(tip)}</title>" if tip else ""
        c = self.t[color]
        if hollow:
            self.add(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{DOT_R - RING / 2:g}" fill="none" '
                     f'stroke="{c}" stroke-width="{RING}">{title}</circle>')
        else:
            self.add(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{DOT_R}" fill="{c}" '
                     f'stroke="{self.t["surface"]}" stroke-width="{RING / 2:g}">{title}</circle>')

    def render(self) -> str:
        head = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w:.0f}" height="{self.h:.0f}" '
                f'viewBox="0 0 {self.w:.0f} {self.h:.0f}" font-family="{escape(FONT, {chr(34): "&quot;"})}" '
                f'role="img" aria-labelledby="t d">'
                f'<title id="t">{escape(self.title)}</title><desc id="d">{escape(self.desc)}</desc>'
                f'<rect width="100%" height="100%" fill="{self.t["surface"]}"/>')
        return head + "".join(self.parts) + "</svg>\n"


def fit_line(parts: list[str], px: float, width: float) -> str:
    """Join `parts` with ' · ', dropping the lowest-priority ones (the last
    listed in `parts` order of importance is dropped first) until it fits."""
    keep = list(parts)
    while keep and text_width(" · ".join(keep), px) > width:
        keep.pop()
    return " · ".join(keep)


@dataclass
class LogScale:
    lo: float
    hi: float
    x0: float
    x1: float

    def __call__(self, v: float) -> float:
        v = min(max(v, self.lo), self.hi)
        return self.x0 + (math.log10(v) - math.log10(self.lo)) / (
            math.log10(self.hi) - math.log10(self.lo)) * (self.x1 - self.x0)

    def ticks(self, data: list[float] | None = None) -> list[float]:
        """The decades in the domain, or only those from the one at or
        below the smallest of `data` to the one at or above its largest
        (the domain also holds the labels' room, which needs no ticks);
        plus 2 and 5 of each where that leaves fewer than three.

        >>> LogScale(5, 2000, 0, 100).ticks()
        [10, 100, 1000]
        >>> LogScale(15, 400, 0, 100).ticks()
        [20, 50, 100, 200]
        >>> LogScale(1, 1e9, 0, 100).ticks([42, 900000])
        [10, 100, 1000, 10000, 100000, 1000000]
        """
        lo, hi = self.lo, self.hi
        vals = [v for v in data or [] if v and v > 0]
        if vals:
            lo = max(lo, 10 ** math.floor(math.log10(min(vals)) + 1e-9))
            hi = min(hi, 10 ** math.ceil(math.log10(max(vals)) - 1e-9))
        steps = (1,)
        while True:
            out, d = [], 10 ** math.floor(math.log10(lo))
            while d <= hi * 1.0001:
                out += [v for v in (d * s for s in steps) if lo * 0.9999 <= v <= hi * 1.0001]
                d *= 10
            if len(out) >= 3 or steps != (1,):
                return [round(v) if v >= 1 else v for v in out]
            steps = (1, 2, 5)


@dataclass
class Mark:
    """A dot's value and the room it needs on either side of its center,
    in px (its radius plus any label); `fit_scale` keeps both inside."""
    value: float
    left: float = DOT_R
    right: float = DOT_R


def fit_scale(marks: list[Mark], x0: float, width: float, max_px_per_decade: float = 240) -> LogScale:
    """The widest log scale over [x0, x0 + width] that keeps every dot and
    the labels beside it inside: the largest px-per-decade `k` for which
    some left edge `a` (log10 of the domain's low end) satisfies, for every
    mark, k * (log v - a) >= left and k * (log v - a) + right <= width.
    No value is ever clipped off the axis: the domain is fitted to the data.

    >>> sc = fit_scale([Mark(10, left=50), Mark(1000, right=50)], 0, 300)
    >>> round(sc(10)), round(sc(1000))
    (50, 250)
    """
    marks = [m for m in marks if m.value and m.value > 0]
    if not marks:
        return LogScale(10, 1000, x0, x0 + width)

    def bounds(k: float) -> tuple[float, float]:
        # `a` must be at least `lo` (right text fits) and at most `hi` (left text fits).
        lo = max(math.log10(m.value) - (width - m.right) / k for m in marks)
        hi = min(math.log10(m.value) - m.left / k for m in marks)
        return lo, hi

    def feasible(k: float) -> bool:
        lo, hi = bounds(k)
        return lo <= hi

    k = float(max_px_per_decade)
    if not feasible(k):
        k_lo, k_hi = 1e-3, k
        for _ in range(60):
            mid = (k_lo + k_hi) / 2
            k_lo, k_hi = (mid, k_hi) if feasible(mid) else (k_lo, mid)
        k = k_lo
    lo, hi = bounds(k)
    # Any slack (only when the cap on k binds) goes to both sides equally.
    a = (lo + hi) / 2
    return LogScale(10 ** a, 10 ** (a + width / k), x0, x0 + width)


def header(svg: Svg, title: str, subtitles: list[str]) -> float:
    """Title and subtitle lines; returns the y below them. A title too long
    for the width is set smaller (down to TITLE_MIN_PX), never cut."""
    px = TITLE_PX
    while px > TITLE_MIN_PX and text_width(title, px, bold=True) > svg.w - 2 * PAD:
        px -= 0.5
    y = PAD + TITLE_PX
    svg.text(PAD, y, title, px, bold=True)
    y += 6
    for s in subtitles:
        y += SUB_PX + 6
        svg.text(PAD, y, s, SUB_PX, ink="ink2")
    return y


def header_height(subtitles: int) -> float:
    return PAD + TITLE_PX + 6 + subtitles * (SUB_PX + 6)


def footer(svg: Svg, parts: list[str]) -> None:
    svg.text(PAD, svg.h - PAD + 4, fit_line(parts, FOOT_PX, svg.w - 2 * PAD), FOOT_PX, ink="ink2")


def time_axis(svg: Svg, sc: LogScale, top: float, bottom: float, data: list[float]) -> None:
    ticks = sc.ticks(data)
    for d in ticks:
        x = sc(d)
        svg.line(x, top, x, bottom, "grid")
    # Labels from the largest down, skipping any that would touch the one
    # to its right.
    left_edge = float("inf")
    for d in reversed(ticks):
        label, x = tick_ms(d), sc(d)
        half = text_width(label, SMALL_PX) / 2
        if x + half + 6 > left_edge:
            continue
        svg.text(x, bottom + 15, label, SMALL_PX, ink="ink2", anchor="middle", tabular=True)
        left_edge = x - half


def legend_item(svg: Svg, x: float, y: float, text: str, color: str = "neutral",
                hollow: bool = False, dot: bool = True) -> float:
    """A legend dot (or none) and its text on the line centred at y;
    returns the x after it."""
    if dot:
        svg.dot(x + DOT_R, y, color, hollow)
        x += 2 * DOT_R + 6
    svg.text(x, y + 4, text, SMALL_PX, ink="ink2")
    return x + text_width(text, SMALL_PX) + 22


# --------------------------------------------------------------------------
# Dot rows: one tool per row
# --------------------------------------------------------------------------


@dataclass
class Cell:
    """One tool's numbers in one panel."""
    cold: float | None = None   # ms; None when there is no number
    warm: float | None = None   # ms; only for a tool with a load cache
    cached: bool = False        # the tool has a load cache
    note: str = ""              # shown instead of a dot when there is no number
    ratio: float | None = None  # cold time relative to rustledger's


@dataclass
class Label:
    """A dot and its label: `text` in `ink`, then `extra` (the multiplier)
    in the secondary ink."""
    value: float
    text: str
    extra: str = ""
    ink: str = "ink"
    color: str = "neutral"
    hollow: bool = False
    tip: str = ""

    def width(self) -> float:
        w = text_width(self.text, SMALL_PX)
        return w + (6 + text_width(self.extra, SMALL_PX) if self.extra else 0)


TAIL_GAP = 14     # a row's last label -> its note
OVERLAP_NUDGE = 3.5  # vertical offset of each of two overlapping dots


def row_marks(dots: list[Label], tail: str = "") -> list[Mark]:
    """A row's dots by value, with the room their labels take: the smallest
    is labeled on its left, the largest (or a single dot) on its right,
    followed by `tail` (a note for a missing partner), so no label ever sits
    between two dots, however close they are."""
    dots = sorted(dots, key=lambda d: d.value)
    side = DOT_R + LABEL_GAP
    marks = [Mark(d.value) for d in dots]
    if len(dots) > 1:
        marks[0].left = side + dots[0].width()
    if dots:
        marks[-1].right = side + dots[-1].width() + (TAIL_GAP + text_width(tail, SMALL_PX) if tail else 0)
    return marks


def draw_row(svg: Svg, sc: LogScale, y: float, dots: list[Label], connector: str, width: float = 1.5,
             tail: str = "") -> None:
    """A row's dots on the center line y, the connector between the
    outermost two (stopping at their edges), and the labels laid out as
    `row_marks` reserves room for them."""
    dots = sorted(dots, key=lambda d: d.value)
    if not dots:
        return
    xs = [sc(d.value) for d in dots]
    if len(dots) > 1 and xs[-1] - xs[0] > 2 * DOT_R:
        svg.line(xs[0] + DOT_R, y, xs[-1] - DOT_R, y, connector, width)
    # Two dots closer than a dot's radius would hide one another (Beancount's
    # warm register run is a few percent under its cold one): nudge them
    # apart vertically, the x positions stay exact.
    dy = [0.0] * len(dots)
    if len(dots) == 2 and xs[1] - xs[0] < DOT_R + 1:
        dy = [-OVERLAP_NUDGE, OVERLAP_NUDGE]
    # Solid dots first, so a hollow ring drawn after stays visible on top.
    for d, x, off in sorted(zip(dots, xs, dy), key=lambda p: p[0].hollow):
        svg.dot(x, y + off, d.color, d.hollow, d.tip)
    side = DOT_R + LABEL_GAP
    if len(dots) > 1:
        d, x = dots[0], xs[0] - side
        if d.extra:  # the multiplier stays next to its value: `25 ms ×0.83 ●`
            svg.text(x, y + 4, d.extra, SMALL_PX, ink="ink2", anchor="end", tabular=True)
            x -= text_width(d.extra, SMALL_PX) + 6
        svg.text(x, y + 4, d.text, SMALL_PX, ink=d.ink, anchor="end", tabular=True)
    d, x = dots[-1], xs[-1] + side
    svg.text(x, y + 4, d.text, SMALL_PX, ink=d.ink, tabular=True)
    x += text_width(d.text, SMALL_PX)
    if d.extra:
        svg.text(x + 6, y + 4, d.extra, SMALL_PX, ink="ink2", tabular=True)
        x += 6 + text_width(d.extra, SMALL_PX)
    if tail:
        svg.text(x + TAIL_GAP, y + 4, tail, SMALL_PX, ink="ink2")


# --------------------------------------------------------------------------
# Chart 1: commands, three panels side by side
# --------------------------------------------------------------------------


@dataclass
class Row:
    key: str
    label: str
    cells: list[Cell]


def command_dots(cell: Cell, highlight: bool, tip: str = "") -> list[Label]:
    """A cell's dots: cold hollow (labeled with the multiplier), warm solid."""
    if cell.cold is None:
        return []
    color = "accent" if highlight else "neutral"
    ratio = fmt_ratio(cell.ratio) if cell.ratio is not None and not highlight else ""
    dots = [Label(cell.cold, fmt_ms(cell.cold), ratio, color=color, hollow=True,
                  tip=f"{tip}: cold (first run) {fmt_ms(cell.cold)}"
                  + (f", {ratio} rustledger's" if ratio else ""))]
    if cell.warm is not None:
        dots.append(Label(cell.warm, fmt_ms(cell.warm), ink="ink2", color=color,
                          tip=f"{tip}: warm (load cache hit) {fmt_ms(cell.warm)}"))
    return dots


def commands_chart(theme: str, panels: list[str], rows: list[Row], title: str, subtitle: str,
                   foot: list[str]) -> str:
    t = THEMES[theme]
    label_w = max(text_width(r.label, TEXT_PX, bold=r.key == "rustledger") for r in rows) + 18
    gutter = 28
    panel_w = (WIDTH - 2 * PAD - label_w - gutter * (len(panels) - 1)) / len(panels)
    row_h = 28
    # One scale for every panel: fitted to all of their dots and labels.
    marks = [m for r in rows for c in r.cells for m in row_marks(command_dots(c, r.key == "rustledger"))]
    shared = fit_scale(marks, 0, panel_w)

    top0 = header_height(1) + 46
    plot_top = top0 + 16
    plot_bottom = plot_top + row_h * len(rows)
    height = plot_bottom + 22 + 16 + FOOT_PX + PAD
    svg = Svg(WIDTH, height, t, title, subtitle)
    y = header(svg, title, [subtitle])

    # Legend: what the two dots and the multiplier mean.
    ly = y + 20
    x = legend_item(svg, PAD, ly, "cold: first run, no cache", hollow=True)
    x = legend_item(svg, x, ly, "warm: load cache hit")
    x = legend_item(svg, x, ly, "cold dot alone: the tool has no load cache", hollow=True)
    legend_item(svg, x, ly, "×  cold time relative to rustledger's", dot=False)

    for i, name in enumerate(panels):
        px0 = PAD + label_w + i * (panel_w + gutter)
        sc = LogScale(shared.lo, shared.hi, px0, px0 + panel_w)
        svg.text(px0, top0 + 8, name, TEXT_PX + 1, bold=True)
        time_axis(svg, sc, plot_top - 4, plot_bottom, [m.value for m in marks])
        for j, r in enumerate(rows):
            cy = plot_top + j * row_h + row_h / 2
            cell, hl = r.cells[i], r.key == "rustledger"
            if cell.cold is None:
                svg.text(px0 + 2, cy + 4, cell.note, SMALL_PX, ink="ink2")
                continue
            draw_row(svg, sc, cy, command_dots(cell, hl, f"{r.label}, {name}"),
                     "accent" if hl else "neutral")
    for j, r in enumerate(rows):
        cy = plot_top + j * row_h + row_h / 2
        svg.text(PAD, cy + 4, r.label, TEXT_PX, bold=r.key == "rustledger")
    footer(svg, foot)
    return svg.render()


# --------------------------------------------------------------------------
# Chart 2: booking methods, one group of rows per method, one row per tool
# --------------------------------------------------------------------------


@dataclass
class MethodRow:
    method: str
    cells: dict[str, Cell]  # tool key -> its cell (a missing key: not measured)


def method_dot(r: MethodRow, key: str, label: str) -> Label | None:
    """A tool's dot for one method (rustledger accent, the others neutral;
    all are first runs, so all solid), labeled with its time and, for the
    others, the multiplier."""
    cell = r.cells.get(key)
    if cell is None or cell.cold is None:
        return None
    ratio = fmt_ratio(cell.ratio) if cell.ratio is not None and key != "rustledger" else ""
    return Label(cell.cold, fmt_ms(cell.cold), ratio, color="accent" if key == "rustledger" else "neutral",
                 tip=f"{r.method}, {label}: {fmt_ms(cell.cold)}" + (f", {ratio} rustledger's" if ratio else ""))


def booking_chart(theme: str, tools: list[tuple[str, str]], rows: list[MethodRow], title: str,
                  subtitles: list[str], foot: list[str]) -> str:
    """Each method a group of rows, one per tool in `tools` order (key,
    label; rustledger first), so every dot sits on a row its tool's label
    names, however close two tools' times are. Each other tool's dot hangs
    on a thin connector from rustledger's time for the same method."""
    t = THEMES[theme]
    method_w = max(text_width(r.method, TEXT_PX, bold=True) for r in rows) + 20
    tool_w = max(text_width(label, TEXT_PX) for _, label in tools) + 16
    x0 = PAD + method_w + tool_w
    dots = [d for r in rows for key, label in tools if (d := method_dot(r, key, label))]
    marks = [m for d in dots for m in row_marks([d])]
    sc = fit_scale(marks, x0, WIDTH - PAD - x0)
    row_h, group_gap = 21, 11
    group_h = row_h * len(tools) + group_gap

    top = header_height(len(subtitles)) + 46
    plot_bottom = top + group_h * len(rows) - group_gap
    height = plot_bottom + 22 + 16 + FOOT_PX + PAD
    svg = Svg(WIDTH, height, t, title, " ".join(subtitles))
    y = header(svg, title, subtitles)

    ly = y + 20
    x = legend_item(svg, PAD, ly, "rustledger", "accent")
    x = legend_item(svg, x, ly, "other tools")
    legend_item(svg, x, ly, "×  the tool's time relative to rustledger's", dot=False)

    time_axis(svg, sc, top - 4, plot_bottom, [m.value for m in marks])
    for j, r in enumerate(rows):
        gy = top + j * group_h
        svg.text(PAD, gy + row_h / 2 + 4, r.method, TEXT_PX, bold=True)
        base = method_dot(r, "rustledger", "rustledger")
        for i, (key, label) in enumerate(tools):
            cy = gy + i * row_h + row_h / 2
            svg.text(PAD + method_w, cy + 4, label, TEXT_PX)
            d = method_dot(r, key, label)
            if d is None:
                # The note where the tool's connector would start: at rustledger's time.
                cell = r.cells.get(key)
                svg.text(sc(base.value) if base else x0 + 2, cy + 4,
                         cell.note if cell and cell.note else "not measured", SMALL_PX, ink="ink2")
                continue
            if base is not None and key != "rustledger" and abs(sc(d.value) - sc(base.value)) > 2 * DOT_R:
                toward = DOT_R if d.value < base.value else -DOT_R
                svg.line(sc(base.value), cy, sc(d.value) + toward, cy, "axis", 2)
            draw_row(svg, sc, cy, [d], "axis")
    footer(svg, foot)
    return svg.render()


# --------------------------------------------------------------------------
# Chart 3: scaling (throughput, memory), log-log lines
# --------------------------------------------------------------------------


@dataclass
class Series:
    key: str
    label: str
    points: list[tuple[float, float]]  # (transactions, value)


def scaling_chart(theme: str, series: list[Series], title: str, subtitles: list[str],
                  foot: list[str], fmt_value, y_label: str, fmt_tick=fmt_count) -> str:
    t = THEMES[theme]
    pts = [p for s in series for p in s.points]
    xs = sorted({p[0] for p in pts}) or [10000]
    ys = [p[1] for p in pts] or [1, 10]
    ylo = 10 ** math.floor(math.log10(min(ys)))
    yhi = 10 ** math.ceil(math.log10(max(ys)))
    if yhi <= ylo:
        yhi = ylo * 10

    end_label = {s.key: f"{s.label} {fmt_value(s.points[-1][1])}" for s in series if s.points}
    label_w = max((text_width(v, SMALL_PX, bold=True) for v in end_label.values()), default=80)
    axis_w = max(text_width(fmt_tick(v), SMALL_PX) for v in (ylo, yhi)) + 10
    top = PAD + TITLE_PX + 6 + len(subtitles) * (SUB_PX + 6) + 40
    plot_h = 300
    left = PAD + axis_w
    right = WIDTH - PAD - label_w - 30
    height = top + plot_h + 44 + 16 + FOOT_PX + PAD
    svg = Svg(WIDTH, height, t, title, " ".join(subtitles))
    # No legend: every line is named at its end, rustledger's in bold.
    header(svg, title, subtitles)
    xlo, xhi = xs[0] / 1.6, xs[-1] * 1.6

    def X(v: float) -> float:
        return left + (math.log10(v) - math.log10(xlo)) / (math.log10(xhi) - math.log10(xlo)) * (right - left)

    def Y(v: float) -> float:
        return top + plot_h - (math.log10(v) - math.log10(ylo)) / (math.log10(yhi) - math.log10(ylo)) * plot_h

    d = ylo
    while d <= yhi * 1.0001:
        svg.line(left, Y(d), right, Y(d), "grid")
        svg.text(left - 8, Y(d) + 4, fmt_tick(d), SMALL_PX, ink="ink2", anchor="end", tabular=True)
        d *= 10
    svg.line(left, top + plot_h, right, top + plot_h, "axis")
    for v in xs:
        svg.text(X(v), top + plot_h + 18, fmt_count(v).upper(), SMALL_PX, ink="ink2", anchor="middle")
    svg.text((left + right) / 2, top + plot_h + 36, "transactions in the journal", SMALL_PX,
             ink="ink2", anchor="middle")
    svg.text(left - axis_w + 2, top - 10, y_label, SMALL_PX, ink="ink2")

    # Gray first, so the accent line is drawn on top.
    ordered = sorted(series, key=lambda s: s.key == "rustledger")
    for s in ordered:
        color = t["accent" if s.key == "rustledger" else "neutral"]
        if len(s.points) > 1:
            path = " ".join(f"{'M' if i == 0 else 'L'}{X(x):.1f},{Y(y):.1f}" for i, (x, y) in enumerate(s.points))
            svg.add(f'<path d="{path}" fill="none" stroke="{color}" stroke-width="2" '
                    f'stroke-linejoin="round" stroke-linecap="round"/>')
        for x, y in s.points:
            svg.add(f'<circle cx="{X(x):.1f}" cy="{Y(y):.1f}" r="4" fill="{color}" stroke="{t["surface"]}" '
                    f'stroke-width="2"><title>{escape(s.label)}, {fmt_count(x).upper()}: '
                    f'{escape(fmt_value(y))}</title></circle>')

    # End labels: at each line's last point, pushed apart vertically where
    # they would overlap, with a leader line back to the point when moved.
    ends = sorted(((Y(s.points[-1][1]), X(s.points[-1][0]), s) for s in series if s.points), key=lambda e: e[0])
    placed: list[float] = []
    min_gap = SMALL_PX + 4
    for ty, _, _ in ends:
        placed.append(max(ty, placed[-1] + min_gap) if placed else ty)
    overflow = placed[-1] - (top + plot_h) if placed else 0
    if overflow > 0:
        placed = [p - overflow for p in placed]
        for i in range(len(placed) - 2, -1, -1):
            placed[i] = min(placed[i], placed[i + 1] - min_gap)
    lx = right + 18
    for (ty, px, s), ly in zip(ends, placed):
        if abs(ly - ty) > 2 or px < right - 1:
            svg.add(f'<polyline points="{px + 6:.1f},{ty:.1f} {lx - 10:.1f},{ty:.1f} {lx - 4:.1f},{ly:.1f}" '
                    f'fill="none" stroke="{t["axis"]}" stroke-width="1"/>')
        svg.text(lx, ly + 4, end_label[s.key], SMALL_PX, bold=s.key == "rustledger")
    footer(svg, foot)
    return svg.render()
