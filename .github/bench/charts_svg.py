"""The benchmark charts as plain SVG, in a light and a dark variant.

Used by `render_charts.py`; no dependencies beyond the standard library.
Every chart is drawn twice from the same layout, once per `THEMES` entry,
so the two variants differ only in color.

Visual language (shared by every chart):

- One series is highlighted: rustledger in the accent hue, every other tool
  in one neutral gray. The row labels carry identity; color only says
  "this is us". Text always wears the text inks, never a series color.
- Bars are thin (`BAR` px), grow from one baseline, are square there and
  rounded 4 px at the data end. Where a bar has two parts (warm, then cold),
  the parts are separated by a 2 px surface gap, as are adjacent bars.
- Gridlines are solid hairlines one step off the surface; one axis only.
- Each image ends with one footer line: build, runner, date, versions.

The palette was checked with the dataviz skill's `validate_palette.js`
against both surfaces (see docs/reference/performance.md, "Charts"):
accent vs gray and accent tint vs gray tint as categorical pairs, and each
hue's solid -> tint as an ordinal pair.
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
        "axis": "#d1d9e0",      # baseline
        "accent": "#d9480f",    # rustledger, warm / solid
        "accent_tint": "#ee8048",  # rustledger, cold continuation
        "neutral": "#6b6b6b",   # every other tool, warm / solid
        "neutral_tint": "#a6a6a6",  # every other tool, cold continuation
    },
    "dark": {
        "surface": "#0d1117",
        "ink": "#e6edf3",
        "ink2": "#9198a1",
        "grid": "#21262d",
        "axis": "#3d444d",
        "accent": "#ec6a2c",
        "accent_tint": "#c05010",
        "neutral": "#9e9e9e",
        "neutral_tint": "#666666",
    },
}

WIDTH = 960
PAD = 24
BAR = 12          # bar thickness
RADIUS = 4        # data-end corner radius
GAP = 2           # surface gap between touching fills
TITLE_PX = 17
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
    if ms < 1000:
        return f"{ms:g} ms"
    if ms < 120000:
        return f"{ms / 1000:g} s"
    return f"{ms / 60000:g} min"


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
        self.add(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{px}" fill="{self.t[ink]}" '
                 f'text-anchor="{anchor}"{weight}{num}>{escape(s)}</text>')

    def line(self, x1: float, y1: float, x2: float, y2: float, color: str, width: float = 1) -> None:
        self.add(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
                 f'stroke="{self.t[color]}" stroke-width="{width}"/>')

    def bar(self, x0: float, x1: float, y: float, color: str, rounded: bool, tip: str = "") -> None:
        """A horizontal bar from x0 to x1, square at x0, rounded at x1 if `rounded`."""
        w = x1 - x0
        if w <= 0:
            return
        h, c = BAR, self.t[color]
        r = min(RADIUS, w, h / 2) if rounded else 0
        title = f"<title>{escape(tip)}</title>" if tip else ""
        if r:
            d = (f"M{x0:.1f},{y:.1f} H{x1 - r:.1f} A{r},{r} 0 0 1 {x1:.1f},{y + r:.1f} "
                 f"V{y + h - r:.1f} A{r},{r} 0 0 1 {x1 - r:.1f},{y + h:.1f} H{x0:.1f} Z")
            self.add(f'<path d="{d}" fill="{c}">{title}</path>')
        else:
            self.add(f'<rect x="{x0:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h}" fill="{c}">{title}</rect>')

    def swatch(self, x: float, y: float, color: str, w: float = 14) -> None:
        self.bar(x, x + w, y, color, True)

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

    def decades(self) -> list[float]:
        out, d = [], 10 ** math.floor(math.log10(self.lo))
        while d <= self.hi * 1.0001:
            if d >= self.lo * 0.9999:
                out.append(d)
            d *= 10
        return out


def header(svg: Svg, title: str, subtitles: list[str]) -> float:
    """Title and subtitle lines; returns the y below them."""
    y = PAD + TITLE_PX
    svg.text(PAD, y, title, TITLE_PX, bold=True)
    y += 6
    for s in subtitles:
        y += SUB_PX + 6
        svg.text(PAD, y, s, SUB_PX, ink="ink2")
    return y


def footer(svg: Svg, parts: list[str]) -> None:
    svg.text(PAD, svg.h - PAD + 4, fit_line(parts, FOOT_PX, svg.w - 2 * PAD), FOOT_PX, ink="ink2")


# --------------------------------------------------------------------------
# Bars: per-panel cells
# --------------------------------------------------------------------------


@dataclass
class Cell:
    """One tool's numbers in one panel."""
    cold: float | None = None   # ms; None when there is no number
    warm: float | None = None   # ms; only for a tool with a load cache
    cached: bool = False        # the tool has a load cache
    note: str = ""              # shown instead of a bar when there is no number
    ratio: float | None = None  # cold time relative to rustledger's

    def label(self) -> str:
        if self.cold is None:
            return ""
        if self.warm is not None:
            return f"{fmt_ms(self.cold)} · {fmt_ms(self.warm)} warm"
        return fmt_ms(self.cold)


NO_CACHE = "no cache"
LABEL_GAP = 6     # bar end -> its label


def _bar_extent(cell: Cell) -> tuple[float, float]:
    """Text width after the bar end (label, plus the 'no cache' note)."""
    w = text_width(cell.label(), SMALL_PX)
    if cell.cold is not None and not cell.cached:
        w += 6 + text_width(NO_CACHE, SMALL_PX - 1)
    return w, LABEL_GAP


def ratio_width(cells: list[Cell]) -> float:
    """The multiplier column: the widest multiplier, plus a gap before it."""
    return max((text_width(fmt_ratio(c.ratio), SMALL_PX) for c in cells if c.ratio), default=0) + 12


def _fit_plot_width(cells: list[Cell], lo: float, hi: float, avail: float) -> float:
    """The widest plot area for which every bar's label still ends before
    the multiplier column, on the shared scale."""
    best = avail
    ratio_w = ratio_width(cells)
    span = math.log10(hi) - math.log10(lo)
    for c in cells:
        if c.cold is None:
            continue
        frac = (math.log10(max(c.cold, lo)) - math.log10(lo)) / span
        text, gap = _bar_extent(c)
        room = avail - ratio_w - text - gap
        if frac > 0:
            best = min(best, room / frac)
    return max(best, 60)


def draw_bar_cell(svg: Svg, sc: LogScale, y: float, cell: Cell, highlight: bool, tip: str) -> None:
    solid, tint = ("accent", "accent_tint") if highlight else ("neutral", "neutral_tint")
    if cell.cold is None:
        svg.text(sc.x0 + 2, y + BAR - 2, cell.note, SMALL_PX, ink="ink2")
        return
    end = sc(cell.cold)
    if cell.warm is not None and cell.warm < cell.cold:
        mid = sc(cell.warm)
        if end - mid > GAP + 1:
            svg.bar(sc.x0, mid, y, solid, False, f"{tip}: warm {fmt_ms(cell.warm)}")
            svg.bar(mid + GAP, end, y, tint, True, f"{tip}: cold {fmt_ms(cell.cold)}")
        else:  # the two are one pixel apart: no room for a visible tint
            svg.bar(sc.x0, end, y, solid, True, f"{tip}: cold {fmt_ms(cell.cold)}, warm {fmt_ms(cell.warm)}")
    else:
        svg.bar(sc.x0, end, y, solid, True, f"{tip}: {fmt_ms(cell.cold)}")
    lx = end + LABEL_GAP
    svg.text(lx, y + BAR - 2, cell.label(), SMALL_PX)
    if not cell.cached:
        svg.text(lx + text_width(cell.label(), SMALL_PX) + 6, y + BAR - 2, NO_CACHE, SMALL_PX - 1, ink="ink2")


def time_axis(svg: Svg, sc: LogScale, top: float, bottom: float) -> None:
    for d in sc.decades():
        x = sc(d)
        svg.line(x, top, x, bottom, "grid")
    svg.line(sc.x0, top, sc.x0, bottom, "axis")
    # Labels from the largest down, skipping any that would touch the one
    # to its right (a narrow panel over four decades cannot fit them all).
    left_edge = float("inf")
    for d in reversed(sc.decades()):
        label, x = tick_ms(d), sc(d)
        half = text_width(label, SMALL_PX) / 2
        if x + half + 6 > left_edge:
            continue
        svg.text(x, bottom + 15, label, SMALL_PX, ink="ink2", anchor="middle", tabular=True)
        left_edge = x - half


def time_domain(values: list[float]) -> tuple[float, float]:
    vals = [v for v in values if v and v > 0]
    if not vals:
        return 10.0, 1000.0
    lo = 10 ** math.floor(math.log10(min(vals)))
    hi = max(vals) * 1.02
    if hi < lo * 10:
        hi = lo * 10
    return lo, hi


# --------------------------------------------------------------------------
# Chart 1: commands, three panels side by side
# --------------------------------------------------------------------------


@dataclass
class Row:
    key: str
    label: str
    cells: list[Cell]


def commands_chart(theme: str, panels: list[str], rows: list[Row], title: str, subtitle: str,
                   foot: list[str]) -> str:
    t = THEMES[theme]
    label_w = max(text_width(r.label, TEXT_PX, bold=r.key == "rustledger") for r in rows) + 18
    gutter = 20
    panel_w = (WIDTH - 2 * PAD - label_w - gutter * (len(panels) - 1)) / len(panels)
    row_h = 30
    all_cells = [c for r in rows for c in r.cells]
    lo, hi = time_domain([v for c in all_cells for v in (c.cold, c.warm) if v])
    plot_w = _fit_plot_width(all_cells, lo, hi, panel_w)

    top0 = PAD + TITLE_PX + 6 + (SUB_PX + 6) + 52
    plot_top = top0 + 20
    plot_bottom = plot_top + row_h * len(rows)
    height = plot_bottom + 22 + 16 + FOOT_PX + PAD
    svg = Svg(WIDTH, height, t, title, subtitle)
    y = header(svg, title, [subtitle])

    # Legend: what the two tints and the multiplier mean.
    ly = y + 12
    x = PAD
    svg.bar(x, x + 22, ly, "neutral", False)
    svg.bar(x + 22 + GAP, x + 40, ly, "neutral_tint", True)
    x += 48
    s = "warm (load cache hit), then cold (first run, no cache)"
    svg.text(x, ly + BAR - 2, s, SMALL_PX, ink="ink2")
    x += text_width(s, SMALL_PX) + 22
    svg.swatch(x, ly, "neutral", 18)
    x += 26
    s = "no load cache: one bar"
    svg.text(x, ly + BAR - 2, s, SMALL_PX, ink="ink2")
    x += text_width(s, SMALL_PX) + 22
    svg.text(x, ly + BAR - 2, "×  cold time relative to rustledger", SMALL_PX, ink="ink2")

    for i, name in enumerate(panels):
        px0 = PAD + label_w + i * (panel_w + gutter)
        sc = LogScale(lo, hi, px0, px0 + plot_w)
        svg.text(px0, top0 + 10, name, TEXT_PX + 1, bold=True)
        time_axis(svg, sc, plot_top - 6, plot_bottom)
        for j, r in enumerate(rows):
            ry = plot_top + j * row_h + (row_h - BAR) / 2 - 3
            cell = r.cells[i]
            draw_bar_cell(svg, sc, ry, cell, r.key == "rustledger", f"{r.label}, {name}")
            if cell.ratio is not None and r.key != "rustledger":
                svg.text(px0 + panel_w, ry + BAR - 2, fmt_ratio(cell.ratio), SMALL_PX,
                         ink="ink2", anchor="end", tabular=True)
    for j, r in enumerate(rows):
        ry = plot_top + j * row_h + (row_h - BAR) / 2 - 3
        svg.text(PAD, ry + BAR - 1, r.label, TEXT_PX, bold=r.key == "rustledger")
    footer(svg, foot)
    return svg.render()


# --------------------------------------------------------------------------
# Chart 2: booking methods, rustledger against Beancount 3
# --------------------------------------------------------------------------


@dataclass
class MethodRow:
    method: str
    rl: Cell
    bc: Cell


def booking_chart(theme: str, rows: list[MethodRow], title: str, subtitles: list[str],
                  foot: list[str], other_label: str = "Beancount 3") -> str:
    t = THEMES[theme]
    method_w = max(text_width(r.method, TEXT_PX, bold=True) for r in rows) + 18
    tool_w = max(text_width("rustledger", SMALL_PX), text_width(other_label, SMALL_PX)) + 14
    x0 = PAD + method_w + tool_w
    avail = WIDTH - PAD - x0
    cells = [c for r in rows for c in (r.rl, r.bc)]
    lo, hi = time_domain([c.cold for c in cells if c.cold])
    plot_w = min(_fit_plot_width(cells, lo, hi, avail), avail - ratio_width(cells) - 40)
    sc = LogScale(lo, hi, x0, x0 + plot_w)
    pair_h = 2 * BAR + GAP
    row_h = pair_h + 18

    top = PAD + TITLE_PX + 6 + len(subtitles) * (SUB_PX + 6) + 36
    plot_bottom = top + row_h * len(rows)
    height = plot_bottom + 22 + 16 + FOOT_PX + PAD
    svg = Svg(WIDTH, height, t, title, " ".join(subtitles))
    y = header(svg, title, subtitles)

    ly = y + 12
    x = PAD
    for color, name in (("accent", "rustledger"), ("neutral", other_label)):
        svg.swatch(x, ly, color, 18)
        svg.text(x + 24, ly + BAR - 2, name, SMALL_PX, ink="ink2")
        x += 24 + text_width(name, SMALL_PX) + 20
    svg.text(x, ly + BAR - 2, f"×  {other_label}'s time relative to rustledger's", SMALL_PX, ink="ink2")

    time_axis(svg, sc, top - 4, plot_bottom)
    for j, r in enumerate(rows):
        ry = top + j * row_h + (row_h - pair_h) / 2
        svg.text(PAD, ry + BAR + GAP / 2 + 4, r.method, TEXT_PX, bold=True)
        for k, (cell, name, hl) in enumerate(((r.rl, "rustledger", True), (r.bc, other_label, False))):
            by = ry + k * (BAR + GAP)
            svg.text(PAD + method_w, by + BAR - 2, name, SMALL_PX, ink="ink2")
            draw_bar_cell(svg, sc, by, cell, hl, f"{r.method}, {name}")
        if r.bc.ratio is not None:
            svg.text(WIDTH - PAD, ry + BAR + GAP / 2 + 4, fmt_ratio(r.bc.ratio), TEXT_PX,
                     ink="ink2", anchor="end", tabular=True)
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
    top = PAD + TITLE_PX + 6 + len(subtitles) * (SUB_PX + 6) + 62
    plot_h = 300
    left = PAD + axis_w
    right = WIDTH - PAD - label_w - 30
    height = top + plot_h + 44 + 16 + FOOT_PX + PAD
    svg = Svg(WIDTH, height, t, title, " ".join(subtitles))
    y = header(svg, title, subtitles)
    # Key: what the two line colors mean (each line is named at its end).
    ly, x = y + 12, left
    for color, name in (("accent", "rustledger"), ("neutral", "every other tool, named at its line's end")):
        svg.add(f'<line x1="{x:.1f}" y1="{ly + BAR / 2:.1f}" x2="{x + 18:.1f}" y2="{ly + BAR / 2:.1f}" '
                f'stroke="{t[color]}" stroke-width="2" stroke-linecap="round"/>')
        svg.text(x + 24, ly + BAR - 2, name, SMALL_PX, ink="ink2")
        x += 24 + text_width(name, SMALL_PX) + 20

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
