//! The text table `rledger query` prints: bean-query's layout, ported.
//!
//! A port of beanquery 0.2.0's `query_render.render_text` (with beancount
//! 3.2.3's `display_context` for the numbers), so `rledger query FILE QUERY`
//! prints what `bean-query FILE QUERY` prints, byte for byte. The
//! differential test `query_text_layout_parity` runs both on the same
//! ledgers and compares their stdout.
//!
//! # The rules
//!
//! A column is rendered by one renderer, chosen by its type: the static
//! type bean-query's compiler assigns it, which the query's typing knows
//! for most columns ([`QueryResult::column_type`]); where it does not, or
//! the values are not of that type, the variant of the column's first
//! non-NULL value. Rendering takes two passes, as bean-query's does:
//! every value is first fed to its column's renderer (`update`), which
//! accumulates what the column needs (digit counts, the precision of each
//! currency, the widest currency); then each renderer fixes its width
//! (`prepare`), and the rows are written (`format`).
//!
//! - **Strings and anything else** (`ObjectRenderer`): as they are,
//!   left-aligned. A column of type `object` (a metadata value: `meta()`,
//!   `entry_meta()`, `any_meta()`) shows every value so, as Python's `str()`
//!   does (`True` for a boolean, an amount's number as written), whatever
//!   its variant (#3622).
//! - **Integers** (`IntRenderer`): right-aligned.
//! - **Booleans**: `TRUE` / `FALSE`. **Dates**: `YYYY-MM-DD`.
//! - **Sets** (tags, links): sorted, joined by two spaces.
//! - **Numbers** (`DecimalRenderer`): each at its own scale, padded on the
//!   left so the decimal points line up and on the right to the column
//!   width.
//! - **Amounts** (`AmountRenderer`): each number is quantized to its
//!   currency's precision in the ledger, then the column formats every
//!   currency at the precision most common among ITS values, all aligned on
//!   the decimal point with one leading space reserved for a sign, followed
//!   by the currency padded to the widest one in the column. This is
//!   beancount's dot-aligned `DisplayContext` build.
//! - **Positions** (`PositionRenderer`): the units as an amount column, and
//!   the per-unit cost as a second, independent amount column inside
//!   `{...}`; a position without a cost is padded to the full width.
//! - **Inventories** (`InventoryRenderer`): one position renderer per units
//!   currency. When the column holds at most five positions per row in
//!   total (counting, per currency, the most a single row holds), rows are
//!   a table: currencies in alphabetical order, each in its own slot, an
//!   empty slot padded with spaces, slots joined by two spaces. Past five,
//!   a row is its positions joined by two spaces, padded to the column.
//!
//! A column is as wide as its widest rendered value and at least 1; the
//! header never widens it (bean-query's default `narrow` setting): it is cut
//! to the column width and centered in it. Columns are joined by two spaces,
//! the header is underlined with dashes, every cell is padded (so lines end
//! in spaces), a NULL is an empty cell, there is no row-count footer, and a
//! query that returns no rows prints nothing at all.
//!
//! Widths count characters (Python's `len`), not terminal cells.
//!
//! # Deliberate differences
//!
//! - `option "render_commas"` is honored (bean-query ignores it); the
//!   alignment widths then count the separators, as beancount's own
//!   dot-aligned formatter counts them. Registered in
//!   `KNOWN_RUST_DIVERGENCES` in `scripts/compat-bql-test.py`.
//! - A control character in a string is shown escaped (`\u{1b}`), as
//!   everywhere rledger prints ledger text to a terminal (#2538); widths are
//!   those of the escaped text.
//! - Under `numberify`, an amount, position or inventory column shows its
//!   numbers as one left-aligned string per cell: rledger's numberify does
//!   not split columns per currency the way bean-query's does.

use super::output::CellRenderer;
use crate::cmd::report_cmd::NumberFormats;
use anyhow::Result;
use rust_decimal::Decimal;
use rustc_hash::FxHashMap;
use rustledger_core::{AmountNumberFormat, DisplayContext, Position};
use rustledger_plugin::escape_untrusted_line;
use rustledger_query::{QueryResult, Value};
use std::borrow::Cow;
use std::io::Write;

/// bean-query's text `listsep`: what separates the positions of an
/// inventory and the elements of a set.
const LIST_SEP: &str = "  ";

/// What separates two columns.
const COLUMN_SEP: &str = "  ";

/// bean-query's text-format inventory renderer switches from the aligned
/// table to a plain list past this many positions per row.
const MAX_TABULAR_POSITIONS: usize = 5;

/// Write `result` as bean-query's text table.
pub(super) fn write_text<W: Write>(
    result: &QueryResult,
    writer: &mut W,
    numberify: bool,
    ctx: &DisplayContext,
) -> Result<()> {
    // bean-query's text renderer returns before writing anything, header
    // included, when there are no rows.
    if result.columns.is_empty() || result.rows.is_empty() {
        return Ok(());
    }
    let ncols = result.columns.len();
    let mut ledger = NumberFormats::new(ctx);
    let mut cells = CellRenderer::new(ctx, numberify);
    let mut columns: Vec<Column<'_>> = (0..ncols)
        .map(|i| Column::typed(result.column_type(i)))
        .collect();

    // Pass 1: feed every value to its column.
    for row in &result.rows {
        for (column, value) in columns.iter_mut().zip(row) {
            column.update(value, ctx, numberify, &mut ledger, &mut cells);
        }
    }

    // Column widths: at least 1, the header never widening a column.
    let widths: Vec<usize> = columns.iter_mut().map(|c| c.prepare().max(1)).collect();

    let mut line = String::new();
    // Header: each name cut to its column's width and centered in it.
    for (i, (name, &width)) in result.columns.iter().zip(&widths).enumerate() {
        if i > 0 {
            line.push_str(COLUMN_SEP);
        }
        let name = escape_untrusted_line(name);
        let cut: &str = match name.char_indices().nth(width) {
            Some((at, _)) => &name[..at],
            None => &name,
        };
        push_centered(&mut line, cut, width);
    }
    line.push('\n');
    for (i, &width) in widths.iter().enumerate() {
        if i > 0 {
            line.push_str(COLUMN_SEP);
        }
        push_fill(&mut line, '-', width);
    }
    line.push('\n');
    writer.write_all(line.as_bytes())?;

    // Pass 2: the rows.
    let mut cell = String::new();
    for row in &result.rows {
        line.clear();
        for (i, ((column, &width), value)) in columns.iter_mut().zip(&widths).zip(row).enumerate() {
            if i > 0 {
                line.push_str(COLUMN_SEP);
            }
            cell.clear();
            column.format(value, ctx, &mut cells, &mut cell);
            let fill = width.saturating_sub(cell.chars().count());
            if column.right_aligned() {
                push_fill(&mut line, ' ', fill);
                line.push_str(&cell);
            } else {
                line.push_str(&cell);
                push_fill(&mut line, ' ', fill);
            }
        }
        line.push('\n');
        writer.write_all(line.as_bytes())?;
    }
    Ok(())
}

/// Append `text` centered in `width` characters, as Python's `str.center`
/// places it: when the padding is odd, the extra space goes on the left
/// only if the width is odd too (`CPython`'s `marg / 2 + (marg & width & 1)`).
fn push_centered(out: &mut String, text: &str, width: usize) {
    let marg = width.saturating_sub(text.chars().count());
    let left = marg / 2 + (marg & width & 1);
    push_fill(out, ' ', left);
    out.push_str(text);
    push_fill(out, ' ', marg - left);
}

/// A run of spaces [`push_fill`] copies from.
const SPACES: &str = match std::str::from_utf8(&[b' '; 256]) {
    Ok(spaces) => spaces,
    Err(_) => panic!("spaces are UTF-8"),
};

/// Append `count` copies of `fill`.
///
/// Spaces, nearly all of the padding a table holds (a wide inventory
/// column pads every row by thousands), are copied in runs from [`SPACES`]:
/// extending by a `char` iterator encodes and pushes them one at a time.
fn push_fill(out: &mut String, fill: char, count: usize) {
    if fill != ' ' {
        out.extend(std::iter::repeat_n(fill, count));
        return;
    }
    out.reserve(count);
    let mut left = count;
    while left > 0 {
        let run = left.min(SPACES.len());
        out.push_str(&SPACES[..run]);
        left -= run;
    }
}

/// Append `count` spaces.
fn push_spaces(out: &mut String, count: usize) {
    push_fill(out, ' ', count);
}

/// Pad `out` with spaces, from byte `start`, to `width` characters.
fn pad_from(out: &mut String, start: usize, width: usize) {
    let len = out[start..].chars().count();
    push_spaces(out, width.saturating_sub(len));
}

/// One result column: its renderer, picked by the column's static type
/// where the typing knows it, else by its first non-NULL value.
#[derive(Default)]
struct Column<'k> {
    /// The column's static type ([`QueryResult::column_type`]).
    static_type: Option<&'static str>,
    kind: Option<Kind<'k>>,
    /// The widest value whose variant is not the column's (rendered as a
    /// plain string). bean-query's columns are statically typed, so it never
    /// meets one; rledger's values are not, so a stray one is shown rather
    /// than guessed at.
    other_width: usize,
}

/// The renderer of a column, one per bean-query renderer class.
enum Kind<'k> {
    /// `ObjectRenderer` / `StringRenderer`, and every value shown through
    /// [`CellRenderer`]. `python_str` for a column of static type `object`
    /// (a metadata value): each value as Python's `str()` shows it
    /// ([`CellRenderer::push_object`]), `True` for a boolean.
    Object { width: usize, python_str: bool },
    /// `IntRenderer`: an object right-aligned.
    Int { width: usize },
    /// `BoolRenderer`.
    Bool { width: usize },
    /// `DateRenderer`.
    Date { width: usize },
    /// `SetRenderer`.
    Set { width: usize },
    /// `DecimalRenderer`.
    Number(NumberColumn),
    /// `AmountRenderer`.
    Amount(Box<AmountColumn<'k>>),
    /// `PositionRenderer`.
    Position(Box<PositionColumn<'k>>),
    /// `InventoryRenderer` (rows not expanded).
    Inventory(Box<InventoryColumn<'k>>),
}

impl Kind<'_> {
    /// The renderer bean-query picks for a column of static type `ty`, or
    /// `None` for a type whose renderer is left to the values (`str`, a
    /// structure, a type the typing does not know).
    ///
    /// Only `object` makes a difference its values could not: a metadata
    /// column holds values of every variant, and bean-query shows each as
    /// `str()` shows it, left-aligned, where picking by the first value
    /// aligned numbers on the point and right-aligned integers (#3622).
    fn for_type(ty: &str, ctx: &DisplayContext, numberify: bool) -> Option<Self> {
        Some(match ty {
            "object" => Self::Object {
                width: 0,
                python_str: true,
            },
            "int" => Self::Int { width: 0 },
            "bool" => Self::Bool { width: 0 },
            "date" => Self::Date { width: 0 },
            "set" | "list" | "set[str]" => Self::Set { width: 0 },
            "decimal" => Self::Number(NumberColumn::default()),
            "amount" if !numberify => Self::Amount(Box::new(AmountColumn::new(ctx))),
            "position" if !numberify => Self::Position(Box::new(PositionColumn::new(ctx))),
            "inventory" if !numberify => Self::Inventory(Box::default()),
            _ => return None,
        })
    }

    /// The renderer for a column whose first non-NULL value is `value`.
    fn for_value(value: &Value, ctx: &DisplayContext, numberify: bool) -> Self {
        match value {
            Value::Integer(_) => Self::Int { width: 0 },
            Value::Boolean(_) => Self::Bool { width: 0 },
            Value::Date(_) => Self::Date { width: 0 },
            Value::StringSet(_) | Value::StringList(_) => Self::Set { width: 0 },
            Value::Number(_) => Self::Number(NumberColumn::default()),
            Value::Amount(_) if !numberify => Self::Amount(Box::new(AmountColumn::new(ctx))),
            Value::Position(_) if !numberify => Self::Position(Box::new(PositionColumn::new(ctx))),
            Value::Inventory(_) if !numberify => Self::Inventory(Box::default()),
            _ => Self::Object {
                width: 0,
                python_str: false,
            },
        }
    }

    /// Whether `value` is of this renderer's type. An `Object` column takes
    /// anything.
    const fn accepts(&self, value: &Value) -> bool {
        matches!(
            (self, value),
            (Self::Object { .. }, _)
                | (Self::Int { .. }, Value::Integer(_))
                | (Self::Bool { .. }, Value::Boolean(_))
                | (Self::Date { .. }, Value::Date(_))
                | (Self::Set { .. }, Value::StringSet(_) | Value::StringList(_))
                | (Self::Number(_), Value::Number(_))
                | (Self::Amount(_), Value::Amount(_))
                | (Self::Position(_), Value::Position(_))
                | (Self::Inventory(_), Value::Inventory(_))
        )
    }
}

impl<'k> Column<'k> {
    /// A column of static type `static_type`, when known.
    fn typed(static_type: Option<&'static str>) -> Self {
        Self {
            static_type,
            ..Self::default()
        }
    }

    /// Feed `value` to the column (pass 1).
    fn update(
        &mut self,
        value: &'k Value,
        ctx: &DisplayContext,
        numberify: bool,
        ledger: &mut NumberFormats<'_, 'k>,
        cells: &mut CellRenderer<'_, 'k>,
    ) {
        if matches!(value, Value::Null) {
            return;
        }
        let static_type = self.static_type;
        let kind = self.kind.get_or_insert_with(|| {
            // The static type's renderer, unless the values are not of that
            // type (the typing and the evaluator disagree), which leaves
            // the column to its first value, as before the types were known.
            static_type
                .and_then(|ty| Kind::for_type(ty, ctx, numberify))
                .filter(|kind| kind.accepts(value))
                .unwrap_or_else(|| Kind::for_value(value, ctx, numberify))
        });
        if !kind.accepts(value) {
            let width = plain_width(value, cells);
            self.other_width = self.other_width.max(width);
            return;
        }
        match (kind, value) {
            (Kind::Int { width }, Value::Integer(i)) => {
                *width = (*width).max(integer_width(*i));
            }
            (Kind::Bool { width }, Value::Boolean(b)) => {
                *width = (*width).max(if *b { 4 } else { 5 });
            }
            (Kind::Date { width }, _) => *width = 10,
            (Kind::Set { width }, Value::StringSet(set) | Value::StringList(set)) => {
                // Python's `sum(len(x) + len(sep)) - len(sep)`, which an
                // empty set leaves at -2, i.e. no wider than before.
                let joined: usize = set
                    .iter()
                    .map(|s| escape_untrusted_line(s).chars().count() + LIST_SEP.len())
                    .sum();
                *width = (*width).max(joined.saturating_sub(LIST_SEP.len()));
            }
            (Kind::Number(column), Value::Number(n)) => column.update(*n, ctx),
            (Kind::Amount(column), Value::Amount(a)) => {
                column.update(a.number, a.currency.as_str(), ledger);
            }
            (Kind::Position(column), Value::Position(p)) => {
                column.update(p.units.number, p, ledger);
            }
            (Kind::Inventory(column), Value::Inventory(inv)) => column.update(inv, ctx, ledger),
            (
                Kind::Object {
                    width,
                    python_str: true,
                },
                value,
            ) => *width = (*width).max(object_width(value, cells)),
            (Kind::Object { width, .. }, value) => {
                *width = (*width).max(plain_width(value, cells));
            }
            // `accepts` paired every other combination above.
            _ => {}
        }
    }

    /// Fix the column's layout (bean-query's `prepare`) and return the
    /// width of its values.
    fn prepare(&mut self) -> usize {
        let width = match &mut self.kind {
            None => 0,
            Some(
                Kind::Object { width, .. }
                | Kind::Int { width }
                | Kind::Bool { width }
                | Kind::Date { width }
                | Kind::Set { width },
            ) => *width,
            Some(Kind::Number(column)) => column.prepare(),
            Some(Kind::Amount(column)) => column.prepare(),
            Some(Kind::Position(column)) => column.prepare(),
            Some(Kind::Inventory(column)) => column.prepare(),
        };
        width.max(self.other_width)
    }

    /// Whether the column's cells are right-aligned (integers only).
    const fn right_aligned(&self) -> bool {
        matches!(self.kind, Some(Kind::Int { .. }))
    }

    /// Append `value`'s cell, unpadded to the column (pass 2).
    fn format(
        &mut self,
        value: &'k Value,
        ctx: &DisplayContext,
        cells: &mut CellRenderer<'_, 'k>,
        out: &mut String,
    ) {
        let Some(kind) = &mut self.kind else {
            return;
        };
        if matches!(value, Value::Null) {
            return;
        }
        if !kind.accepts(value) {
            push_plain(value, cells, out);
            return;
        }
        match (kind, value) {
            (Kind::Set { .. }, Value::StringSet(set) | Value::StringList(set)) => {
                let mut sorted: Vec<&String> = set.iter().collect();
                sorted.sort_unstable();
                for (i, s) in sorted.into_iter().enumerate() {
                    if i > 0 {
                        out.push_str(LIST_SEP);
                    }
                    out.push_str(&escape_untrusted_line(s));
                }
            }
            (Kind::Number(column), Value::Number(n)) => column.format(*n, ctx, out),
            (Kind::Amount(column), Value::Amount(a)) => {
                column.format(a.number, a.currency.as_str(), out);
            }
            (Kind::Position(column), Value::Position(p)) => {
                column.format(p.units.number, p, out);
            }
            (Kind::Inventory(column), Value::Inventory(inv)) => column.format(inv, out),
            (
                Kind::Object {
                    python_str: true, ..
                },
                value,
            ) => push_object(value, cells, out),
            (_, value) => push_plain(value, cells, out),
        }
    }
}

/// The number of characters `i` prints as.
fn integer_width(i: i64) -> usize {
    let digits = i
        .unsigned_abs()
        .checked_ilog10()
        .map_or(1, |d| d as usize + 1);
    digits + usize::from(i < 0)
}

/// Append `value` as a plain string, escaped for the terminal.
fn push_plain<'k>(value: &'k Value, cells: &mut CellRenderer<'_, 'k>, out: &mut String) {
    if let Value::String(s) = value {
        out.push_str(&escape_untrusted_line(s));
        return;
    }
    let start = out.len();
    cells.push(value, out);
    if let Cow::Owned(escaped) = escape_untrusted_line(&out[start..]) {
        out.truncate(start);
        out.push_str(&escaped);
    }
}

/// Append `value` as Python's `str()` shows it, escaped for the terminal:
/// a cell of a column of static type `object` ([`CellRenderer::push_object`]).
fn push_object<'k>(value: &'k Value, cells: &mut CellRenderer<'_, 'k>, out: &mut String) {
    let start = out.len();
    cells.push_object(value, out);
    if let Cow::Owned(escaped) = escape_untrusted_line(&out[start..]) {
        out.truncate(start);
        out.push_str(&escaped);
    }
}

/// The width of `value` as [`push_object`] writes it.
fn object_width<'k>(value: &'k Value, cells: &mut CellRenderer<'_, 'k>) -> usize {
    let mut out = String::new();
    push_object(value, cells, &mut out);
    out.chars().count()
}

/// The width of `value` as [`push_plain`] writes it.
fn plain_width<'k>(value: &'k Value, cells: &mut CellRenderer<'_, 'k>) -> usize {
    if let Value::String(s) = value {
        return escape_untrusted_line(s).chars().count();
    }
    let mut out = String::new();
    push_plain(value, cells, &mut out);
    out.chars().count()
}

/// bean-query's `DecimalRenderer`: numbers at their own scale, aligned on
/// the decimal point.
///
/// A number is shown as `DisplayContext::format_default` renders it (Python's
/// `str(Decimal)`), so the alignment is measured on that string: the
/// characters before the point (sign included), and the digits after it.
#[derive(Default)]
struct NumberColumn {
    /// Most characters before the decimal point, sign included.
    integral: usize,
    /// Most digits after it.
    fractional: usize,
    width: usize,
}

/// How a rendered number splits around its decimal point, as bean-query's
/// `DecimalRenderer` measures it from the `Decimal`'s tuple.
struct NumberShape {
    /// `max(1, len(digits) + exponent) + sign`.
    integral: usize,
    /// `-exponent`.
    fractional: usize,
    /// A positive exponent: Python's special case, shown right-justified
    /// in the integral part. Never produced from a `rust_decimal` value,
    /// whose exponent is never positive, but measured as bean-query
    /// measures it.
    positive_exponent: bool,
}

impl NumberShape {
    /// Measure `text`, a number as `format_default` renders it.
    fn of(text: &str) -> Self {
        let sign = usize::from(text.starts_with('-'));
        let body = &text[sign..];
        if let Some((mantissa, exponent)) = body.split_once(['E', 'e']) {
            let exponent: i64 = exponent.parse().unwrap_or(0);
            let mantissa_fraction = mantissa.split_once('.').map_or(0, |(_, f)| f.len());
            // The tuple's exponent: the scientific one less the digits the
            // mantissa shows after its point.
            let tuple_exponent = exponent - mantissa_fraction as i64;
            if tuple_exponent > 0 {
                return Self {
                    integral: text.chars().count(),
                    fractional: 0,
                    positive_exponent: true,
                };
            }
            let digits = mantissa.chars().filter(char::is_ascii_digit).count() as i64;
            let integral = usize::try_from(digits + tuple_exponent).unwrap_or(0).max(1);
            return Self {
                integral: integral + sign,
                fractional: usize::try_from(-tuple_exponent).unwrap_or(0),
                positive_exponent: false,
            };
        }
        let (integral, fractional) = body.split_once('.').unwrap_or((body, ""));
        Self {
            integral: integral.chars().count().max(1) + sign,
            fractional: fractional.len(),
            positive_exponent: false,
        }
    }
}

impl NumberColumn {
    fn update(&mut self, number: Decimal, ctx: &DisplayContext) {
        let text = ctx.format_default(number);
        let shape = NumberShape::of(&text);
        self.integral = self.integral.max(shape.integral);
        if !shape.positive_exponent {
            self.fractional = self.fractional.max(shape.fractional);
        }
    }

    fn prepare(&mut self) -> usize {
        self.width = self.integral + self.fractional + usize::from(self.fractional > 0);
        self.width
    }

    fn format(&self, number: Decimal, ctx: &DisplayContext, out: &mut String) {
        let text = ctx.format_default(number);
        let shape = NumberShape::of(&text);
        let start = out.len();
        let len = text.chars().count();
        if shape.positive_exponent {
            push_spaces(out, self.integral.saturating_sub(len));
        } else {
            push_spaces(out, self.integral.saturating_sub(shape.integral));
        }
        out.push_str(&text);
        pad_from(out, start, self.width);
    }
}

/// A column's per-currency state, in the order each currency was first
/// seen, found by name.
///
/// A column's values mostly run in one currency (an inventory column keeps
/// one renderer per units currency, so each of those sees one currency, and
/// their cost columns one more), so the currency last found is checked
/// first, by address before by content, ahead of the hash lookup; every
/// number of the table goes through here, twice.
struct Slots<'k, T> {
    entries: Vec<(&'k str, T)>,
    /// Where each currency's entry is in `entries`.
    index: FxHashMap<&'k str, usize>,
    /// The entry last found; past the end only while there are none.
    last: usize,
}

impl<T> Default for Slots<'_, T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            index: FxHashMap::default(),
            last: 0,
        }
    }
}

impl<'k, T> Slots<'k, T> {
    /// Where `currency`'s entry is, if it has one.
    fn position(&mut self, currency: &str) -> Option<usize> {
        if let Some((last, _)) = self.entries.get(self.last)
            && (std::ptr::eq(*last, currency) || *last == currency)
        {
            return Some(self.last);
        }
        let at = *self.index.get(currency)?;
        self.last = at;
        Some(at)
    }

    /// `currency`'s entry, if it has one.
    fn get_mut(&mut self, currency: &str) -> Option<&mut T> {
        let at = self.position(currency)?;
        Some(&mut self.entries[at].1)
    }

    /// Put the entries in alphabetical order of their currencies.
    fn sort(&mut self) {
        self.entries.sort_unstable_by_key(|(currency, _)| *currency);
        for (at, (currency, _)) in self.entries.iter().enumerate() {
            self.index.insert(currency, at);
        }
        self.last = 0;
    }

    /// `currency`'s entry, made by `new` if it has none yet.
    fn get_or_insert_with(&mut self, currency: &'k str, new: impl FnOnce() -> T) -> &mut T {
        let at = if let Some(at) = self.position(currency) {
            at
        } else {
            let at = self.entries.len();
            self.entries.push((currency, new()));
            self.index.insert(currency, at);
            self.last = at;
            at
        };
        &mut self.entries[at].1
    }
}

/// bean-query's `AmountRenderer`: a column of amounts, every currency's
/// numbers dot-aligned with every other's, the currencies padded to the
/// widest.
struct AmountColumn<'k> {
    /// The column's own display context: the precision histogram of each
    /// currency's (ledger-quantized) numbers, and the ledger's grouping
    /// policy.
    ctx: DisplayContext,
    /// Each currency of the column, in the order first seen.
    currencies: Slots<'k, AmountCurrency>,
    /// The widest currency.
    currency_width: usize,
    width: usize,
    /// A number before it is padded.
    scratch: String,
}

/// What an [`AmountColumn`] knows of one of its currencies.
struct AmountCurrency {
    /// The currency's width in characters.
    chars: usize,
    /// How the ledger quantizes the currency's numbers (bean-query's
    /// `dcontext.quantize`), resolved once.
    ledger: AmountNumberFormat,
    /// The most integer digits of its numbers (beancount's `integer_max`,
    /// which starts at 1).
    integer_max: usize,
    /// How its numbers are shown, fixed by `prepare`.
    format: Option<CurrencyFormat>,
}

/// How one currency's numbers are shown in an [`AmountColumn`]: beancount's
/// dot-aligned format string `{: <width>.<precision>f}` followed by
/// `padding` spaces.
#[derive(Clone, Copy)]
struct CurrencyFormat {
    number: AmountNumberFormat,
    width: usize,
    padding: usize,
}

impl<'k> AmountColumn<'k> {
    fn new(ledger: &DisplayContext) -> Self {
        let mut ctx = DisplayContext::new();
        ctx.adopt_grouping_from(ledger);
        Self {
            ctx,
            currencies: Slots::default(),
            currency_width: 0,
            width: 0,
            scratch: String::new(),
        }
    }

    /// Observe `number` in `currency`: quantized as the ledger quantizes it
    /// (bean-query's `dcontext.quantize`), then counted towards the
    /// column's precision and integer width.
    fn update(&mut self, number: Decimal, currency: &'k str, ledger: &mut NumberFormats<'_, 'k>) {
        let mut added = None;
        let slot = self.currencies.get_or_insert_with(currency, || {
            let chars = currency.chars().count();
            added = Some(chars);
            AmountCurrency {
                chars,
                ledger: ledger.get(currency),
                integer_max: 1,
                format: None,
            }
        });
        let quantized = slot.ledger.quantize(number);
        let digits = quantized
            .mantissa()
            .unsigned_abs()
            .checked_ilog10()
            .map_or(1, |d| i64::from(d) + 1);
        let integer = usize::try_from(digits - i64::from(quantized.scale())).unwrap_or(0);
        slot.integer_max = slot.integer_max.max(integer);
        if let Some(chars) = added {
            self.currency_width = self.currency_width.max(chars);
        }
        // The places beancount's quantize gives it, which `quantized` cannot
        // always hold: `78.15` at 28 places is 30 digits, one more than a
        // `Decimal` has, and counting its 27 showed every cost of the column
        // a zero short (#3520).
        self.ctx
            .update_places(slot.ledger.quantized_scale(number), currency);
    }

    /// beancount's `DisplayContext._build_dot`: one width for the column,
    /// the sign always reserved, every currency padded to the widest
    /// fraction (and the point) after its own.
    fn prepare(&mut self) -> usize {
        if self.currencies.entries.is_empty() {
            return 0;
        }
        // The `__default__` context every beancount DisplayContext holds has
        // an `integer_max` of 1 and no fraction.
        let mut max_integer = 1;
        let mut max_fractional = 0;
        let mut any_fraction = false;
        for (currency, slot) in &self.currencies.entries {
            let integer = if self.ctx.render_commas_for(currency) {
                slot.integer_max + slot.integer_max / 3
            } else {
                slot.integer_max
            };
            max_integer = max_integer.max(integer);
            let fractional = Self::precision(&self.ctx, currency);
            any_fraction |= fractional > 0;
            max_fractional = max_fractional.max(fractional);
        }
        let max_width = 1 + max_integer + usize::from(any_fraction) + max_fractional;
        for (currency, slot) in &mut self.currencies.entries {
            let fractional = Self::precision(&self.ctx, currency);
            let mut padding = max_fractional - fractional;
            if max_fractional > 0 && fractional == 0 {
                padding += 1;
            }
            slot.format = Some(CurrencyFormat {
                number: self.ctx.amount_number_format(currency),
                width: max_width - padding,
                padding,
            });
        }
        self.width = max_width + 1 + self.currency_width;
        self.width
    }

    /// The column's precision for `currency`: the most common among its
    /// (quantized) numbers.
    fn precision(ctx: &DisplayContext, currency: &str) -> usize {
        ctx.get_precision(currency).unwrap_or(0) as usize
    }

    /// Append `number currency`, aligned.
    fn format(&mut self, number: Decimal, currency: &str, out: &mut String) {
        let Some((format, chars)) = self
            .currencies
            .get_mut(currency)
            .and_then(|slot| Some((slot.format?, slot.chars)))
        else {
            // Not observed in pass 1, so not part of the layout: shown as
            // the ledger would show it.
            out.push_str(&self.ctx.format_amount(number, currency));
            return;
        };
        self.scratch.clear();
        format.number.push_to(number, &mut self.scratch);
        // Python's `' '` sign flag: a space where a minus would go.
        let signed_len = self.scratch.len() + usize::from(!self.scratch.starts_with('-'));
        push_spaces(out, format.width.saturating_sub(signed_len));
        if !self.scratch.starts_with('-') {
            out.push(' ');
        }
        out.push_str(&self.scratch);
        push_spaces(out, format.padding);
        out.push(' ');
        out.push_str(currency);
        push_spaces(out, self.currency_width.saturating_sub(chars));
    }
}

/// bean-query's `PositionRenderer`: units and per-unit cost, each an
/// [`AmountColumn`] of its own.
struct PositionColumn<'k> {
    units: AmountColumn<'k>,
    cost: AmountColumn<'k>,
    width: usize,
}

impl<'k> PositionColumn<'k> {
    fn new(ledger: &DisplayContext) -> Self {
        Self {
            units: AmountColumn::new(ledger),
            cost: AmountColumn::new(ledger),
            width: 0,
        }
    }

    /// Observe `number` units of `lot`'s currency at `lot`'s cost.
    fn update(&mut self, number: Decimal, lot: &'k Position, ledger: &mut NumberFormats<'_, 'k>) {
        self.units
            .update(number, lot.units.currency.as_str(), ledger);
        if let Some(cost) = &lot.cost {
            self.cost
                .update(cost.number, cost.currency.as_str(), ledger);
        }
    }

    fn prepare(&mut self) -> usize {
        let units = self.units.prepare();
        let cost = self.cost.prepare();
        self.width = units + cost + if cost > 0 { 3 } else { 0 };
        self.width
    }

    /// Append `number` units of `lot`'s currency at `lot`'s cost.
    fn format(&mut self, number: Decimal, lot: &Position, out: &mut String) {
        let start = out.len();
        self.units.format(number, lot.units.currency.as_str(), out);
        match &lot.cost {
            Some(cost) => {
                out.push_str(" {");
                self.cost.format(cost.number, cost.currency.as_str(), out);
                out.push('}');
            }
            None => pad_from(out, start, self.width),
        }
    }
}

/// bean-query's `InventoryRenderer`, rows not expanded: a position renderer
/// per units currency.
#[derive(Default)]
struct InventoryColumn<'k> {
    /// Per units currency (in alphabetical order once `prepare` has sorted
    /// them): its renderer and counts.
    currencies: Slots<'k, InventoryCurrency<'k>>,
    /// The positions per row the table form needs: the sum of the counts.
    distinct: usize,
    width: usize,
}

/// One units currency of an [`InventoryColumn`].
struct InventoryCurrency<'k> {
    column: PositionColumn<'k>,
    /// The most positions in it any one row holds.
    most: usize,
    /// The positions in it of the row being observed.
    in_row: usize,
}

impl<'k> InventoryColumn<'k> {
    /// Observe the positions `inv` shows (netted, zeros dropped).
    fn update(
        &mut self,
        inv: &'k rustledger_core::Inventory,
        ctx: &DisplayContext,
        ledger: &mut NumberFormats<'_, 'k>,
    ) {
        for pos in rustledger_query::netted_positions(inv) {
            let units = pos.lot.units.currency.as_str();
            let currency = self
                .currencies
                .get_or_insert_with(units, || InventoryCurrency {
                    column: PositionColumn::new(ctx),
                    most: 0,
                    in_row: 0,
                });
            currency.column.update(pos.number, pos.lot, ledger);
            currency.in_row += 1;
        }
        for (_, currency) in &mut self.currencies.entries {
            currency.most = currency.most.max(currency.in_row);
            currency.in_row = 0;
        }
    }

    fn prepare(&mut self) -> usize {
        self.currencies.sort();
        let mut width = 0;
        for (_, currency) in &mut self.currencies.entries {
            let w = currency.column.prepare();
            self.distinct += currency.most;
            width += currency.most * (w + LIST_SEP.len());
        }
        // Python's `maxwidth -= len(listsep)`, which leaves an empty column
        // at -2: no wider than nothing.
        self.width = width.saturating_sub(LIST_SEP.len());
        self.width
    }

    fn format(&mut self, inv: &rustledger_core::Inventory, out: &mut String) {
        let positions = rustledger_query::output_positions(inv);
        let start = out.len();
        if self.distinct > MAX_TABULAR_POSITIONS {
            for (i, pos) in positions.iter().enumerate() {
                if i > 0 {
                    out.push_str(LIST_SEP);
                }
                if let Some(currency) = self.currencies.get_mut(pos.currency()) {
                    currency.column.format(pos.number, pos.lot, out);
                }
            }
            pad_from(out, start, self.width);
            return;
        }
        // The table: every currency of the column in its slots, in
        // alphabetical order; `output_positions` sorts by currency first,
        // so each currency's positions are a run of it.
        let mut next = 0;
        let mut first = true;
        for (name, InventoryCurrency { column, most, .. }) in &mut self.currencies.entries {
            let mut shown = 0;
            while let Some(pos) = positions.get(next)
                && pos.currency() == *name
            {
                if !first {
                    out.push_str(LIST_SEP);
                }
                first = false;
                column.format(pos.number, pos.lot, out);
                shown += 1;
                next += 1;
            }
            for _ in shown..*most {
                if !first {
                    out.push_str(LIST_SEP);
                }
                first = false;
                push_spaces(out, column.width);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;
    use rustledger_core::{Amount, Cost, Inventory};
    use std::sync::Arc;

    fn render(result: &QueryResult, ctx: &DisplayContext) -> String {
        let mut out = Vec::new();
        write_text(result, &mut out, false, ctx).expect("write");
        String::from_utf8(out).expect("utf8")
    }

    /// `push_centered` places text as `CPython`'s `str.center` does, the odd
    /// space going left only when the width is odd (values from Python).
    #[test]
    fn test_push_centered_matches_python_str_center() {
        for (text, width, python) in [
            ("", 1, " "),
            ("a", 2, "a "),
            ("ab", 3, " ab"),
            ("a", 4, " a  "),
            ("abc", 4, "abc "),
            ("ab", 5, "  ab "),
            ("abcd", 5, " abcd"),
            ("abc", 6, " abc  "),
            ("ab", 7, "   ab  "),
            ("abcd", 7, "  abcd "),
            ("Ünï", 6, " Ünï  "),
        ] {
            let mut out = String::new();
            push_centered(&mut out, text, width);
            assert_eq!(out, python, "{text:?} centered in {width}");
        }
    }

    /// `push_fill` writes exactly `count` fill characters, spaces copied in
    /// runs of [`SPACES`] included, at and across a run's boundary.
    #[test]
    fn test_push_fill_writes_exact_count() {
        for count in [0, 1, SPACES.len() - 1, SPACES.len(), SPACES.len() + 1, 1000] {
            let mut out = String::from("x");
            push_fill(&mut out, ' ', count);
            assert_eq!(out, format!("x{}", " ".repeat(count)), "{count} spaces");
            let mut out = String::new();
            push_fill(&mut out, '-', count);
            assert_eq!(out, "-".repeat(count), "{count} dashes");
        }
    }

    /// `Slots` finds each currency's own entry whichever was found last,
    /// whether the name is the same `&str` or an equal one elsewhere, and
    /// still after `sort` has reordered the entries.
    #[test]
    fn test_slots_find_each_currency_across_sort() {
        let mut slots: Slots<'_, u32> = Slots::default();
        for currency in ["USD", "EUR", "USD", "CHF", "EUR"] {
            *slots.get_or_insert_with(currency, || 0) += 1;
        }
        let other_usd = String::from("USD");
        assert_eq!(slots.get_mut(&other_usd).copied(), Some(2));
        assert_eq!(slots.get_mut("JPY"), None);
        slots.sort();
        let order: Vec<&str> = slots.entries.iter().map(|(c, _)| *c).collect();
        assert_eq!(order, ["CHF", "EUR", "USD"]);
        for (currency, count) in [("EUR", 2), ("USD", 2), ("CHF", 1), ("USD", 2)] {
            assert_eq!(slots.get_mut(currency).copied(), Some(count), "{currency}");
        }
    }

    /// The shape bean-query's `DecimalRenderer` reads off a number's tuple,
    /// measured on the string `format_default` prints.
    #[test]
    fn test_number_shape_measures_as_decimal_renderer() {
        for (text, integral, fractional) in [
            ("0", 1, 0),
            ("-5", 2, 0),
            ("123.40", 3, 2),
            ("-0.5", 2, 1),
            ("0.001", 1, 3),
            // Python's `str` of 3.333E-7 is digits 3333, exponent -10.
            ("3.333E-7", 1, 10),
            ("-1E-8", 2, 8),
        ] {
            let shape = NumberShape::of(text);
            assert_eq!(
                (shape.integral, shape.fractional, shape.positive_exponent),
                (integral, fractional, false),
                "{text}"
            );
        }
        assert!(NumberShape::of("1E+2").positive_exponent);
    }

    /// The table bean-query prints for positions at cost, every rule at
    /// once: dot-aligned units in three precisions, currencies padded, the
    /// cost aligned inside its braces, the header centered and the cell
    /// padded to the column (trailing spaces included), no footer.
    #[test]
    fn test_positions_render_as_bean_query() {
        let mut result = QueryResult::new(vec!["account".into(), "position".into()]);
        for (units, currency, cost) in [
            (dec!(10), "VTSAX", dec!(100.00)),
            (dec!(0.5), "BTC", dec!(30000.00)),
            (dec!(3), "X", dec!(1.50)),
        ] {
            result.add_row(vec![
                Value::String("Assets:Broker".into()),
                Value::Position(Box::new(Position::with_cost(
                    Amount::new(units, currency),
                    Cost::new(cost, "USD"),
                ))),
            ]);
        }
        result.add_row(vec![
            Value::String("Assets:Cash".into()),
            Value::Position(Box::new(Position::simple(Amount::new(
                dec!(-1000.00),
                "USD",
            )))),
        ]);
        let text = render(&result, &DisplayContext::new());
        // Units: one column of 8 (sign, four integer digits from the cash,
        // point, two fraction digits from USD), every currency padded after
        // its number to that width and its name to five; cost: 9 + USD.
        let expected = [
            format!("   account   {}position{}", " ".repeat(13), " ".repeat(11)),
            format!("{}  {}", "-".repeat(13), "-".repeat(30)),
            "Assets:Broker     10    VTSAX {   100.00 USD}".to_string(),
            "Assets:Broker      0.5  BTC   { 30000.00 USD}".to_string(),
            "Assets:Broker      3    X     {     1.50 USD}".to_string(),
            format!("Assets:Cash    -1000.00 USD  {}", " ".repeat(16)),
        ];
        assert_eq!(text, expected.map(|l| l + "\n").concat());
    }

    /// An inventory column of at most five positions per row is a table:
    /// each currency in its own slot, alphabetical, an absent one blank.
    #[test]
    fn test_inventory_slots_align_currencies_across_rows() {
        let inv = |amounts: &[(rust_decimal::Decimal, &str)]| {
            let mut inv = Inventory::new();
            for (n, c) in amounts {
                inv.add(Position::simple(Amount::new(*n, *c))).expect("add");
            }
            Value::Inventory(Arc::new(inv))
        };
        let mut result = QueryResult::new(vec!["balance".into()]);
        result.add_row(vec![inv(&[(dec!(12.345), "EUR")])]);
        result.add_row(vec![inv(&[(dec!(45.50), "USD")])]);
        result.add_row(vec![inv(&[(dec!(20.00), "CHF"), (dec!(1000), "JPY")])]);
        result.add_row(vec![Value::Null]);
        let text = render(&result, &DisplayContext::new());
        let sp = |n: usize| " ".repeat(n);
        // Slots: ` 20.00 CHF` (10), ` 12.345 EUR` (11), ` 1000 JPY` (9),
        // ` 45.50 USD` (10), joined by two spaces: 46 wide.
        let expected = [
            format!("{}balance{}", sp(19), sp(20)),
            "-".repeat(46),
            format!("{} 12.345 EUR{}", sp(12), sp(23)),
            format!("{} 45.50 USD", sp(36)),
            format!(" 20.00 CHF{} 1000 JPY{}", sp(15), sp(12)),
            sp(46),
        ];
        assert_eq!(text, expected.map(|l| l + "\n").concat());
    }

    /// No rows, no output: bean-query prints nothing, not even the header.
    #[test]
    fn test_empty_result_prints_nothing() {
        let result = QueryResult::new(vec!["date".into(), "narration".into()]);
        assert_eq!(render(&result, &DisplayContext::new()), "");
    }

    /// Integers are right-aligned; booleans, dates and sets as bean-query
    /// shows them; a header is cut to the column's width; NULL is blank.
    #[test]
    fn test_scalar_columns_render_as_bean_query() {
        let mut result = QueryResult::new(vec![
            "count".into(),
            "is_expense".into(),
            "date".into(),
            "tags".into(),
        ]);
        result.add_row(vec![
            Value::Integer(7),
            Value::Boolean(true),
            Value::Date(rustledger_core::NaiveDate::constant(2024, 1, 2)),
            Value::StringSet(vec!["trip".into(), "food".into()]),
        ]);
        result.add_row(vec![
            Value::Integer(-120),
            Value::Boolean(false),
            Value::Null,
            Value::StringSet(Vec::new()),
        ]);
        let text = render(&result, &DisplayContext::new());
        assert_eq!(
            text,
            "coun  is_ex     date        tags   \n\
             ----  -----  ----------  ----------\n\
             \x20  7  TRUE   2024-01-02  food  trip\n\
             -120  FALSE                        \n"
        );
    }
}
