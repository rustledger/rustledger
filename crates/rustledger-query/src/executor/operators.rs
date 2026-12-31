//! Binary and unary operators, comparisons, and arithmetic operations.

use rust_decimal::Decimal;

use crate::ast::{BinaryOp, BinaryOperator, Expr, UnaryOp, UnaryOperator};
use crate::error::QueryError;
use rustledger_core::{Amount, NaiveDate, Position};

use super::Executor;
use super::types::{DayCount, Interval, PostingContext, Value};

/// Whether `op` is an equality or ordering comparison — the operators for which
/// a NULL operand yields SQL "UNKNOWN" (treated as not-matched).
/// Operators for which a NULL operand makes the whole expression NULL (#2213).
///
/// The equality and ordering operators, plus regex matching and set
/// membership. Verified against beanquery 0.2.0: on a payee-less posting,
/// `payee ~ 'x'`, `payee !~ 'x'` and `payee IN ('a')` are each NULL there, not
/// the FALSE/TRUE/FALSE this returned.
///
/// `IS NULL` / `IS NOT NULL` are excluded on purpose -- they are null TESTS,
/// and must answer TRUE/FALSE precisely when the operand is NULL. `AND` and
/// `OR` are excluded too: they follow beanquery's own NULL rule (see
/// `binary_op_on_values`, #2828), and `NOT` coerces (`NOT NULL` is TRUE there).
///
/// Note this fires only on a genuine NULL. An empty `tags` is an empty SET,
/// not NULL, so `'food' IN tags` on an untagged posting is still FALSE --
/// which is what bean-query answers.
const fn propagates_null(op: BinaryOperator) -> bool {
    matches!(
        op,
        BinaryOperator::Eq
            | BinaryOperator::Ne
            | BinaryOperator::Lt
            | BinaryOperator::Le
            | BinaryOperator::Gt
            | BinaryOperator::Ge
            | BinaryOperator::Regex
            | BinaryOperator::NotRegex
            | BinaryOperator::In
            | BinaryOperator::NotIn
    )
}

/// Apply `date ± n` when `n` names a count of days.
///
/// `None` means the operand is not a number at all, and ordinary arithmetic
/// should decide instead -- which is what carries NULL propagation and the
/// `date + date` / `date + 'x'` errors.
fn date_plus_days(
    date: NaiveDate,
    other: &Value,
    negate: bool,
) -> Option<Result<Value, QueryError>> {
    let overflow = || Err(QueryError::Evaluation("date overflow".to_string()));
    match other.as_day_count() {
        DayCount::Whole(n) => {
            // `checked_neg` for the one value that cannot be negated, i64::MIN.
            let days = if negate { n.checked_neg() } else { Some(n) };
            Some(days.map_or_else(overflow, |d| shift_date(date, d)))
        }
        DayCount::Fraction => Some(Err(QueryError::Type(
            "date arithmetic takes a whole number of days".to_string(),
        ))),
        DayCount::OutOfRange => Some(overflow()),
        DayCount::NotNumeric => None,
    }
}

/// Shift `date` by a whole number of days, forward or back.
///
/// Both ends are fallible: `try_days` rejects a span too large to build, and
/// `checked_add` rejects a result outside the calendar's range. Neither
/// panics, which a bare `+` on a span would.
fn shift_date(date: NaiveDate, days: i64) -> Result<Value, QueryError> {
    let span = jiff::Span::new()
        .try_days(days)
        .map_err(|_| QueryError::Evaluation("date overflow".to_string()))?;
    date.checked_add(span)
        .map(Value::Date)
        .map_err(|_| QueryError::Evaluation("date overflow".to_string()))
}

/// `a + b`, or `a - b` with `negate`, on two intervals (#3596):
/// bean-query's `add(relativedelta, relativedelta)` (and `sub`), which
/// adds `relativedelta`'s fields.
///
/// Two intervals of one unit keep it (`1 week + 2 weeks` is `3 weeks`);
/// otherwise months, quarters and years add as months, and days and weeks
/// as days, as `relativedelta` folds them (`1 year + 1 month` is
/// `13 months`, its `relativedelta(years=+1, months=+1)`). An interval of
/// zero adds nothing, whatever its unit.
///
/// Months and days together (`interval('1 month') + interval('1 day')`) are
/// refused: bean-query gives `relativedelta(months=+1, days=+1)`, which an
/// [`Interval`] of one count and one unit cannot hold (compatibility.md
/// Q-37). Stricter than bean-query until #3602 gives an interval separate
/// month and day fields.
fn interval_sum(a: &Interval, rhs: &Interval, negate: bool) -> Result<Value, QueryError> {
    use super::types::IntervalUnit;
    let overflow = || QueryError::Evaluation("interval count overflow".to_string());
    let b = if negate {
        Interval::new(rhs.count.checked_neg().ok_or_else(overflow)?, rhs.unit)
    } else {
        rhs.clone()
    };
    if b.count == 0 {
        return Ok(Value::Interval(a.clone()));
    }
    if a.count == 0 {
        return Ok(Value::Interval(b));
    }
    if a.unit == b.unit {
        let count = a.count.checked_add(b.count).ok_or_else(overflow)?;
        return Ok(Value::Interval(Interval::new(count, a.unit)));
    }
    // `(months, days)` per unit of each, as `relativedelta` holds it.
    let parts = |unit: IntervalUnit| match unit {
        IntervalUnit::Day => (0, 1),
        IntervalUnit::Week => (0, 7),
        IntervalUnit::Month => (1, 0),
        IntervalUnit::Quarter => (3, 0),
        IntervalUnit::Year => (12, 0),
    };
    let (a_months, a_days) = parts(a.unit);
    let (b_months, b_days) = parts(b.unit);
    let scaled = |count: i64, factor: i64| count.checked_mul(factor).ok_or_else(overflow);
    let (count, unit) = if a_days == 0 && b_days == 0 {
        let months = scaled(a.count, a_months)?.checked_add(scaled(b.count, b_months)?);
        (months, IntervalUnit::Month)
    } else if a_months == 0 && b_months == 0 {
        let days = scaled(a.count, a_days)?.checked_add(scaled(b.count, b_days)?);
        (days, IntervalUnit::Day)
    } else {
        let (verb, sign) = if negate {
            ("subtract", '-')
        } else {
            ("add", '+')
        };
        return Err(QueryError::Type(format!(
            "cannot {verb} an interval of days and one of months ({a} {sign} {rhs}): \
             an interval holds a single unit"
        )));
    };
    Ok(Value::Interval(Interval::new(
        count.ok_or_else(overflow)?,
        unit,
    )))
}

/// The result of `+`, `-` or `*` on two integers: an integer, as
/// bean-query types it (`add(int, int)` is `int`, #3583), so `repr(2 * 3)`
/// is `6` there and here. NULL where it overflows, as a decimal operation
/// that overflows is (see `arithmetic_op`); Python's integers do not.
fn integer_result(result: Option<i64>) -> Value {
    result.map_or(Value::Null, Value::Integer)
}

/// An untyped (metadata) value `value`, cast to the type of `other` as
/// bean-query's compiler casts it before a comparison (#3507) or an
/// arithmetic operation (#3583): with its
/// `str()`, `decimal()` (for an `int` as well: "the Beancount parser does
/// not emit int typed values"), or `date()`. Those return NULL where the
/// value does not convert, so `decimal('abc')` and `date(1234)` are NULL,
/// and the comparison NULL with them, not an error.
///
/// `None` when no cast applies: `other` is NULL (the comparison is NULL
/// anyway), a boolean (bean-query casts with `bool()` and then refuses the
/// `bool` comparison), or a type with no cast: the compile-time check
/// refuses both when the type is known there.
fn cast_untyped(value: &Value, other: &Value) -> Option<Value> {
    let cast = match other {
        Value::String(_) => Executor::value_to_str(value),
        Value::Integer(_) | Value::Number(_) => Executor::value_to_decimal(value),
        // bean-query's `date()`: a date, or a string in `%Y-%m-%d` form.
        Value::Date(_) => Ok(match value {
            Value::Date(d) => Value::Date(*d),
            Value::String(s) => s.parse::<NaiveDate>().map_or(Value::Null, Value::Date),
            _ => Value::Null,
        }),
        _ => return None,
    };
    Some(cast.unwrap_or(Value::Null))
}

impl Executor<'_> {
    /// Evaluate a binary operation.
    pub(super) fn evaluate_binary_op(
        &self,
        op: &BinaryOp,
        ctx: &PostingContext,
    ) -> Result<Value, QueryError> {
        let left = self.evaluate_expr(&op.left, ctx)?;
        if let Some(value) = self.short_circuit(op.op, &left)? {
            return Ok(value);
        }
        // `'x' IN other_accounts` asks the transaction's account set directly
        // rather than building the row's set to search it (#2597).
        if let (
            BinaryOperator::In | BinaryOperator::NotIn,
            Expr::Column(column),
            Value::String(name),
        ) = (op.op, &op.right, &left)
            && let Some(found) = Self::txn_accounts_contain(column, name, ctx)
        {
            return Ok(Value::Boolean(found == (op.op == BinaryOperator::In)));
        }
        let right = self.evaluate_expr(&op.right, ctx)?;
        // `binary_op_on_values` owns the operator semantics — including the
        // NULL-comparison rule (a comparison involving NULL yields NULL, which
        // is falsy, so WHERE still drops rows with a missing optional field).
        self.binary_op_on_operands(op, &left, &right)
    }

    /// Apply `op` to its evaluated operands `left` and `right`: the one
    /// entry every evaluation path (rows, groups, HAVING, subqueries, tables)
    /// takes for a binary operation it has the expression of.
    ///
    /// It is [`Self::binary_op_on_values`], after bean-query's cast of an
    /// untyped operand in a comparison (#3507) or an arithmetic operation
    /// (#3583: `entry_meta('n') + 'a'` is `str(entry_meta('n')) + 'a'`,
    /// `meta('n') * 2` NULL where `n` is no number, as there; compile-time
    /// typing of the same cast in `signatures::binary_operator_type`). A
    /// metadata value has no type
    /// until it is read, so bean-query's compiler wraps it in a cast to the
    /// other operand's type (`compiler.py`, `_binaryop`): `entry_meta('check')
    /// = '1234'` compares `str(entry_meta('check'))`, which matches a `check:
    /// 1234` written as a number; `meta('n') < 2000` compares
    /// `decimal(meta('n'))`, NULL for a value that is not a number. Here the
    /// cast is to the other operand's VALUE type, which is its declared type
    /// whenever it is known; `is_untyped` (in `evaluation.rs`) is the test
    /// for which operand is the untyped one, shared with the compile-time
    /// check that refuses the comparisons no cast can serve.
    pub(super) fn binary_op_on_operands(
        &self,
        op: &BinaryOp,
        left: &Value,
        right: &Value,
    ) -> Result<Value, QueryError> {
        if matches!(
            op.op,
            BinaryOperator::Eq
                | BinaryOperator::Ne
                | BinaryOperator::Lt
                | BinaryOperator::Le
                | BinaryOperator::Gt
                | BinaryOperator::Ge
                | BinaryOperator::Add
                | BinaryOperator::Sub
                | BinaryOperator::Mul
                | BinaryOperator::Div
                | BinaryOperator::Mod
        ) {
            use super::evaluation::is_untyped;
            match (is_untyped(&op.left), is_untyped(&op.right)) {
                (true, false) => {
                    if let Some(cast) = cast_untyped(left, right) {
                        return self.binary_op_on_values(op.op, &cast, right);
                    }
                }
                (false, true) => {
                    if let Some(cast) = cast_untyped(right, left) {
                        return self.binary_op_on_values(op.op, left, &cast);
                    }
                }
                _ => {}
            }
        }
        self.binary_op_on_values(op.op, left, right)
    }

    /// Whether `name` is in this row's `accounts` / `other_accounts` column,
    /// read off the transaction's account set without materializing the
    /// row's [`Value::StringSet`] (#2597); `None` for any other column.
    ///
    /// The answer [`Self::evaluate_column`] followed by `IN` gives: the same
    /// set, the same posting (a context with no posting reads an empty
    /// account, as there), and a string is never NULL, so no NULL rule
    /// applies. A context without the shared set (a FROM filter's) borrows
    /// the names from the transaction instead.
    fn txn_accounts_contain(column: &str, name: &str, ctx: &PostingContext) -> Option<bool> {
        use super::system_tables::TxnAccounts;
        let account = || {
            ctx.transaction
                .postings
                .get(ctx.posting_index)
                .map_or("", |p| p.account.as_ref())
        };
        match column {
            "accounts" => Some(ctx.txn_accounts.as_ref().map_or_else(
                || TxnAccounts::of(&ctx.transaction).contains(name),
                |set| set.contains(name),
            )),
            "other_accounts" => Some(ctx.txn_accounts.as_ref().map_or_else(
                || TxnAccounts::of(&ctx.transaction).others_contain(account(), name),
                |set| set.others_contain(account(), name),
            )),
            _ => None,
        }
    }

    /// Evaluate a unary operation.
    pub(super) fn evaluate_unary_op(
        &self,
        op: &UnaryOp,
        ctx: &PostingContext,
    ) -> Result<Value, QueryError> {
        let val = self.evaluate_expr(&op.operand, ctx)?;
        self.unary_op_on_value(op.op, &val)
    }

    /// Apply a unary operator to a value.
    pub(super) fn unary_op_on_value(
        &self,
        op: UnaryOperator,
        val: &Value,
    ) -> Result<Value, QueryError> {
        match op {
            UnaryOperator::Not => {
                let b = self.to_bool(val)?;
                Ok(Value::Boolean(!b))
            }
            UnaryOperator::Neg => match val {
                // NULL in, NULL out, as bean-query's null-safe `-` and our
                // own `neg()`: one posting with no cost failed the whole of
                // `SELECT -cost_number`.
                Value::Null => Ok(Value::Null),
                Value::Number(n) => Ok(Value::Number(-*n)),
                Value::Integer(i) => Ok(Value::Integer(-*i)),
                // A bool is an int to bean-query's `-` (#3583): `-TRUE` is -1.
                Value::Boolean(b) => Ok(Value::Integer(-i64::from(*b))),
                _ => Err(QueryError::Type(
                    "negation requires numeric value".to_string(),
                )),
            },
            UnaryOperator::IsNull => Ok(Value::Boolean(matches!(val, Value::Null))),
            UnaryOperator::IsNotNull => Ok(Value::Boolean(!matches!(val, Value::Null))),
        }
    }

    /// `value BETWEEN low AND high` on its evaluated operands, given their
    /// expressions `exprs`: the one entry every evaluation path takes.
    ///
    /// An untyped (metadata) operand is cast to the type of the first typed
    /// one ([`cast_untyped`]), as the comparisons `value >= low AND value <=
    /// high` it stands for cast it ([`Self::binary_op_on_operands`]). More
    /// lenient than bean-query, whose `_between` does no cast and refuses
    /// the query (`object BETWEEN int AND int`); see `refuse_between` in
    /// `evaluation.rs` and compatibility.md Q-31.
    pub(super) fn between_operands(
        &self,
        exprs: [&Expr; 3],
        value: &Value,
        low: &Value,
        high: &Value,
    ) -> Result<Value, QueryError> {
        use super::evaluation::is_untyped;
        let untyped = exprs.map(is_untyped);
        let values = [value, low, high];
        let target = (0..3)
            .find(|&i| !untyped[i] && !matches!(values[i], Value::Null))
            .map(|i| values[i]);
        if let Some(target) = target
            && untyped.contains(&true)
        {
            let cast = |i: usize| {
                if untyped[i] {
                    cast_untyped(values[i], target).unwrap_or_else(|| values[i].clone())
                } else {
                    values[i].clone()
                }
            };
            return self.between_values(&cast(0), &cast(1), &cast(2));
        }
        self.between_values(value, low, high)
    }

    /// `value BETWEEN low AND high`, the one definition every evaluation path
    /// calls (through [`Self::between_operands`]). NULL when any of the three is NULL, like the comparisons it
    /// stands for, so `WHERE cost_number BETWEEN 1 AND 2` drops a posting
    /// held without a cost instead of failing the query.
    pub(super) fn between_values(
        &self,
        value: &Value,
        low: &Value,
        high: &Value,
    ) -> Result<Value, QueryError> {
        if [value, low, high].iter().any(|v| matches!(v, Value::Null)) {
            return Ok(Value::Null);
        }
        let ge = self.compare_values(value, low, std::cmp::Ordering::is_ge)?;
        let le = self.compare_values(value, high, std::cmp::Ordering::is_le)?;
        match (ge, le) {
            (Value::Boolean(g), Value::Boolean(l)) => Ok(Value::Boolean(g && l)),
            _ => Err(QueryError::Type(
                "BETWEEN requires comparable values".to_string(),
            )),
        }
    }

    /// Check if two values are equal.
    ///
    /// Values of two types it has no arm for are not equal. A comparison
    /// whose operand types the query already names (`date = '2024-03-01'`)
    /// never gets here: `refuse_comparison` (in `evaluation.rs`) refuses it
    /// before any row is read, as bean-query does (#3507). What does is a pair
    /// whose types only the rows say (most function results), and `IN`, whose
    /// operands bean-query does not check either.
    pub(super) fn values_equal(&self, left: &Value, right: &Value) -> bool {
        // BQL treats NULL = NULL as TRUE
        match (left, right) {
            (Value::Null, Value::Null) => true,
            (Value::String(a), Value::String(b)) => a == b,
            (Value::Number(a), Value::Number(b)) => a == b,
            (Value::Integer(a), Value::Integer(b)) => a == b,
            (Value::Number(a), Value::Integer(b)) => *a == Decimal::from(*b),
            (Value::Integer(a), Value::Number(b)) => Decimal::from(*a) == *b,
            (Value::Date(a), Value::Date(b)) => a == b,
            (Value::Boolean(a), Value::Boolean(b)) => a == b,
            _ => false,
        }
    }

    /// Compare two values.
    pub(super) fn compare_values<F>(
        &self,
        left: &Value,
        right: &Value,
        pred: F,
    ) -> Result<Value, QueryError>
    where
        F: FnOnce(std::cmp::Ordering) -> bool,
    {
        let ord = match (left, right) {
            (Value::Number(a), Value::Number(b)) => a.cmp(b),
            (Value::Integer(a), Value::Integer(b)) => a.cmp(b),
            (Value::Number(a), Value::Integer(b)) => a.cmp(&Decimal::from(*b)),
            (Value::Integer(a), Value::Number(b)) => Decimal::from(*a).cmp(b),
            (Value::String(a), Value::String(b)) => a.cmp(b),
            (Value::Date(a), Value::Date(b)) => a.cmp(b),
            _ => return Err(QueryError::Type("cannot compare values".to_string())),
        };
        Ok(Value::Boolean(pred(ord)))
    }

    /// Check if left value is less than right value.
    ///
    /// One of THREE comparison paths in this file, which deliberately disagree
    /// about booleans. Anyone tempted to unify them should read this first:
    ///
    /// | function | used by | booleans |
    /// |---|---|---|
    /// | `compare_values` | the `<` `>` `<=` `>=` operators | rejected |
    /// | `value_less_than` | the `MIN`/`MAX` aggregates | ordered, `false < true` |
    /// | `compare_values_for_sort` | `ORDER BY` | ordered, and total |
    ///
    /// That is not drift, it is bean-query's shape. It answers
    /// `max(number > 0)` and sorts a boolean column, and refuses
    /// `(number > 0) < (number > 5)` with `operator "less(bool, bool)" not
    /// supported`. Collapsing the three would either accept a query it rejects
    /// or reject two it answers.
    ///
    /// On amounts, positions and inventories `value_less_than` delegates to
    /// `compare_values_for_sort`, so `MIN`/`MAX` are `ORDER BY`'s first and
    /// last values (#2447); `compare_values` still refuses them.
    ///
    /// `compare_values_for_sort` is also total where the other two are
    /// fallible: sorting cannot fail partway through a result set, so it
    /// orders NULL rather than erroring on it.
    pub(super) fn value_less_than(&self, left: &Value, right: &Value) -> Result<bool, QueryError> {
        let ord = match (left, right) {
            (Value::Number(a), Value::Number(b)) => a.cmp(b),
            (Value::Integer(a), Value::Integer(b)) => a.cmp(b),
            (Value::Number(a), Value::Integer(b)) => a.cmp(&Decimal::from(*b)),
            (Value::Integer(a), Value::Number(b)) => Decimal::from(*a).cmp(b),
            (Value::String(a), Value::String(b)) => a.cmp(b),
            (Value::Date(a), Value::Date(b)) => a.cmp(b),
            // `false < true`, so `MAX` over booleans is `any` and `MIN` is
            // `all` -- which is what bean-query gives, because Python's
            // `max`/`min` order bools that way and it does not special-case
            // them (#2183).
            //
            // Deliberately NOT added to `compare_values`, which backs the `<`
            // and `>` operators. bean-query REFUSES those on booleans:
            //
            //     SELECT (number > 0) < (number > 5) FROM #postings
            //     -> operator "less(bool, bool)" not supported
            //
            // so defining the order there would accept a query it rejects.
            // The order exists for the aggregates and stops there.
            (Value::Boolean(a), Value::Boolean(b)) => a.cmp(b),
            // Amounts, positions and inventories: DELEGATED to
            // `compare_values_for_sort`, so `MIN` and `MAX` are always the
            // first value `ORDER BY` gives ascending and descending (#2447)
            // and cannot drift from it. Values the order ties (lots that
            // differ only in date) keep input order, so with the strict
            // comparisons in the aggregates both return the first of them. They used to fail with "cannot compare values".
            //
            // MIN agrees with bean-query, except that positions inherit the
            // position order's own divergence (unlisted currencies ranked
            // alphabetically, not by name length). MAX deliberately does not
            // always agree: bean-query's `Max` updates on `value > cur`, and
            // beancount's `Amount` and `Position` are NamedTuples defining
            // only `__lt__`, so `>` falls back to plain tuple comparison,
            // NUMBER first. Over `5 EUR` and `3 USD` it answers `5 EUR` for
            // both MIN and MAX, while its own ORDER BY puts `5 EUR` first. We
            // answer MAX with the last value in ORDER BY's order, `3 USD`.
            // Within one currency the two rules agree. Documented in
            // docs/reference/compatibility.md section 15.
            (Value::Amount(_), Value::Amount(_))
            | (Value::Position(_), Value::Position(_))
            | (Value::Inventory(_), Value::Inventory(_)) => {
                self.compare_values_for_sort(left, right)
            }
            _ => return Err(QueryError::Type("cannot compare values".to_string())),
        };
        Ok(ord.is_lt())
    }

    /// Perform arithmetic operation.
    pub(super) fn arithmetic_op<F>(
        &self,
        left: &Value,
        right: &Value,
        op: F,
    ) -> Result<Value, QueryError>
    where
        F: FnOnce(Decimal, Decimal) -> Option<Decimal>,
    {
        let (a, b) = match (left, right) {
            (Value::Number(a), Value::Number(b)) => (*a, *b),
            (Value::Integer(a), Value::Integer(b)) => (Decimal::from(*a), Decimal::from(*b)),
            (Value::Number(a), Value::Integer(b)) => (*a, Decimal::from(*b)),
            (Value::Integer(a), Value::Number(b)) => (Decimal::from(*a), *b),
            // NULL propagates through arithmetic (SQL/beanquery semantics) —
            // e.g. `safediv(...) * 100` where the division yielded NULL.
            (Value::Null, _) | (_, Value::Null) => return Ok(Value::Null),
            _ => {
                return Err(QueryError::Type(
                    "arithmetic requires numeric values".to_string(),
                ));
            }
        };
        // `op` returns `None` for undefined results (e.g. division/modulo by
        // zero, where `checked_div`/`checked_rem` yield `None`). Match
        // beanquery, which produces NULL rather than raising — and crucially
        // avoid the underlying `rust_decimal` panic on `a / 0`.
        Ok(op(a, b).map_or(Value::Null, Value::Number))
    }

    /// Modulo (`%`) matching beanquery/Python semantics.
    ///
    /// Integers use Python's FLOORED modulo (the result's sign follows the
    /// divisor): `-5 % 3 == 1`, `5 % -3 == -1`. Decimal operands keep truncated
    /// remainder, which matches Python's `Decimal.__mod__`. A zero divisor
    /// yields NULL (consistent with division). The previous code applied
    /// `Decimal::checked_rem` to integers too, giving the truncated (wrong) sign.
    pub(super) fn modulo_op(&self, left: &Value, right: &Value) -> Result<Value, QueryError> {
        if let (Value::Integer(a), Value::Integer(b)) = (left, right) {
            let (a, b) = (*a, *b);
            if b == 0 {
                return Ok(Value::Null);
            }
            // `i64::MIN % -1` overflows the truncated remainder but is
            // mathematically 0 (every integer is divisible by -1), so map the
            // overflow case to 0.
            let Some(rem) = a.checked_rem(b) else {
                return Ok(Value::Integer(0));
            };
            // Floored modulo: when the truncated remainder's sign differs from
            // the divisor's, shift by the divisor. This `rem + b` cannot
            // overflow — in the differing-sign branch `|rem| < |b|`, so the sum
            // stays within range and takes the divisor's sign.
            let result = if rem != 0 && (rem < 0) != (b < 0) {
                rem + b
            } else {
                rem
            };
            return Ok(Value::Integer(result));
        }
        self.arithmetic_op(left, right, Decimal::checked_rem)
    }

    /// Convert a value to boolean using SQL/beanquery truthiness rules.
    ///
    /// Booleans pass through directly. NULL is false. Other types follow
    /// Python beanquery's implicit truthiness so that functions like
    /// `grep(pattern, text)` — which return the matched substring on success
    /// and NULL on failure — work in `WHERE` and as operands of `AND`/`OR`/
    /// `NOT` without an explicit comparison.
    ///
    /// - Strings: non-empty is true.
    /// - Integers / numbers: non-zero is true.
    /// - Sets / metadata / objects: non-empty is true.
    /// - Other structured types (Date, Amount, Position, …): always true.
    pub(super) fn to_bool(&self, val: &Value) -> Result<bool, QueryError> {
        Ok(match val {
            Value::Boolean(b) => *b,
            Value::Null => false,
            Value::String(s) => !s.is_empty(),
            Value::Integer(i) => *i != 0,
            Value::Number(n) => !n.is_zero(),
            Value::StringSet(s) | Value::StringList(s) => !s.is_empty(),
            Value::Set(s) => !s.is_empty(),
            Value::Metadata(m) => !m.is_empty(),
            Value::Object(o) | Value::TableMeta(o) => !o.is_empty(),
            // Date, Amount, Position, Inventory, Interval — present implies truthy.
            Value::Date(_)
            | Value::Amount(_)
            | Value::Position(_)
            | Value::Inventory(_)
            | Value::Interval(_) => true,
        })
    }

    /// Apply a binary operator to pre-evaluated values (for subquery context).
    /// `AND` and `OR`'s answer when the left operand decides it, so the
    /// right one is not evaluated, as bean-query's `EvalAnd` / `EvalOr` stop:
    /// `flag = 'P' AND narration ~ '\bx'` never matches the narration of a
    /// row whose flag is not `P`, and so cannot fail on it (#2656). The
    /// value is the one [`Self::binary_op_on_values`] would give.
    ///
    /// A NULL left operand decides `AND` too: `EvalAnd` returns NULL at the
    /// first NULL argument without looking further (#2828). It does not
    /// decide `OR`, which goes on to look for a TRUE.
    ///
    /// # Errors
    ///
    /// The left operand cannot be read as a truth value.
    pub(super) fn short_circuit(
        &self,
        op: BinaryOperator,
        left: &Value,
    ) -> Result<Option<Value>, QueryError> {
        Ok(match op {
            BinaryOperator::And if matches!(left, Value::Null) => Some(Value::Null),
            BinaryOperator::And if !self.to_bool(left)? => Some(Value::Boolean(false)),
            BinaryOperator::Or if self.to_bool(left)? => Some(Value::Boolean(true)),
            _ => None,
        })
    }

    /// Whether `left` is a member of `right`: the one definition of `IN`, which
    /// `NOT IN` negates. Neither operand is NULL here (`propagates_null`).
    ///
    /// bean-query evaluates `x IN y` as Python's `y.__contains__(x)`, so a
    /// mapping answers by KEY: `'note' IN meta` asks whether the posting has a
    /// `note` key. Every metadata value takes that path -- the posting `meta`
    /// ([`Value::Metadata`]) and `entry.meta` and the system tables' `meta`
    /// columns ([`Value::Object`]). Both fell through to the scalar arm below,
    /// which compared the key with the whole map and was always FALSE, so
    /// `'k' IN meta` matched nothing and `'k' NOT IN meta` matched every row,
    /// without an error (#2701).
    ///
    /// A [`Value::Object`] is also how the `entry` column is represented, so
    /// `'narration' IN entry` asks for a field name here, where bean-query
    /// searches a namedtuple's field VALUES. Nothing tests a transaction for a
    /// value that way; the metadata maps are what `IN` is written against.
    fn value_in(&self, left: &Value, right: &Value) -> Result<bool, QueryError> {
        match right {
            // A string set or list from a column: tags, links, other_accounts.
            Value::StringSet(set) | Value::StringList(set) => match left {
                Value::String(needle) => Ok(set.contains(needle)),
                _ => Err(QueryError::Type(
                    "IN/NOT IN requires string left operand for StringSet".to_string(),
                )),
            },
            // Generic set from a set literal: equal to any element.
            Value::Set(values) => Ok(values.iter().any(|v| self.values_equal(left, v))),
            // A mapping contains its keys, which are always strings, so a
            // key of any other type is simply absent, as in Python.
            Value::Metadata(meta) => Ok(matches!(left, Value::String(k) if meta.contains_key(k))),
            Value::Object(obj) | Value::TableMeta(obj) => {
                Ok(matches!(left, Value::String(k) if obj.contains_key(k)))
            }
            // Fall back to scalar equality so `x IN ('a')` ≡ `x = 'a'`
            // (issue #916). bean-query answers `contains` here too, which
            // for a string is a substring test.
            _ => Ok(self.values_equal(left, right)),
        }
    }

    pub(super) fn binary_op_on_values(
        &self,
        op: BinaryOperator,
        left: &Value,
        right: &Value,
    ) -> Result<Value, QueryError> {
        // A comparison with a NULL operand is NULL, not FALSE (#2213). The two
        // are not interchangeable: `COUNT` skips NULLs but counts every FALSE,
        // so `count(payee != '')` over payee-less rows answered 4 where it
        // should answer 0. Filtering is unaffected -- `to_bool(NULL)` is false,
        // so `WHERE` still drops the row. See `propagates_null` for which
        // operators this covers and which deliberately coerce instead.
        if propagates_null(op) && (matches!(left, Value::Null) || matches!(right, Value::Null)) {
            return Ok(Value::Null);
        }
        match op {
            BinaryOperator::Eq => Ok(Value::Boolean(self.values_equal(left, right))),
            BinaryOperator::Ne => Ok(Value::Boolean(!self.values_equal(left, right))),
            BinaryOperator::Lt => self.compare_values(left, right, std::cmp::Ordering::is_lt),
            BinaryOperator::Le => self.compare_values(left, right, std::cmp::Ordering::is_le),
            BinaryOperator::Gt => self.compare_values(left, right, std::cmp::Ordering::is_gt),
            BinaryOperator::Ge => self.compare_values(left, right, std::cmp::Ordering::is_ge),
            // bean-query's `EvalAnd` / `EvalOr` (beanquery 0.2.0), applied to
            // the two operands in order (#2828). AND: the first NULL makes it
            // NULL, the first false before any NULL makes it FALSE, so `NULL
            // AND FALSE` is NULL but `FALSE AND NULL` is FALSE. OR: any TRUE
            // makes it TRUE, else NULL if an operand was NULL, else FALSE.
            // Nesting (`(a AND b) AND c`) gives the same answer as beanquery's
            // flat argument list. This is not SQL's three-valued logic, where
            // `NULL AND FALSE` is FALSE; it is the engine we match.
            BinaryOperator::And => {
                for v in [left, right] {
                    if matches!(v, Value::Null) {
                        return Ok(Value::Null);
                    }
                    if !self.to_bool(v)? {
                        return Ok(Value::Boolean(false));
                    }
                }
                Ok(Value::Boolean(true))
            }
            BinaryOperator::Or => {
                let mut result = Value::Boolean(false);
                for v in [left, right] {
                    if matches!(v, Value::Null) {
                        result = Value::Null;
                    } else if self.to_bool(v)? {
                        return Ok(Value::Boolean(true));
                    }
                }
                Ok(result)
            }
            BinaryOperator::Regex => {
                // ~ operator: string matches regex pattern. A NULL operand
                // never reaches here -- `propagates_null` short-circuits it to
                // NULL above, which is what bean-query answers. This arm used
                // to return FALSE and claim that matched beancount; it did not.
                let s = match left {
                    Value::String(s) => s,
                    _ => {
                        return Err(QueryError::Type(
                            "regex requires string left operand".to_string(),
                        ));
                    }
                };
                let pattern = match right {
                    Value::String(p) => p,
                    _ => {
                        return Err(QueryError::Type(
                            "regex requires string pattern".to_string(),
                        ));
                    }
                };
                // bean-query: `re.search(pattern, s, re.IGNORECASE)`, the
                // pattern read with Python's grammar (#2656).
                let re = self.python_regex(pattern, super::RegexMode::SearchIgnoreCase)?;
                Ok(Value::Boolean(
                    re.is_match(s)
                        .map_err(|e| super::word_boundary_error(pattern, &e))?,
                ))
            }
            BinaryOperator::In => Ok(Value::Boolean(self.value_in(left, right)?)),
            BinaryOperator::NotRegex => {
                // !~ operator: string does not match regex pattern. As with
                // `~`, a NULL operand is short-circuited to NULL above and
                // never reaches this arm.
                let s = match left {
                    Value::String(s) => s,
                    _ => {
                        return Err(QueryError::Type(
                            "!~ requires string left operand".to_string(),
                        ));
                    }
                };
                let pattern = match right {
                    Value::String(p) => p,
                    _ => {
                        return Err(QueryError::Type("!~ requires string pattern".to_string()));
                    }
                };
                let re = self.python_regex(pattern, super::RegexMode::SearchIgnoreCase)?;
                Ok(Value::Boolean(
                    !re.is_match(s)
                        .map_err(|e| super::word_boundary_error(pattern, &e))?,
                ))
            }
            BinaryOperator::NotIn => Ok(Value::Boolean(!self.value_in(left, right)?)),
            BinaryOperator::Add => {
                // Handle date + interval
                match (left, right) {
                    (Value::Interval(a), Value::Interval(b)) => interval_sum(a, b, false),
                    (Value::Date(d), Value::Interval(i)) | (Value::Interval(i), Value::Date(d)) => {
                        i.add_to_date(*d)
                            .map(Value::Date)
                            .ok_or_else(|| QueryError::Evaluation("date overflow".to_string()))
                    }
                    // A plain number on either side of `+` is a count of days
                    // (#2324): `2026-07-01 + 365` and `365 + 2026-07-01` both
                    // give 2027-07-01, as bean-query does. `interval(365,
                    // 'day')` remains the explicit spelling of the same shift.
                    (Value::Date(d), other) | (other, Value::Date(d)) => {
                        date_plus_days(*d, other, false).unwrap_or_else(|| {
                            self.arithmetic_op(
                                left,
                                right,
                                rustledger_core::checked_add_python_scale,
                            )
                        })
                    }
                    // Checked so a value-range overflow yields NULL (like
                    // div-by-zero — see `arithmetic_op`) instead of panicking;
                    // `rust_decimal` panics on raw `+`/`-`/`*` overflow.
                    //
                    // Python scale semantics, so `0.00 + 1` is `1.00` as
                    // bean-query renders it, not `1` — the same rule SUM
                    // accumulates by. See `rustledger_core::add_python_scale`.
                    (Value::Integer(a), Value::Integer(b)) => Ok(integer_result(a.checked_add(*b))),
                    // bean-query's `add(str, str)` joins them (#3583); this
                    // failed with "arithmetic requires numeric values".
                    (Value::String(a), Value::String(b)) => Ok(Value::String(format!("{a}{b}"))),
                    _ => self.arithmetic_op(left, right, rustledger_core::checked_add_python_scale),
                }
            }
            BinaryOperator::Sub => {
                // Handle date - interval
                match (left, right) {
                    // bean-query types this `date` (its registry's
                    // `sub(relativedelta, relativedelta)`), though the value
                    // is an interval; so is it here.
                    (Value::Interval(a), Value::Interval(b)) => interval_sum(a, b, true),
                    (Value::Date(d), Value::Interval(i)) => {
                        let neg_count = i.count.checked_neg().ok_or_else(|| {
                            QueryError::Evaluation("interval count overflow".to_string())
                        })?;
                        let neg_interval = Interval::new(neg_count, i.unit);
                        neg_interval
                            .add_to_date(*d)
                            .map(Value::Date)
                            .ok_or_else(|| QueryError::Evaluation("date overflow".to_string()))
                    }
                    // `date - date` is the count of days between them -- the
                    // same answer `date_diff` gives, computed the same way so
                    // the two cannot drift -- and `date - n` shifts back
                    // (#2324). `n - date` stays an error, as in bean-query.
                    (Value::Date(a), Value::Date(b)) => Ok(Value::Integer(i64::from(
                        a.since(*b).unwrap_or_default().get_days(),
                    ))),
                    (Value::Date(d), other) => {
                        date_plus_days(*d, other, true).unwrap_or_else(|| {
                            self.arithmetic_op(
                                left,
                                right,
                                rustledger_core::checked_sub_python_scale,
                            )
                        })
                    }
                    (Value::Integer(a), Value::Integer(b)) => Ok(integer_result(a.checked_sub(*b))),
                    _ => self.arithmetic_op(left, right, rustledger_core::checked_sub_python_scale),
                }
            }
            // Python's scale on a zero product, as `+` and `-` above: `0.00 * 2`
            // is `0.00` in bean-query, where `checked_mul` gives `0`.
            BinaryOperator::Mul => match (left, right) {
                (Value::Integer(a), Value::Integer(b)) => Ok(integer_result(a.checked_mul(*b))),
                _ => self.arithmetic_op(left, right, rustledger_core::checked_mul_python_scale),
            },
            // Python's ideal-exponent rule, same as AVG — see
            // `rustledger_core::checked_div_python_scale`. Unlike `avg`, this
            // operator DOES exist in bean-query, so the divergence was
            // user-visible on both sides: `0.00 / 4` rendered `0` against its
            // `0.00`, and `7 / 2` rendered `3.50` against its `3.5`.
            BinaryOperator::Div => {
                self.arithmetic_op(left, right, rustledger_core::checked_div_python_scale)
            }
            BinaryOperator::Mod => self.modulo_op(left, right),
        }
    }

    /// ORDER BY's order for amounts: currency, then number, as beancount's
    /// `amount.sortkey` orders them (#2445).
    fn amount_order(a: &Amount, b: &Amount) -> std::cmp::Ordering {
        a.currency
            .as_str()
            .cmp(b.currency.as_str())
            .then_with(|| a.number.cmp(&b.number))
    }

    /// ORDER BY's order for positions: units currency, then cost number,
    /// cost currency, and units number, a position with no cost counting as
    /// cost `0` in `""`. That is beancount's `Position.sortkey`, whose first
    /// key ranks the units currency: `USD`, `EUR`, `JPY`, `CAD`, `GBP`,
    /// `AUD`, `NZD`, `CHF` first, in that order, so an operating currency sorts
    /// before the commodities held against it. It ranks every other currency
    /// by the LENGTH of its name, though its comment says alphabetical, so all
    /// other currencies of one length tie and their positions interleave by
    /// cost: `GLD` and `VHT` lots mixed. Those sort alphabetically here, a
    /// deliberate divergence (#2445).
    pub(super) fn position_order(a: &Position, b: &Position) -> std::cmp::Ordering {
        fn cost(p: &Position) -> (Decimal, &str) {
            p.cost
                .as_ref()
                .map_or((Decimal::ZERO, ""), |c| (c.number, c.currency.as_str()))
        }
        /// beancount's `CURRENCY_ORDER`, then the rest alphabetically.
        fn rank(currency: &str) -> (usize, &str) {
            const LISTED: [&str; 8] = ["USD", "EUR", "JPY", "CAD", "GBP", "AUD", "NZD", "CHF"];
            LISTED
                .iter()
                .position(|listed| *listed == currency)
                .map_or((LISTED.len(), currency), |i| (i, ""))
        }
        rank(a.units.currency.as_str())
            .cmp(&rank(b.units.currency.as_str()))
            .then_with(|| cost(a).cmp(&cost(b)))
            .then_with(|| a.units.number.cmp(&b.units.number))
    }

    /// ORDER BY's order for inventories: each one's positions sorted in the
    /// position order, then compared in turn, a shorter list that agrees so
    /// far sorting first (so an empty inventory sorts first). That is
    /// beancount's `Inventory.__lt__`, `sorted(self) < sorted(other)`, with
    /// this file's position order. It compared their FIRST positions, in the
    /// order the ledger added them, so a group's place depended on which of
    /// its lots came first in the ledger (#2445).
    fn inventory_order(
        a: &rustledger_core::Inventory,
        b: &rustledger_core::Inventory,
    ) -> std::cmp::Ordering {
        Self::position_lists_order(&Self::sorted_positions(a), &Self::sorted_positions(b))
    }

    /// An inventory's positions in the position order, leaving out those of
    /// zero units: an inventory keeps a cost-less position that nets to zero
    /// (#2378), which holds nothing, and beancount has none to sort.
    pub(super) fn sorted_positions(inv: &rustledger_core::Inventory) -> Vec<&Position> {
        let mut positions: Vec<&Position> = inv
            .positions()
            .filter(|p| !p.units.number.is_zero())
            .collect();
        positions.sort_by(|x, y| Self::position_order(x, y));
        positions
    }

    /// Two sorted position lists compared in turn, a shorter list that agrees
    /// so far sorting first: the inventory order, over positions sorted once.
    pub(super) fn position_lists_order<P: std::borrow::Borrow<Position>>(
        a: &[P],
        b: &[P],
    ) -> std::cmp::Ordering {
        a.iter()
            .zip(b)
            .map(|(x, y)| Self::position_order(x.borrow(), y.borrow()))
            .find(|ord| ord.is_ne())
            .unwrap_or_else(|| a.len().cmp(&b.len()))
    }

    /// Compare two values for sorting purposes.
    pub(super) fn compare_values_for_sort(
        &self,
        left: &Value,
        right: &Value,
    ) -> std::cmp::Ordering {
        match (left, right) {
            // NULL sorts as the smallest value, matching beanquery: ORDER BY ...
            // ASC places NULLs first, DESC (via the caller's `.reverse()`) places
            // them last. (`SELECT payee ORDER BY payee` on a payee-less txn now
            // matches bean-query.)
            (Value::Null, Value::Null) => std::cmp::Ordering::Equal,
            (Value::Null, _) => std::cmp::Ordering::Less,
            (_, Value::Null) => std::cmp::Ordering::Greater,
            (Value::Number(a), Value::Number(b)) => a.cmp(b),
            (Value::Integer(a), Value::Integer(b)) => a.cmp(b),
            (Value::Number(a), Value::Integer(b)) => a.cmp(&Decimal::from(*b)),
            (Value::Integer(a), Value::Number(b)) => Decimal::from(*a).cmp(b),
            (Value::String(a), Value::String(b)) => a.cmp(b),
            (Value::Date(a), Value::Date(b)) => a.cmp(b),
            (Value::Boolean(a), Value::Boolean(b)) => a.cmp(b),
            // Amounts by currency, then number: beancount's `amount.sortkey`,
            // and so bean-query's ORDER BY. By number alone, `5 USD` and
            // `5 EUR` compared equal and one currency's values scattered
            // through another's (#2445).
            (Value::Amount(a), Value::Amount(b)) => Self::amount_order(a, b),
            (Value::Position(a), Value::Position(b)) => Self::position_order(a, b),
            (Value::Inventory(a), Value::Inventory(b)) => Self::inventory_order(a, b),
            // `other_accounts`, a Python list in bean-query: lists compare
            // element by element, a list that is a prefix of another first
            // (#3592). Python orders frozensets by inclusion, not totally,
            // so a `StringSet` stays unordered.
            (Value::StringList(a), Value::StringList(b)) => a.cmp(b),
            // Compare intervals by approximate days
            (Value::Interval(a), Value::Interval(b)) => a.to_approx_days().cmp(&b.to_approx_days()),
            _ => std::cmp::Ordering::Equal, // Can't compare other types
        }
    }
}
