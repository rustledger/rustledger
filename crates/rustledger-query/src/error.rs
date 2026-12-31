//! BQL error types.

use thiserror::Error;

/// Error returned when parsing a BQL query fails.
#[derive(Debug, Error)]
#[error("syntax error at position {position}: {kind}")]
pub struct ParseError {
    /// The kind of error.
    pub kind: ParseErrorKind,
    /// Position in the input where the error occurred.
    pub position: usize,
}

/// The kind of parse error.
#[derive(Debug, Error)]
pub enum ParseErrorKind {
    /// Unexpected end of input.
    #[error("unexpected end of input")]
    UnexpectedEof,
    /// Syntax error with details.
    #[error("{0}")]
    SyntaxError(String),
}

impl ParseError {
    /// Create a new parse error.
    pub const fn new(kind: ParseErrorKind, position: usize) -> Self {
        Self { kind, position }
    }
}

/// Error returned when executing a query fails.
///
/// Marked `#[non_exhaustive]` so adding new variants doesn't break
/// downstream consumers that match exhaustively.
#[derive(Debug, Error)]
#[non_exhaustive]
pub enum QueryError {
    /// Parse error.
    ///
    /// The message names the parse error, so it is not also the `source()`:
    /// a `{:#}` chain would print it twice (#2574). `From` is implemented by
    /// hand below for the same reason (`#[from]` implies `#[source]`).
    #[error("parse error: {0}")]
    Parse(ParseError),
    /// Type error (incompatible types in operation).
    #[error("type error: {0}")]
    Type(String),
    /// Unknown column name.
    #[error("column '{0}' not found")]
    UnknownColumn(String),
    /// A function call that matches no signature: an unknown name, or a
    /// known one with arguments of a number or types it does not take.
    ///
    /// Holds the call as bean-query names it, the function's name
    /// lower-cased and its arguments' types: `length(bool, bool)`, `sum(*)`.
    /// Bean-query message: `no function matches "length(bool, bool)" name
    /// and argument types`. Same wording reused for upstream parity.
    #[error("no function matches \"{0}\" name and argument types")]
    UnknownFunction(String),
    /// Invalid function arguments that are not refused as a call matching
    /// no signature ([`Self::UnknownFunction`]): a value of a type the
    /// function takes but cannot use (`interval(1, 'fortnight')`), or a
    /// wrong argument count of a window function, an rledger extension.
    #[error("invalid arguments for function {0}: {1}")]
    InvalidArguments(String, String),
    /// Aggregation error.
    #[error("aggregation error: {0}")]
    Aggregation(String),
    /// Evaluation error.
    #[error("evaluation error: {0}")]
    Evaluation(String),
    /// PIVOT BY clause does not have exactly two columns.
    ///
    /// Matches bean-query's compiler check (`_compile_pivot_by` in
    /// `beanquery/compiler.py`). The first column is the pivot value
    /// (whose values become new column headers); the second is the
    /// GROUP BY column to keep as the row key.
    #[error("PIVOT BY requires exactly two columns, got {0}")]
    PivotWrongArity(usize),
    /// PIVOT BY's two columns refer to the same target.
    ///
    /// Bean-query message: `the two PIVOT BY columns cannot be the
    /// same column`. Same wording reused for upstream parity.
    #[error("the two PIVOT BY columns cannot be the same column")]
    PivotSameColumn,
    /// A PIVOT BY column index is not one of the SELECT columns (1-based):
    /// `0`, or more than there are.
    ///
    /// Bean-query message: `invalid PIVOT BY column index {n}`. Same
    /// wording reused for upstream parity.
    #[error("invalid PIVOT BY column index {0}")]
    PivotInvalidIndex(String),
    /// PIVOT BY's second column isn't in the GROUP BY clause.
    ///
    /// The second pivot column has to be a GROUP BY key — otherwise
    /// the pivot output rows wouldn't have a stable identity. Bean-
    /// query message: `the second PIVOT BY column must be a GROUP BY
    /// column`.
    #[error("the second PIVOT BY column must be a GROUP BY column")]
    PivotSecondNotInGroupBy,
    /// PIVOT BY used on a query with no `GROUP BY` clause.
    ///
    /// Implicit grouping (a SELECT with aggregates but no GROUP BY)
    /// produces a single row whose key is undefined; PIVOT BY's second
    /// column has nothing meaningful to refer to. Distinct from
    /// `PivotSecondNotInGroupBy` (which is for "GROUP BY exists but the
    /// key column isn't in it").
    #[error("PIVOT BY requires an explicit GROUP BY clause")]
    PivotWithoutGroupBy,
    /// A GROUP BY index is not one of the SELECT columns (1-based): `0`, or
    /// more than there are.
    ///
    /// Bean-query message: `invalid GROUP-BY column index {n}`. Same
    /// wording reused for upstream parity.
    #[error("invalid GROUP-BY column index {0}")]
    GroupByInvalidIndex(String),
    /// An ORDER BY index is not one of the SELECT columns (1-based): `0`, or
    /// more than there are.
    ///
    /// Bean-query message: `invalid ORDER-BY column index {n}`. Same
    /// wording reused for upstream parity (#3574).
    #[error("invalid ORDER-BY column index {0}")]
    OrderByInvalidIndex(String),
    /// An aggregate query computes a non-aggregate expression that is not
    /// one of its groups, so the expression has no one value per group: a
    /// SELECT column, or an ORDER BY expression, missing from GROUP BY
    /// (#3570).
    ///
    /// Holds the name of each target missing, in SELECT order: its header,
    /// or `None` for an ORDER BY expression that is no SELECT column, as
    /// bean-query names an invisible target. Bean-query message: `all
    /// non-aggregates must be covered by GROUP-BY clause in aggregate query:
    /// the following targets are missing: "date","None"`. Same wording
    /// reused for upstream parity.
    #[error(
        "all non-aggregates must be covered by GROUP-BY clause in aggregate query: the following targets are missing: {}",
        quoted_list(.0)
    )]
    GroupByMissingTargets(Vec<String>),
    /// A comparison between two types no operator compares, known from the
    /// query alone: `date = '2024-03-01'`, `year = '2024'`, `number < 'x'`
    /// (#3507), or two of a type with no comparison, such as `bool` or
    /// `amount`; or an arithmetic operation on types it has no signature
    /// for: `TRUE + 1`, `number + NULL`, `units(position) * 2` (#3583).
    ///
    /// Holds bean-query's name of the operator (`equal`, `notequal`,
    /// `less`, `lesseq`, `greater`, `greatereq`, `add`, `sub`, `mul`,
    /// `div`, `mod`) and of each operand's type.
    /// Bean-query message: `operator "equal(date, str)" not supported`. Same
    /// wording reused for upstream parity.
    #[error("operator \"{op}({left}, {right})\" not supported")]
    OperatorNotSupported {
        /// The operator, as bean-query names it.
        op: String,
        /// The left operand's type.
        left: String,
        /// The right operand's type.
        right: String,
    },
    /// A unary operator applied to a type it has no signature for, known
    /// from the query alone: `-'x'`, `-NULL`, `-meta('n')` (#3583).
    ///
    /// Holds bean-query's name of the operator (`neg`) and of the operand's
    /// type. Bean-query message: `operator "neg(str)" not supported`. Same
    /// wording reused for upstream parity.
    #[error("operator \"{op}({operand})\" not supported")]
    UnaryOperatorNotSupported {
        /// The operator, as bean-query names it.
        op: String,
        /// The operand's type.
        operand: String,
    },
    /// A `BETWEEN` whose three operands are not all numbers, all dates or
    /// all strings, known from the query alone: `date BETWEEN '2024-01-01'
    /// AND '2024-12-31'`.
    ///
    /// Holds each operand's type. Bean-query message: `operator "date
    /// BETWEEN str AND str" not supported`. Same wording reused for upstream
    /// parity.
    #[error("operator \"{value} BETWEEN {low} AND {high}\" not supported")]
    BetweenNotSupported {
        /// The tested value's type.
        value: String,
        /// The lower bound's type.
        low: String,
        /// The upper bound's type.
        high: String,
    },
}

/// `names` each in double quotes, comma-separated, as bean-query lists them.
fn quoted_list(names: &[String]) -> String {
    names
        .iter()
        .map(|n| format!("\"{n}\""))
        .collect::<Vec<_>>()
        .join(",")
}

impl From<ParseError> for QueryError {
    fn from(e: ParseError) -> Self {
        Self::Parse(e)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The `{:#}`-style chain: the message, then each `source()` in turn.
    fn chain(e: &dyn std::error::Error) -> String {
        let mut out = e.to_string();
        let mut cur = e.source();
        while let Some(s) = cur {
            out.push_str(": ");
            out.push_str(&s.to_string());
            cur = s.source();
        }
        out
    }

    /// #2574: `QueryError::Parse` names the parse error in its message and
    /// used to return it from `source()` as well, so a `{:#}` chain printed
    /// it twice.
    #[test]
    fn parse_error_names_its_cause_once_2574() {
        let inner = ParseError::new(ParseErrorKind::SyntaxError("INNER-TEXT".into()), 7);
        let e = QueryError::from(inner);
        let chained = chain(&e);
        assert_eq!(chained, e.to_string(), "the message is the whole chain");
        assert_eq!(chained.matches("INNER-TEXT").count(), 1, "{chained}");
        assert_eq!(
            chained,
            "parse error: syntax error at position 7: INNER-TEXT"
        );
    }
}
