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
    /// Unknown function name.
    #[error("no function matches \"{0}\"")]
    UnknownFunction(String),
    /// Invalid function arguments.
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
