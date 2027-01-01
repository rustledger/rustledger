//! The static type of every BQL function's result (#3581).
//!
//! bean-query 0.2.0 registers each function with the types it takes and the
//! type it gives (`query_env.py`: `@function(intypes, outtype)`, and the
//! `aggregator` and `GetItem` classes), and its compiler picks the
//! signature matching its arguments' types before any row is read
//! (`types.function_lookup`). [`FUNCTIONS`] is that registry here: the one
//! list the compile-time checks ([`super::evaluation::check_static_types`])
//! and the metadata cast ([`super::evaluation::is_untyped`]) read a call's
//! type from, and [`function_type`] resolves a call against it the way
//! bean-query does.
//!
//! Every function rledger shares with bean-query has bean-query's
//! signatures here, in its order and with its types; rledger's own
//! functions and the argument types only rledger accepts are added with the
//! type rledger gives them. `test_function_signatures_match_beanquery`
//! checks the first against a snapshot of bean-query's registry
//! (`beanquery_functions.txt`, written by
//! `scripts/gen-beanquery-function-signatures.py`), and that every function
//! the evaluator dispatches has an entry, so a function added without a
//! type fails it.

/// The type of a call's result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Returns {
    /// Always this type, in bean-query's names (`str`, `int`, `decimal`,
    /// `amount`, `object` for an untyped metadata value, ...).
    Type(&'static str),
    /// The type of the argument at this index: `first(x)` is `x`'s type,
    /// and `sum(x)` of an `int` or a `decimal` too (bean-query's `SumInt`
    /// and `SumDecimal` take their operand's `dtype`).
    Argument(usize),
    /// `coalesce`: any number of arguments, all of one type, which is the
    /// result's. bean-query compiles it apart from the registry and refuses
    /// arguments of different types (`compiler.py`, `_function`).
    Uniform,
    /// No result: rledger refuses a call matching this signature, though a
    /// later one would take its arguments' [`bases`]. `avg(bool)`: a `bool`
    /// is an `int`, but rledger's `avg` (bean-query has none) averages
    /// numbers only and refuses a boolean.
    Refused,
}

/// One signature of a function: its name (lower case), the types of its
/// arguments, and the type of its result.
///
/// An argument type is a type name, `any` for any type (bean-query's
/// `types.Any`), or `*` for `count(*)`. A last argument [`REPEATED`] says
/// the one before it may be repeated: `joinstr(any, ...)` takes one or more
/// arguments of any type. A [`Returns::Uniform`] signature lists no
/// arguments: it takes any number.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Signature {
    pub(super) name: &'static str,
    pub(super) args: &'static [&'static str],
    pub(super) returns: Returns,
}

/// The last argument type of a signature taking any number of the type
/// before it ([`Signature`]).
const REPEATED: &str = "...";

impl Signature {
    /// Whether this signature takes `count` arguments by its argument
    /// types: a [`Returns::Uniform`] one, which lists none, takes none.
    fn takes(&self, count: usize) -> bool {
        match self.args {
            [fixed @ .., last] if *last == REPEATED => count >= fixed.len(),
            args => args.len() == count,
        }
    }

    /// The type of the argument at `index`, `None` past the last argument
    /// it takes.
    fn arg(&self, index: usize) -> Option<&'static str> {
        match self.args {
            [fixed @ .., repeated, last] if *last == REPEATED => {
                Some(fixed.get(index).copied().unwrap_or(repeated))
            }
            args => args.get(index).copied(),
        }
    }
}

const fn sig(name: &'static str, args: &'static [&'static str], ty: &'static str) -> Signature {
    Signature {
        name,
        args,
        returns: Returns::Type(ty),
    }
}

/// A signature rledger refuses ([`Returns::Refused`]).
const fn refused(name: &'static str, args: &'static [&'static str]) -> Signature {
    Signature {
        name,
        args,
        returns: Returns::Refused,
    }
}

/// A signature whose result has the type of its first argument.
const fn first_arg(name: &'static str, args: &'static [&'static str]) -> Signature {
    Signature {
        name,
        args,
        returns: Returns::Argument(0),
    }
}

/// Every signature of every BQL function rledger evaluates.
///
/// bean-query's own, as its registry lists them (one function's signatures
/// in its registration order, which decides which one an argument matching
/// two of them takes), then, marked, what rledger adds. Window functions
/// (`row_number() OVER ...`) are not calls of this kind and are not here.
pub(super) const FUNCTIONS: &[Signature] = &[
    sig("abs", &["inventory"], "inventory"),
    sig("abs", &["position"], "position"),
    sig("abs", &["decimal"], "decimal"),
    // rledger: an integer stays one.
    sig("abs", &["int"], "int"),
    sig("account_sortkey", &["str"], "str"),
    sig("any_meta", &["str"], "object"),
    sig("bool", &["any"], "bool"),
    sig("close_date", &["str"], "date"),
    sig("commodity", &["amount"], "str"),
    sig("commodity_meta", &["str", "str"], "object"),
    sig("commodity_meta", &["str"], "dict"),
    sig("convert", &["amount", "str", "date"], "amount"),
    sig("convert", &["amount", "str"], "amount"),
    sig("convert", &["position", "str", "date"], "amount"),
    sig("convert", &["position", "str"], "amount"),
    sig("convert", &["inventory", "str", "date"], "inventory"),
    sig("convert", &["inventory", "str"], "inventory"),
    // rledger: a number is an amount in the target currency, and a string
    // is read as one, `convert('100 USD', 'EUR')` (#1179).
    sig("convert", &["decimal", "str", "date"], "amount"),
    sig("convert", &["decimal", "str"], "amount"),
    sig("convert", &["str", "str", "date"], "amount"),
    sig("convert", &["str", "str"], "amount"),
    sig("cost", &["position"], "amount"),
    sig("cost", &["inventory"], "inventory"),
    // rledger: an amount is its own cost.
    sig("cost", &["amount"], "amount"),
    sig("count", &["*"], "int"),
    sig("count", &["any"], "int"),
    // rledger: `count()` counts the rows, as `count(*)` does.
    sig("count", &[], "int"),
    sig("currency", &["amount"], "str"),
    // rledger: of a position, its units' currency; of an inventory, the
    // first held position's (#2821, compatibility.md Q-38).
    sig("currency", &["position"], "str"),
    sig("currency", &["inventory"], "str"),
    sig("currency_meta", &["str", "str"], "object"),
    sig("currency_meta", &["str"], "dict"),
    sig("date", &["object"], "date"),
    sig("date", &["str"], "date"),
    sig("date", &["date"], "date"),
    sig("date", &["int", "int", "int"], "date"),
    sig("date_add", &["date", "int"], "date"),
    // rledger: a whole-valued decimal is a count of days, as for `date +
    // n` (#2324, compatibility.md Q-5), and an interval is added as `date +
    // interval` adds it.
    sig("date_add", &["date", "decimal"], "date"),
    sig("date_add", &["date", "relativedelta"], "date"),
    sig("date_bin", &["relativedelta", "date", "date"], "date"),
    sig("date_bin", &["str", "date", "date"], "date"),
    // rledger: an integer stride is a count of days (#3599, Q-41), but not
    // a boolean one.
    refused("date_bin", &["bool", "date", "date"]),
    sig("date_bin", &["int", "date", "date"], "date"),
    sig("date_diff", &["date", "date"], "int"),
    sig("date_part", &["str", "date"], "int"),
    sig("date_trunc", &["str", "date"], "date"),
    sig("day", &["date"], "int"),
    sig("decimal", &["object"], "decimal"),
    sig("decimal", &["str"], "decimal"),
    sig("decimal", &["bool"], "decimal"),
    sig("decimal", &["int"], "decimal"),
    sig("decimal", &["decimal"], "decimal"),
    sig("empty", &["inventory"], "bool"),
    sig("entry_meta", &["str"], "object"),
    sig("filter_currency", &["position", "str"], "position"),
    sig("filter_currency", &["inventory", "str"], "inventory"),
    sig("findfirst", &["str", "set"], "str"),
    first_arg("first", &["any"]),
    sig("getitem", &["dict", "str"], "object"),
    sig("getitem", &["dict", "str", "any"], "object"),
    sig("getprice", &["str", "str", "date"], "decimal"),
    sig("getprice", &["str", "str"], "decimal"),
    sig("grep", &["str", "str"], "str"),
    sig("grepn", &["str", "str", "int"], "str"),
    sig("has_account", &["str"], "bool"),
    sig("int", &["object"], "int"),
    sig("int", &["str"], "int"),
    sig("int", &["decimal"], "int"),
    sig("int", &["bool"], "int"),
    sig("int", &["int"], "int"),
    sig("interval", &["str"], "relativedelta"),
    // rledger's own `interval(count, unit)` (compatibility.md Q-33).
    sig("interval", &["int", "str"], "relativedelta"),
    // rledger: of a whole-valued decimal count too.
    sig("interval", &["decimal", "str"], "relativedelta"),
    sig("joinstr", &["set"], "str"),
    // rledger: one value or several, of any type, each NULL skipped (Q-40).
    sig("joinstr", &["any", REPEATED], "str"),
    first_arg("last", &["any"]),
    sig("leaf", &["str"], "str"),
    sig("length", &["str"], "int"),
    sig("length", &["set"], "int"),
    sig("length", &["list"], "int"),
    sig("lower", &["str"], "str"),
    first_arg("max", &["any"]),
    sig("maxwidth", &["str", "int"], "str"),
    sig("meta", &["str"], "object"),
    first_arg("min", &["any"]),
    sig("month", &["date"], "int"),
    sig("neg", &["inventory"], "inventory"),
    sig("neg", &["position"], "position"),
    sig("neg", &["amount"], "amount"),
    sig("neg", &["decimal"], "decimal"),
    // rledger: an integer stays one.
    sig("neg", &["int"], "int"),
    sig("number", &["amount"], "decimal"),
    // rledger: of a position, its units' number; of an inventory, the total
    // when it holds one currency (#2821, Q-38).
    sig("number", &["position"], "decimal"),
    sig("number", &["inventory"], "decimal"),
    sig("only", &["str", "inventory"], "amount"),
    sig("open_date", &["str"], "date"),
    sig("open_meta", &["str", "str"], "object"),
    sig("open_meta", &["str"], "dict"),
    sig("parent", &["str"], "str"),
    sig("parse_date", &["str", "str"], "date"),
    sig("parse_date", &["str"], "date"),
    sig("possign", &["inventory", "str"], "inventory"),
    sig("possign", &["position", "str"], "position"),
    sig("possign", &["amount", "str"], "amount"),
    sig("possign", &["decimal", "str"], "decimal"),
    // rledger: an integer, as a decimal (#944, Q-41); not a boolean, which
    // the evaluator refuses though a `bool` is an `int`.
    refused("possign", &["bool", "str"]),
    sig("possign", &["int", "str"], "decimal"),
    sig("quarter", &["date"], "str"),
    sig("repr", &["any"], "str"),
    sig("root", &["str", "int"], "str"),
    sig("root", &["str"], "str"),
    sig("round", &["int", "int"], "int"),
    sig("round", &["int"], "int"),
    sig("round", &["decimal", "int"], "decimal"),
    sig("round", &["decimal"], "decimal"),
    sig("safediv", &["decimal", "int"], "decimal"),
    sig("safediv", &["decimal", "decimal"], "decimal"),
    // rledger: an integer dividend too (Q-41), but not a boolean one.
    refused("safediv", &["bool", "any"]),
    sig("safediv", &["int", "int"], "decimal"),
    sig("safediv", &["int", "decimal"], "decimal"),
    sig("splitcomp", &["str", "str", "int"], "str"),
    sig("str", &["any"], "str"),
    sig("subst", &["str", "str", "str"], "str"),
    sig("substr", &["str", "int", "int"], "str"),
    // rledger: the end is optional.
    sig("substr", &["str", "int"], "str"),
    // rledger: the sum of booleans is their count of TRUE, an integer
    // (#2214). bean-query takes a `bool` as an `int` here, and so types the
    // sum `bool`, its operand's type, though the value it computes is an
    // integer; this signature, ahead of the `int` one, types it by its value.
    sig("sum", &["bool"], "int"),
    first_arg("sum", &["int"]),
    first_arg("sum", &["decimal"]),
    sig("sum", &["amount"], "inventory"),
    sig("sum", &["position"], "inventory"),
    sig("sum", &["inventory"], "inventory"),
    sig("today", &[], "date"),
    sig("units", &["position"], "amount"),
    sig("units", &["inventory"], "inventory"),
    // rledger: an amount is its own units.
    sig("units", &["amount"], "amount"),
    sig("upper", &["str"], "str"),
    sig("value", &["position", "date"], "amount"),
    sig("value", &["position"], "amount"),
    sig("value", &["inventory", "date"], "inventory"),
    sig("value", &["inventory"], "inventory"),
    // rledger: the second argument may name the currency to value in.
    sig("value", &["position", "str"], "amount"),
    sig("value", &["inventory", "str"], "inventory"),
    sig("weekday", &["date"], "str"),
    sig("year", &["date"], "int"),
    sig("yearmonth", &["date"], "date"),
    // rledger's own functions, which bean-query does not have.
    sig("account_depth", &["str"], "int"),
    // A boolean is refused, though a `bool` is an `int`: the evaluator
    // averages numbers only.
    refused("avg", &["bool"]),
    sig("avg", &["int"], "decimal"),
    sig("avg", &["decimal"], "decimal"),
    Signature {
        name: "coalesce",
        args: &[],
        returns: Returns::Uniform,
    },
    sig("endswith", &["str", "str"], "bool"),
    sig("get", &["dict", "str"], "object"),
    sig("get", &["dict", "str", "any"], "object"),
    sig("posting_meta", &["str"], "object"),
    sig("startswith", &["str", "str"], "bool"),
    sig("substring", &["str", "int", "int"], "str"),
    sig("substring", &["str", "int"], "str"),
    sig("trim", &["str"], "str"),
    sig("weight", &["position"], "amount"),
    sig("weight", &["amount"], "amount"),
    sig("weight", &["inventory"], "inventory"),
    sig("ymonth", &["date"], "str"),
];

/// Every signature of BQL's arithmetic operators (#3583): `neg` (unary
/// `-`), `mul`, `div`, `mod`, `add` and `sub`, as bean-query 0.2.0
/// registers them (`query_compile.py`, `unaryop` and `binaryop`), one
/// operator's in its registration order, then, marked, what rledger adds.
///
/// [`unary_operator_type`] and [`binary_operator_type`] resolve an
/// operation against it as bean-query's compiler does, which types an
/// arithmetic expression before any row is read and refuses one on types it
/// has no signature for. `test_operator_signatures_match_beanquery` checks
/// bean-query's part against a snapshot of its registry
/// (`beanquery_operators.txt`, written by
/// `scripts/gen-beanquery-function-signatures.py --operators`).
pub(super) const OPERATORS: &[Signature] = &[
    sig("neg", &["decimal"], "decimal"),
    sig("neg", &["int"], "int"),
    sig("mul", &["int", "int"], "int"),
    sig("mul", &["int", "decimal"], "decimal"),
    sig("mul", &["decimal", "int"], "decimal"),
    sig("mul", &["decimal", "decimal"], "decimal"),
    sig("div", &["int", "decimal"], "decimal"),
    sig("div", &["decimal", "int"], "decimal"),
    sig("div", &["decimal", "decimal"], "decimal"),
    sig("div", &["int", "int"], "decimal"),
    sig("mod", &["decimal", "decimal"], "decimal"),
    sig("mod", &["int", "decimal"], "decimal"),
    sig("mod", &["decimal", "int"], "decimal"),
    sig("mod", &["int", "int"], "int"),
    sig("add", &["relativedelta", "relativedelta"], "relativedelta"),
    sig("add", &["relativedelta", "date"], "date"),
    sig("add", &["date", "relativedelta"], "date"),
    sig("add", &["str", "str"], "str"),
    sig("add", &["int", "int"], "int"),
    sig("add", &["int", "decimal"], "decimal"),
    sig("add", &["decimal", "int"], "decimal"),
    sig("add", &["decimal", "decimal"], "decimal"),
    sig("add", &["date", "int"], "date"),
    sig("add", &["int", "date"], "date"),
    // rledger: a whole-valued decimal is a count of days too, `date + 30.0`
    // (#2324, compatibility.md Q-5), where bean-query refuses
    // `add(date, decimal)`.
    sig("add", &["date", "decimal"], "date"),
    sig("add", &["decimal", "date"], "date"),
    // bean-query types the difference of two intervals `date`, though the
    // value it computes is an interval (which it then fails to render).
    sig("sub", &["relativedelta", "relativedelta"], "date"),
    sig("sub", &["relativedelta", "date"], "date"),
    sig("sub", &["date", "relativedelta"], "date"),
    sig("sub", &["int", "int"], "int"),
    sig("sub", &["int", "decimal"], "decimal"),
    sig("sub", &["decimal", "int"], "decimal"),
    sig("sub", &["decimal", "decimal"], "decimal"),
    sig("sub", &["date", "int"], "date"),
    sig("sub", &["date", "date"], "int"),
    // rledger: as `add` above (Q-5).
    sig("sub", &["date", "decimal"], "date"),
];

/// The type of the unary operation `op` (`neg`) on an operand of type `ty`,
/// as bean-query's compiler gives it (`_unaryop`): the first signature of
/// `op` in [`OPERATORS`] that one of `ty`'s [`bases`] matches, so `-TRUE` is
/// an `int`. `None` when none does: bean-query refuses it, `operator
/// "neg(str)" not supported`.
pub(super) fn unary_operator_type(op: &str, ty: &'static str) -> Option<&'static str> {
    let overloads: Vec<&Signature> = OPERATORS
        .iter()
        .filter(|s| s.name == op && s.args.len() == 1)
        .collect();
    let found = first_match(&overloads, &[ty])?;
    result_type(found, &[Some(ty)])
}

/// The type of the binary arithmetic operation `op` (`add`, `sub`, `mul`,
/// `div`, `mod`) on operands of types `left` and `right`, as bean-query's
/// compiler gives it (`_binaryop`).
///
/// The signature of `op` in [`OPERATORS`] taking exactly these types: no
/// [`bases`] here, bean-query compares the operand types with `==`, so
/// `TRUE + 1` is `add(bool, int)` and refused. When there is none, and one
/// operand is an untyped metadata value (`object`) and the other is not,
/// the untyped one is cast to the other's type (to `decimal` for an `int`)
/// and the lookup repeated, provided the type has a cast (`bool`, `date`,
/// `decimal`, `int`, `str`, bean-query's `types.MAP`); so `meta('n') + 1`
/// is a `decimal`, and `meta('d') + date` is `add(date, date)`, refused.
/// [`super::Executor::binary_op_on_operands`] makes the same cast when the
/// row is read.
///
/// # Errors
///
/// The operand types bean-query names when it refuses the operation, after
/// any cast: `("bool", "int")` for `TRUE + 1`, `("object", "amount")` for
/// `meta('n') + units(position)`.
pub(super) fn binary_operator_type(
    op: &str,
    mut left: &'static str,
    mut right: &'static str,
) -> Result<&'static str, (&'static str, &'static str)> {
    // The type bean-query casts an untyped operand to, meeting `other`.
    let cast_to = |other: &'static str| match other {
        "int" => Some("decimal"),
        "bool" | "date" | "decimal" | "str" => Some(other),
        _ => None,
    };
    loop {
        if let Some(Returns::Type(ty)) = OPERATORS
            .iter()
            .find(|s| s.name == op && s.args == [left, right])
            .map(|s| s.returns)
        {
            return Ok(ty);
        }
        match (left, right) {
            ("object", other) if other != "object" => {
                left = cast_to(other).ok_or((left, right))?;
            }
            (other, "object") if other != "object" => {
                right = cast_to(other).ok_or((left, right))?;
            }
            _ => return Err((left, right)),
        }
    }
}

/// The types a value of type `ty` is also taken as when a signature is
/// matched, most specific first: bean-query's `_bases`, the Python classes
/// in the type's method resolution order.
///
/// A `bool` is an `int` (Python's `bool` subclasses `int`); a `metadata`
/// map (`entry.meta`, bean-query's `Metadata(dict)`) is a `dict`, and so
/// is an `inventory` (beancount's `Inventory(dict)`), so `getitem(balance,
/// 'USD')` matches `getitem(dict, str)` as there; `NULL` is only an
/// `object`. A `set[str]` (`accounts`) is taken as a `set`:
/// bean-query fails with an internal error on any function of one
/// (`length(accounts)` raises `__mro__`), which leaves rledger nothing to
/// follow there, and a set of strings is a set.
fn bases(ty: &'static str) -> impl Iterator<Item = &'static str> + Clone {
    let parent = match ty {
        "bool" => Some("int"),
        "metadata" | "inventory" => Some("dict"),
        "set[str]" => Some("set"),
        _ => None,
    };
    std::iter::once(if ty == "NULL" { "object" } else { ty }).chain(parent)
}

/// Whether a signature argument of type `declared` takes an operand taken as
/// `ty`: the same type, or `any`, which takes every type but `*` (bean-query's
/// `AnyType` equals any type, and `*` is a type of its own there).
fn accepts(declared: &str, ty: &str) -> bool {
    declared == ty || (declared == "any" && ty != "*")
}

/// The result type of `signature` applied to arguments of `args`' types.
fn result_type(signature: &Signature, args: &[Option<&'static str>]) -> Option<&'static str> {
    match signature.returns {
        Returns::Type(ty) => Some(ty),
        Returns::Argument(index) => args.get(index).copied().flatten(),
        Returns::Uniform | Returns::Refused => None,
    }
}

/// The type of a call to `name` with arguments of `args`' types (`None` for
/// an argument whose type is not known before a row is read), as bean-query's
/// compiler gives it; `None` when it cannot be told.
///
/// With every argument's type known, the first signature matching them, as
/// `types.function_lookup` finds it: each argument's [`bases`] in turn, the
/// first argument's slowest, and the signatures in [`FUNCTIONS`] order for
/// each combination. `coalesce` has its arguments' one type.
///
/// Otherwise the type every signature of that many arguments that the
/// known arguments fit gives, if they all give one: `has_account(x)` is a
/// `bool` whatever `x` is, `units(x)` of an unknown `x` may be an amount or
/// an inventory and so is not known. When the arguments fit no signature
/// (bean-query refuses the call, `no function matches "length(object)"`;
/// rledger evaluates it, and many such calls answer), every signature of
/// that many arguments is asked instead, so `length(meta('k')) = 'x'` is
/// still refused, as there, if for another reason.
pub(super) fn function_type(name: &str, args: &[Option<&'static str>]) -> Option<&'static str> {
    let overloads: Vec<&Signature> = FUNCTIONS
        .iter()
        .filter(|s| s.name.eq_ignore_ascii_case(name))
        .collect();
    if overloads
        .iter()
        .any(|s| matches!(s.returns, Returns::Uniform))
    {
        let first = args.first().copied().flatten()?;
        return args.iter().all(|ty| *ty == Some(first)).then_some(first);
    }
    let overloads: Vec<&Signature> = overloads
        .into_iter()
        .filter(|s| s.takes(args.len()))
        .collect();
    if let Some(known) = args.iter().copied().collect::<Option<Vec<_>>>()
        && let Some(found) = first_match(&overloads, &known)
    {
        return result_type(found, args);
    }
    let fits = |s: &&&Signature| {
        args.iter().enumerate().all(|(i, ty)| {
            ty.is_none_or(|ty| {
                s.arg(i)
                    .is_some_and(|declared| bases(ty).any(|base| accepts(declared, base)))
            })
        })
    };
    let fitting: Vec<&Signature> = overloads.iter().filter(fits).copied().collect();
    let candidates = if fitting.is_empty() {
        overloads
    } else {
        fitting
    };
    let mut types = candidates.iter().map(|s| result_type(s, args));
    let first = types.next()??;
    types.all(|ty| ty == Some(first)).then_some(first)
}

/// Whether a call to `name` (any case) with arguments of `args`' types
/// matches a signature in [`FUNCTIONS`], as `types.function_lookup` finds
/// one: some combination of the arguments' [`bases`] is a signature's
/// argument types. `coalesce`, which bean-query compiles apart from the
/// registry, takes any arguments here.
///
/// `false` for a name [`FUNCTIONS`] does not have at all, for an argument
/// count none of its signatures takes, and when the signature found is one
/// rledger refuses ([`Returns::Refused`], `avg(bool)`).
pub(super) fn has_signature(name: &str, args: &[&'static str]) -> bool {
    let overloads: Vec<&Signature> = FUNCTIONS
        .iter()
        .filter(|s| s.name.eq_ignore_ascii_case(name))
        .collect();
    if overloads
        .iter()
        .any(|s| matches!(s.returns, Returns::Uniform))
    {
        return true;
    }
    let overloads: Vec<&Signature> = overloads
        .into_iter()
        .filter(|s| s.takes(args.len()))
        .collect();
    first_match(&overloads, args).is_some_and(|s| s.returns != Returns::Refused)
}

/// Whether rledger takes a call to `name` (any case) with `count`
/// arguments: one of its signatures in [`FUNCTIONS`] takes that many
/// (`coalesce` any number, `joinstr` one or more). `false` for a name
/// [`FUNCTIONS`] does not have.
///
/// `test_static_call_refusals_are_refused_by_the_evaluator` holds the
/// evaluator to it: a call it says is not taken is refused there.
pub(super) fn takes_argument_count(name: &str, count: usize) -> bool {
    FUNCTIONS.iter().any(|s| {
        s.name.eq_ignore_ascii_case(name)
            && (s.takes(count) || matches!(s.returns, Returns::Uniform))
    })
}

/// bean-query's error for a call to `name` with arguments of `args`' types
/// that matches no signature (`compiler.py`, `_function`): `no function
/// matches "length(bool, bool)" name and argument types`.
///
/// The name lower-cased, as bean-query's parser leaves it, and each type as
/// that error names it, the Python class's `__name__` lower-cased. The type
/// names here are those, but for `NULL`, whose class is `NoneType`
/// (`nonetype`: this error does not use `types.name()`, which says `NULL`),
/// and `set[str]` (`accounts`), whose class is a `set`. A `*` argument is
/// `*`.
pub(super) fn no_function_matches<'a>(
    name: &str,
    args: impl IntoIterator<Item = &'a str>,
) -> crate::QueryError {
    let args: Vec<&str> = args
        .into_iter()
        .map(|ty| match ty {
            "NULL" => "nonetype",
            "set[str]" => "set",
            other => other,
        })
        .collect();
    crate::QueryError::UnknownFunction(format!("{}({})", name.to_lowercase(), args.join(", ")))
}

/// The first of `overloads` matching some combination of the [`bases`] of
/// `args`, the combinations in `itertools.product` order (the first
/// argument's bases slowest), and the overloads in order for each one, as
/// `types.function_lookup` finds it.
///
/// Computed without walking the product, which has `2^k` combinations for
/// `k` arguments with two bases (a `bool` is also an `int`), so a call of
/// many comparisons that no signature matches took exponential time, and a
/// fuzzed query of some forty hung. Whether a signature accepts a
/// combination is decided position by position, so the first combination
/// an overload accepts is, at each position, the first base its declared
/// type takes; the first combination any overload accepts is the least of
/// these (compared position by position, as the product orders them), and
/// the overload found there is the first one whose least combination it
/// is: any overload accepting that combination has it as its own least.
fn first_match<'s>(overloads: &[&'s Signature], args: &[&'static str]) -> Option<&'s Signature> {
    let mut found: Option<(Vec<usize>, &'s Signature)> = None;
    for &signature in overloads {
        // A position past the signature's arguments is not compared, so its
        // first base is taken.
        let Some(first) = args
            .iter()
            .enumerate()
            .map(|(i, ty)| match signature.arg(i) {
                Some(declared) => bases(ty).position(|base| accepts(declared, base)),
                None => Some(0),
            })
            .collect::<Option<Vec<usize>>>()
        else {
            continue;
        };
        if found.as_ref().is_none_or(|(least, _)| first < *least) {
            found = Some((first, signature));
        }
    }
    found.map(|(_, signature)| signature)
}

/// Whether `name` may be a function some signature of which gives an
/// untyped metadata value or its first argument's type: `false` rules out
/// [`returns_object`] and [`returns_first_argument`] for it, `true` leaves
/// them to read its signatures.
///
/// The evaluator asks both of each operand of every comparison and
/// arithmetic operation on every row (`is_untyped`, through
/// `Executor::binary_op_on_operands`), so this must not scan the registry:
/// scanning it for `abs` and `year` twice a row cost a query comparing them
/// half again its instructions. A call is answered by its name's length and
/// first letter ([`UNTYPED_FIRST_LETTERS`], found in [`FUNCTIONS`] when
/// compiling), which rule out every function but those and the few that
/// share both with one of them.
#[inline]
pub(super) fn may_be_untyped(name: &str) -> bool {
    match (
        UNTYPED_FIRST_LETTERS.get(name.len()),
        letter_bit(name.as_bytes()),
    ) {
        (Some(letters), Some(bit)) => letters & bit != 0,
        _ => true,
    }
}

/// For each name length below 32, the first letters ([`letter_bit`]) of the
/// functions that long some signature of which gives `object` or its first
/// argument's type ([`may_be_untyped`]); every letter of every length when
/// one of their names is longer or starts with no letter.
const UNTYPED_FIRST_LETTERS: [u32; 32] = untyped_first_letters();

/// [`UNTYPED_FIRST_LETTERS`], found in [`FUNCTIONS`].
const fn untyped_first_letters() -> [u32; 32] {
    let mut letters = [0; 32];
    let mut i = 0;
    while i < FUNCTIONS.len() {
        let signature = &FUNCTIONS[i];
        let untyped = match signature.returns {
            Returns::Argument(0) => true,
            Returns::Type(ty) => ty.eq_ignore_ascii_case("object"),
            _ => false,
        };
        if untyped {
            let name = signature.name.as_bytes();
            match letter_bit(name) {
                Some(bit) if name.len() < letters.len() => letters[name.len()] |= bit,
                _ => return [u32::MAX; 32],
            }
        }
        i += 1;
    }
    letters
}

/// The bit of `name`'s first letter, `a` to `z` in any case, in a set of
/// first letters ([`UNTYPED_FIRST_LETTERS`]); `None` for any other first
/// character.
const fn letter_bit(name: &[u8]) -> Option<u32> {
    let [first, ..] = name else {
        return None;
    };
    let first = first.to_ascii_lowercase();
    if first.is_ascii_lowercase() {
        Some(1 << (first - b'a'))
    } else {
        None
    }
}

/// Whether every signature of `name` taking `arity` arguments gives an
/// untyped metadata value (`object`), so that a call of it is one whatever
/// its arguments: `meta(key)`, `getitem(map, key)`, the two-argument
/// `open_meta`. `false` when there is no such signature.
pub(super) fn returns_object(name: &str, arity: usize) -> bool {
    if !may_be_untyped(name) {
        return false;
    }
    let mut overloads = FUNCTIONS
        .iter()
        .filter(|s| s.name.eq_ignore_ascii_case(name) && s.takes(arity))
        .peekable();
    overloads.peek().is_some() && overloads.all(|s| s.returns == Returns::Type("object"))
}

/// Whether every signature of `name` taking `arity` arguments gives its
/// first argument's type: `first`, `last`, `min` and `max`.
pub(super) fn returns_first_argument(name: &str, arity: usize) -> bool {
    if !may_be_untyped(name) {
        return false;
    }
    let mut overloads = FUNCTIONS
        .iter()
        .filter(|s| s.name.eq_ignore_ascii_case(name) && s.takes(arity))
        .peekable();
    overloads.peek().is_some() && overloads.all(|s| s.returns == Returns::Argument(0))
}

#[cfg(test)]
mod tests {
    use super::{
        FUNCTIONS, OPERATORS, REPEATED, Returns, Signature, accepts, bases, binary_operator_type,
        first_match, function_type, has_signature, may_be_untyped, returns_first_argument,
        returns_object, takes_argument_count, unary_operator_type,
    };
    use std::collections::BTreeSet;

    /// bean-query 0.2.0's registry, as `scripts/gen-beanquery-function-signatures.py`
    /// prints it: `(name, argument types, result type)`, `$1` for the first
    /// argument's type.
    fn beanquery_signatures() -> Vec<(String, Vec<String>, String)> {
        parse_snapshot(include_str!("beanquery_functions.txt"))
    }

    /// One snapshot the generator wrote, `name (argument types) result`
    /// per line.
    fn parse_snapshot(snapshot: &str) -> Vec<(String, Vec<String>, String)> {
        snapshot
            .lines()
            .filter(|line| !line.starts_with('#') && !line.is_empty())
            .map(|line| {
                let (name, rest) = line.split_once(" (").expect("name (");
                let (args, result) = rest.split_once(") ").expect(") result");
                let args = if args.is_empty() {
                    Vec::new()
                } else {
                    args.split(", ").map(String::from).collect()
                };
                (name.to_string(), args, result.to_string())
            })
            .collect()
    }

    /// Every function name the evaluator dispatches on, lower-cased: the
    /// arms of `evaluate_function` (the per-row path) and of
    /// `dispatch_function_on_values` (every other function).
    fn evaluator_function_names() -> BTreeSet<String> {
        let source = include_str!("mod.rs");
        let body = |start: &str, end: &str| -> &str {
            source
                .split_once(start)
                .and_then(|(_, rest)| rest.split_once(end))
                .unwrap_or_else(|| panic!("`{start}` is not where this test expects it"))
                .0
        };
        let bodies = [
            body("fn evaluate_function(", "fn evaluate_on_argument_values("),
            body(
                "fn dispatch_function_on_values(",
                "_ => Err(QueryError::UnknownFunction(name.to_string())),",
            ),
        ];
        let arm =
            regex::Regex::new(r#"(?m)^\s*("[A-Z_]+"(?:\s*\|\s*"[A-Z_]+")*)\s*(?:if [^\n]*)?=>"#)
                .expect("arm regex");
        let name = regex::Regex::new(r#""([A-Z_]+)""#).expect("name regex");
        bodies
            .iter()
            .flat_map(|body| arm.captures_iter(body))
            .flat_map(|arm| {
                name.captures_iter(arm.get(1).map_or("", |m| m.as_str()))
                    .map(|c| c[1].to_lowercase())
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    fn result_name(returns: Returns) -> String {
        match returns {
            Returns::Type(ty) => ty.to_string(),
            Returns::Argument(index) => format!("${}", index + 1),
            Returns::Uniform => "uniform".to_string(),
            Returns::Refused => "refused".to_string(),
        }
    }

    /// The filter in front of [`returns_object`] and
    /// [`returns_first_argument`] admits every function some signature of
    /// which gives `object` or its first argument's type, in any case, and
    /// rules out `abs` and `year`, so the two answer as a scan of the whole
    /// registry does and the calls a query compares most are answered
    /// without one.
    #[test]
    fn test_may_be_untyped_admits_every_untyped_function() {
        let mut names: Vec<String> = FUNCTIONS.iter().map(|s| s.name.to_string()).collect();
        names.extend(FUNCTIONS.iter().map(|s| s.name.to_uppercase()));
        names.extend(
            [
                "",
                "m",
                "metas",
                "xmeta",
                "_meta",
                "9meta",
                "métá",
                "Meta",
                "getitemgetitemgetitemgetitemget",
                "getitemgetitemgetitemgetitemgetitem",
            ]
            .map(String::from),
        );
        for name in &names {
            let untyped = FUNCTIONS.iter().any(|s| {
                s.name.eq_ignore_ascii_case(name)
                    && matches!(s.returns, Returns::Type("object") | Returns::Argument(0))
            });
            assert!(may_be_untyped(name) || !untyped, "{name}");
            for arity in 0..4 {
                let every = |returns: Returns| {
                    let mut overloads = FUNCTIONS
                        .iter()
                        .filter(|s| s.name.eq_ignore_ascii_case(name) && s.takes(arity))
                        .peekable();
                    overloads.peek().is_some() && overloads.all(|s| s.returns == returns)
                };
                assert_eq!(
                    returns_object(name, arity),
                    every(Returns::Type("object")),
                    "{name}/{arity}"
                );
                assert_eq!(
                    returns_first_argument(name, arity),
                    every(Returns::Argument(0)),
                    "{name}/{arity}"
                );
            }
        }
        for name in ["META", "First", "getitem", "posting_meta"] {
            assert!(may_be_untyped(name), "{name}");
        }
        for name in ["abs", "YEAR", "length", "month", "round", "upper"] {
            assert!(!may_be_untyped(name), "{name}");
        }
    }

    /// The drift guard of #3581: every function the evaluator dispatches
    /// has a type in `FUNCTIONS` (and nothing else does), so a function
    /// added without one fails here; and every function rledger shares with
    /// bean-query has exactly bean-query's signatures there, in its order,
    /// with its result types, against the checked-in snapshot of its
    /// registry. rledger's own signatures of a shared function (an argument
    /// type only it accepts) may come in between.
    #[test]
    fn test_function_signatures_match_beanquery() {
        let implemented = evaluator_function_names();
        // Not vacuous if the dispatch is reshaped: names from both bodies,
        // a multi-name arm and a guarded arm among them.
        for name in [
            "has_account",
            "meta",
            "posting_meta",
            "weight",
            "get",
            "sum",
            "yearmonth",
        ] {
            assert!(
                implemented.contains(name),
                "{name} not found in {implemented:?}"
            );
        }
        let declared: BTreeSet<String> = FUNCTIONS.iter().map(|s| s.name.to_string()).collect();
        assert_eq!(
            implemented.difference(&declared).collect::<Vec<_>>(),
            Vec::<&String>::new(),
            "functions the evaluator dispatches without a type in FUNCTIONS"
        );
        assert_eq!(
            declared.difference(&implemented).collect::<Vec<_>>(),
            Vec::<&String>::new(),
            "functions in FUNCTIONS the evaluator does not dispatch"
        );

        let beanquery = beanquery_signatures();
        assert!(
            beanquery.len() > 100,
            "the snapshot came back: {beanquery:?}"
        );
        let names: BTreeSet<&str> = beanquery.iter().map(|(n, _, _)| n.as_str()).collect();
        // bean-query's functions rledger does not have, listed so one it
        // gains (or a new one there) is noticed.
        let missing: Vec<&str> = names
            .iter()
            .copied()
            .filter(|name| !declared.contains(*name))
            .collect();
        assert_eq!(missing, Vec::<&str>::new());

        for name in names.iter().filter(|name| declared.contains(**name)) {
            let theirs: Vec<(Vec<String>, String)> = beanquery
                .iter()
                .filter(|(n, _, _)| n == name)
                .map(|(_, args, result)| (args.clone(), result.clone()))
                .collect();
            let ours: Vec<(Vec<String>, String)> = FUNCTIONS
                .iter()
                .filter(|s| s.name == *name)
                .map(|s| {
                    (
                        s.args.iter().map(|a| (*a).to_string()).collect::<Vec<_>>(),
                        result_name(s.returns),
                    )
                })
                .filter(|(args, _)| theirs.iter().any(|(their_args, _)| their_args == args))
                .collect();
            assert_eq!(ours, theirs, "{name}");
        }
    }

    /// Resolution as bean-query's `function_lookup` does it, and what is
    /// left unknown.
    #[test]
    fn test_function_type_resolves_as_beanquery() {
        let cases: &[(&str, &[Option<&'static str>], Option<&str>)] = &[
            ("units", &[Some("position")], Some("amount")),
            ("units", &[Some("inventory")], Some("inventory")),
            // Could be either: not known.
            ("units", &[None], None),
            // One type whatever the argument.
            ("has_account", &[None], Some("bool")),
            ("HAS_ACCOUNT", &[Some("str")], Some("bool")),
            ("count", &[Some("*")], Some("int")),
            ("first", &[Some("date")], Some("date")),
            ("first", &[None], None),
            ("sum", &[Some("int")], Some("int")),
            ("sum", &[Some("decimal")], Some("decimal")),
            ("sum", &[Some("position")], Some("inventory")),
            // rledger's sum of booleans is an integer (#2214).
            ("sum", &[Some("bool")], Some("int")),
            // A bool is an int: bean-query's `round(int)`.
            ("round", &[Some("bool")], Some("int")),
            // An entry's metadata is a dict.
            ("getitem", &[Some("metadata"), Some("str")], Some("object")),
            ("open_meta", &[Some("str")], Some("dict")),
            ("open_meta", &[Some("str"), Some("str")], Some("object")),
            ("length", &[Some("set[str]")], Some("int")),
            // No signature matches: the one type all of that arity give.
            ("length", &[Some("object")], Some("int")),
            ("abs", &[Some("str")], None),
            ("coalesce", &[Some("str"), Some("str")], Some("str")),
            ("coalesce", &[Some("str"), None], None),
            ("coalesce", &[Some("object"), Some("int")], None),
            ("today", &[], Some("date")),
            ("nonexistent", &[Some("str")], None),
            // An inventory is a dict, as beancount's `Inventory` is (#3606).
            ("getitem", &[Some("inventory"), Some("str")], Some("object")),
            (
                "get",
                &[Some("inventory"), Some("str"), Some("int")],
                Some("object"),
            ),
            // rledger's extensions (#3606).
            ("currency", &[Some("position")], Some("str")),
            ("number", &[Some("inventory")], Some("decimal")),
            ("joinstr", &[Some("set")], Some("str")),
            (
                "joinstr",
                &[Some("str"), Some("int"), Some("date")],
                Some("str"),
            ),
            ("joinstr", &[None, None], Some("str")),
            ("safediv", &[Some("int"), Some("int")], Some("decimal")),
            ("possign", &[Some("int"), Some("str")], Some("decimal")),
            (
                "date_bin",
                &[Some("int"), Some("date"), Some("date")],
                Some("date"),
            ),
            // Refused by rledger though a bool is an int.
            ("avg", &[Some("bool")], None),
            ("avg", &[Some("int")], Some("decimal")),
        ];
        for (name, args, expected) in cases {
            assert_eq!(function_type(name, args), *expected, "{name}({args:?})");
        }
    }

    /// What `has_signature` and `takes_argument_count` take of a repeated
    /// argument (`joinstr`) and a refused signature (`avg(bool)`), #3606.
    #[test]
    fn test_has_signature_of_repeated_and_refused_signatures() {
        let cases: &[(&str, &[&'static str], bool)] = &[
            ("joinstr", &[], false),
            ("joinstr", &["set"], true),
            ("joinstr", &["str"], true),
            ("joinstr", &["str", "int", "date", "amount", "set"], true),
            ("avg", &["bool"], false),
            ("avg", &["int"], true),
            ("avg", &["decimal"], true),
            ("getitem", &["inventory", "str"], true),
            ("getitem", &["inventory", "int"], false),
            ("number", &["int"], false),
            ("number", &["decimal"], false),
            ("number", &["position"], true),
            ("value", &["amount"], false),
            ("only", &["str", "amount"], false),
            ("only", &["str", "position"], false),
            ("findfirst", &["str", "str"], false),
            ("maxwidth", &["str", "decimal"], false),
            ("date", &["decimal", "int", "int"], false),
            ("commodity_meta", &["str", "int"], false),
            ("getprice", &["str", "str", "str"], false),
        ];
        for (name, args, expected) in cases {
            assert_eq!(has_signature(name, args), *expected, "{name}{args:?}");
        }
        assert!(!takes_argument_count("joinstr", 0));
        assert!(takes_argument_count("joinstr", 7));
        assert!(takes_argument_count("coalesce", 4));
        assert!(!takes_argument_count("length", 2));
    }

    /// The drift guard of #3583: every arithmetic operator signature
    /// bean-query 0.2.0 registers is in `OPERATORS`, one operator's in its
    /// order, with its result type, against the checked-in snapshot of its
    /// registry; anything else there is rledger's own (`date + 30.0`, Q-5).
    #[test]
    fn test_operator_signatures_match_beanquery() {
        let beanquery = parse_snapshot(include_str!("beanquery_operators.txt"));
        assert_eq!(beanquery.len(), 33, "the snapshot came back: {beanquery:?}");
        let ours: Vec<(String, Vec<String>, String)> = OPERATORS
            .iter()
            .map(|s| {
                (
                    s.name.to_string(),
                    s.args.iter().map(|a| (*a).to_string()).collect(),
                    result_name(s.returns),
                )
            })
            .collect();
        let shared: Vec<_> = ours
            .iter()
            .filter(|ours| {
                beanquery
                    .iter()
                    .any(|theirs| theirs.0 == ours.0 && theirs.1 == ours.1)
            })
            .cloned()
            .collect();
        let mut theirs_by_op = beanquery.clone();
        theirs_by_op.sort_by(|a, b| a.0.cmp(&b.0));
        let mut shared_by_op = shared;
        shared_by_op.sort_by(|a, b| a.0.cmp(&b.0));
        assert_eq!(shared_by_op, theirs_by_op);
        let own: Vec<String> = ours
            .iter()
            .filter(|ours| {
                !beanquery
                    .iter()
                    .any(|theirs| theirs.0 == ours.0 && theirs.1 == ours.1)
            })
            .map(|(name, args, _)| format!("{name}({})", args.join(", ")))
            .collect();
        assert_eq!(
            own,
            [
                "add(date, decimal)",
                "add(decimal, date)",
                "sub(date, decimal)"
            ]
        );
    }

    /// Resolution as bean-query's `_binaryop` and `_unaryop` do it.
    #[test]
    fn test_operator_type_resolves_as_beanquery() {
        let binary: &[(&str, &str, &str, Result<&str, (&str, &str)>)] = &[
            ("mul", "decimal", "int", Ok("decimal")),
            ("mul", "int", "int", Ok("int")),
            ("div", "int", "int", Ok("decimal")),
            ("mod", "int", "int", Ok("int")),
            ("add", "str", "str", Ok("str")),
            ("sub", "date", "date", Ok("int")),
            ("add", "int", "date", Ok("date")),
            ("sub", "int", "date", Err(("int", "date"))),
            ("add", "date", "relativedelta", Ok("date")),
            ("sub", "relativedelta", "relativedelta", Ok("date")),
            // rledger's `date + 30.0` (Q-5).
            ("add", "date", "decimal", Ok("date")),
            // No bases: a bool is no int here.
            ("add", "bool", "int", Err(("bool", "int"))),
            ("add", "decimal", "NULL", Err(("decimal", "NULL"))),
            ("mul", "amount", "int", Err(("amount", "int"))),
            // An untyped operand is cast to the other's type, an int's to
            // decimal.
            ("add", "object", "int", Ok("decimal")),
            ("add", "str", "object", Ok("str")),
            ("sub", "object", "date", Ok("int")),
            ("add", "object", "date", Err(("date", "date"))),
            ("add", "object", "bool", Err(("bool", "bool"))),
            ("mul", "object", "str", Err(("str", "str"))),
            ("add", "object", "amount", Err(("object", "amount"))),
            ("add", "object", "NULL", Err(("object", "NULL"))),
            ("mul", "object", "object", Err(("object", "object"))),
        ];
        for (op, left, right, expected) in binary {
            assert_eq!(
                binary_operator_type(op, left, right),
                *expected,
                "{op}({left}, {right})"
            );
        }
        let unary: &[(&str, Option<&str>)] = &[
            ("decimal", Some("decimal")),
            ("int", Some("int")),
            ("bool", Some("int")),
            ("str", None),
            ("object", None),
            ("NULL", None),
            ("amount", None),
        ];
        for (ty, expected) in unary {
            assert_eq!(unary_operator_type("neg", ty), *expected, "neg({ty})");
        }
    }

    /// `first_match` as bean-query's `types.function_lookup` runs it: every
    /// combination of the arguments' bases in `itertools.product` order,
    /// the overloads in order for each. Exponential in the arguments; the
    /// reference `first_match` must agree with.
    fn first_match_by_product<'s>(
        overloads: &[&'s Signature],
        args: &[&'static str],
        combination: &mut Vec<&'static str>,
    ) -> Option<&'s Signature> {
        let Some((ty, rest)) = args.split_first() else {
            return overloads.iter().copied().find(|s| {
                combination
                    .iter()
                    .enumerate()
                    .all(|(i, ty)| s.arg(i).is_some_and(|declared| accepts(declared, ty)))
            });
        };
        for base in bases(ty) {
            combination.push(base);
            let found = first_match_by_product(overloads, rest, combination);
            combination.pop();
            if found.is_some() {
                return found;
            }
        }
        None
    }

    /// `first_match` finds the overload the product walk finds, for every
    /// function and operator and every combination of argument types of its
    /// arities (up to three arguments), so computing it without the walk
    /// (which made a call of many comparisons exponential) changed nothing.
    #[test]
    fn test_first_match_agrees_with_the_product_walk() {
        let mut types: BTreeSet<&'static str> = ["NULL", "object", "*", "set[str]"].into();
        for signature in FUNCTIONS.iter().chain(OPERATORS) {
            types.extend(signature.args.iter().copied().filter(|ty| *ty != REPEATED));
            if let Returns::Type(ty) = signature.returns {
                types.insert(ty);
            }
        }
        let types: Vec<&'static str> = types.into_iter().collect();
        let names: BTreeSet<&str> = FUNCTIONS.iter().map(|s| s.name).collect();
        let mut compared = 0;
        for (registry, names) in [
            (FUNCTIONS, names),
            (OPERATORS, OPERATORS.iter().map(|s| s.name).collect()),
        ] {
            for name in names {
                for arity in 1..=3 {
                    let overloads: Vec<&Signature> = registry
                        .iter()
                        .filter(|s| s.name == name && s.takes(arity))
                        .collect();
                    if overloads.is_empty() {
                        continue;
                    }
                    let mut args = vec![types[0]; arity];
                    let mut index = vec![0; arity];
                    loop {
                        for (arg, i) in args.iter_mut().zip(&index) {
                            *arg = types[*i];
                        }
                        let expected = first_match_by_product(&overloads, &args, &mut Vec::new());
                        let found = first_match(&overloads, &args);
                        assert_eq!(
                            found.map(|s| (s.args, s.returns)),
                            expected.map(|s| (s.args, s.returns)),
                            "{name}{args:?}"
                        );
                        compared += 1;
                        // The next combination, the last argument fastest.
                        let Some(position) = index.iter().rposition(|i| *i + 1 < types.len())
                        else {
                            break;
                        };
                        index[position] += 1;
                        index[position + 1..].fill(0);
                    }
                }
            }
        }
        assert!(compared > 10_000, "compared only {compared} calls");
    }

    /// A call of many comparisons no signature takes is judged at once: the
    /// product of their bases (`bool`, `int`) has `2^60` combinations.
    #[test]
    fn test_function_type_of_many_bool_arguments_is_immediate() {
        let args = vec![Some("bool"); 60];
        assert_eq!(function_type("dect", &args), None);
        assert_eq!(function_type("length", &args), None);
    }
}
