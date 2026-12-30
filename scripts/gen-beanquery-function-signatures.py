#!/usr/bin/env python3
"""Print bean-query's BQL function registry, one signature a line (#3581).

bean-query registers each function with the types it takes and the type it
gives (`beanquery/query_env.py`: `@function(intypes, outtype)`, and the
`aggregator` and `GetItem` classes, whose result type is set when they are
built). This script builds every registered signature with operands of its
argument types and prints

    name (argument types) result type

in bean-query's own names (`types.name`), `any` for an argument of any type
and `*` for `count(*)`. A result typed by its argument (`first(x)`,
`sum(int)`) is printed `$1`: the script builds those operands from fresh
subclasses of their declared types, so an operand's type passed through is
told from a fixed one. Functions are sorted by name; one function's
signatures stay in registration order, which decides which one an argument
matching two of them takes.

The output is checked in as
`crates/rustledger-query/src/executor/beanquery_functions.txt`, which
`test_function_signatures_match_beanquery` compares with rledger's
`FUNCTIONS` table. Regenerate it, from the repository root, after a
bean-query upgrade:

    uvx -q --with beanquery==0.2.0 --from beancount==3.2.3 python -I \\
        scripts/gen-beanquery-function-signatures.py \\
        > crates/rustledger-query/src/executor/beanquery_functions.txt
"""

import importlib.metadata

from beanquery import query_compile, types

# Loaded for its side effect: importing it registers the functions.
importlib.import_module("beanquery.query_env")


def type_name(dtype):
    if dtype is types.Any:
        return "any"
    if dtype is types.Asterisk:
        return "*"
    return types.name(dtype)


def marker(index, dtype):
    """A subclass of `dtype` standing for argument `index`, or `dtype`
    itself when it cannot be subclassed (`bool`)."""
    base = object if dtype is types.Any else dtype
    try:
        return type(f"Arg{index}", (base,), {})
    except TypeError:
        return base


def main():
    print(
        f"# bean-query {importlib.metadata.version('beanquery')} "
        f"(beancount {importlib.metadata.version('beancount')}) "
        "function registry: name (argument types) result type."
    )
    print("# `$1` is the first argument's type.")
    print("# Written by scripts/gen-beanquery-function-signatures.py; do not edit.")
    for name in sorted(query_compile.FUNCTIONS):
        for func in query_compile.FUNCTIONS[name]:
            intypes = func.__intypes__
            markers = [marker(i, t) for i, t in enumerate(intypes)]
            operands = [query_compile.EvalConstant(None, m) for m in markers]
            dtype = func(None, operands).dtype
            passed = [
                i for i, m in enumerate(markers) if m is dtype and m is not intypes[i]
            ]
            result = f"${passed[0] + 1}" if passed else type_name(dtype)
            args = ", ".join(type_name(t) for t in intypes)
            print(f"{name} ({args}) {result}")


if __name__ == "__main__":
    main()
