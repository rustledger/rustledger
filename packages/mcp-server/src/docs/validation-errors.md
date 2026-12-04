# Validation Errors Reference

These are the diagnostic codes `rledger check` (and the `validate` tool)
reports. `rledger explain <CODE>` prints the explanation of any of them, and
`rledger explain` lists them all. The full reference, with examples and fixes,
is <https://rustledger.github.io/docs/reference/errors>.

## Load Errors (files and includes)

- **E0001**: File cannot be read (missing, unreadable, or a directory)
- **E0002**: Include cycle, reported at the `include` that closed it
- **E0003**: Include path escapes the ledger directory
- **E0004**: File included more than once, or a file that cannot be decrypted
- **E0005**: Include pattern matches no files
- **E0006**: Include pattern is invalid
- **E0007**: Too many included files
- **LOAD**: A file's parse errors, folded into one

## Parse Errors

- **P0001**: Unexpected character
- **P0002**: Unexpected end of file
- **P0003**: Expected a different token
- **P0004**: Invalid date
- **P0005**: Invalid number
- **P0006**: Invalid account
- **P0007**: Invalid currency
- **P0008**: Unclosed string
- **P0009**: Invalid escape sequence
- **P0010**: Missing required field
- **P0011**: Indentation error
- **P0012**: Syntax error (also bytes that are not UTF-8)
- **P0013**: Missing final newline
- **P0014**: Expected an account name
- **P0015**: Invalid date value
- **P0016**: Expected an amount
- **P0017**: Expected a currency after a number
- **P0018**: Invalid account format
- **P0019**: Expected a directive after the date
- **P0020**: `poptag` of a tag never pushed
- **P0021**: `pushtag` never popped
- **P0022**: `popmeta` of a key never pushed
- **P0023**: `pushmeta` never popped
- **P0024**: Deprecated pipe symbol
- **P0025**: Invalid booking method
- **P0026**: Byte-order mark inside the file

## Account Errors

- **E1001**: Account used before it was opened
- **E1002**: Duplicate `open` directive for an account
- **E1003**: Account used after it was closed
- **E1004**: Account closed with a non-zero balance (warning)
- **E1005**: Invalid account name

## Balance and Pad Errors

- **E2001**: Balance assertion failed
- **E2002**: Balance exceeds explicit tolerance
- **E2003**: Pad without a subsequent balance assertion
- **E2005**: Pad of a currency held at cost
- **E2006**: Duplicate balance assertion with different amounts

## Transaction Errors

- **E3001**: Transaction does not balance
- **E3002**: Multiple postings missing amounts for one currency
- **E3003**: Transaction has no postings
- **E3004**: Transaction has a single posting (warning)

## Booking Errors

- **E4001**: No matching lot for reduction
- **E4002**: Not enough units in matching lots
- **E4003**: Ambiguous lot match under STRICT booking
- **E4004**: Amount exceeds the representable range
- **E4005**: Negative cost
- **E4006**: Zero units held at a cost
- **BOOK**: Booking or interpolation failed

## Currency Errors

- **E5001**: Currency used without a commodity declaration
- **E5002**: Currency not allowed in this account
- **E5003**: Invalid precision metadata on commodity (warning)
- **E5004**: Duplicate commodity directive for a currency

## Option Errors

- **E7001**: Unknown option name
- **E7002**: Invalid option value
- **E7003**: Non-repeatable option given more than once (warning)
- **E7004**: Deprecated option
- **E7005**: Option may not be set
- **E7006**: Documents directory does not exist
- **E7008**: Invalid account type name
- **E7009**: Option in an included file is ignored (warning)
- **E7010**: Account option written as a full name (warning)
- **E7011**: Unrecognized boolean option value (warning)

## Document and Plugin Errors

- **E8001**: Document file not found; also: plugin not found
- **E8002**: Python plugin failed
- **E8004**: Python plugin referenced by module name
- **E8005**: Python plugin needs the plugin runtime
- **PLUGIN**: Plugin error

## Date and Budget Warnings

- **E10002**: Directive dated in the future (warning)
- **E11001**: Malformed budget directive (warning)
