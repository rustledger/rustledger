---
title: Architecture Decision Records
description: Key design decisions and rationale
---

# Architecture Decision Records

ADRs document significant architectural decisions made during rustledger development.

## Records

| ADR | Title | Status |
|-----|-------|--------|
| [ADR-0001](0001-crate-organization.md) | Crate Organization | Accepted |
| [ADR-0002](0002-error-handling.md) | Error Handling | Accepted |
| [ADR-0003](0003-parser-design.md) | Parser Design | Accepted |
| [ADR-0004](0004-ts-types-from-rust-dtos.md) | Generate wire-format bindings from Rust DTOs | Accepted (Phase 1 + 2 + 3) |
| [ADR-0005](0005-cst-conversion-performance.md) | CST Conversion Performance (parse cache; green-tree declined) | Accepted |
| [ADR-0006](0006-wit-component-model-embedding.md) | WIT / Component-Model embedding contract | Accepted |
| [ADR-0007](0007-average-booking-realization.md) | AVERAGE booking realizes a single weighted-average pool | Accepted |
| [ADR-0008](0008-presentation-is-ledger-declared.md) | Presentation is declared by the ledger, resolved per surface | Accepted |
| [ADR-0009](0009-certified-formatter.md) | The formatter certifies its own output | Accepted |
| [ADR-0010](0010-line-checks-recorded-by-the-tree-builder.md) | The tree builder records which lines the defect checks read | Accepted |
| [ADR-0011](0011-streamed-loader-parse.md) | The loader parses a file a chunk of items at a time | Accepted |
| [ADR-0012](0012-treeless-loader-parse.md) | The loader converts clean items without building their tree | Accepted |
| [ADR-0013](0013-direct-transaction-parse.md) | The loader converts plain items straight from their tokens | Accepted |
| [ADR-0014](0014-format-preserving-edits.md) | Format-preserving edits change one entry and certify the result | Accepted |

## About ADRs

Architecture Decision Records capture the context, decision, and consequences of significant technical choices. They help future contributors understand why things are built the way they are.

## See Also

- [Architecture](../architecture.md) - Overall system architecture
- [Development Guide](../../development/index.md) - Contributing to rustledger
