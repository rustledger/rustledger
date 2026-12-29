//! LSP protocol-level integration tests.
//!
//! See `tests/lsp_protocol/harness.rs` (module-level rustdoc) for
//! the rationale, layering, and supported-client contract. The
//! short version: these tests drive a freshly-spawned rledger-lsp
//! over an in-process `Connection::memory()` channel pair and assert
//! on full LSP message flows. They catch the protocol-interaction
//! bugs that handler-level tests structurally cannot.

#[path = "lsp_protocol/harness.rs"]
mod harness;
#[path = "lsp_protocol/quirks.rs"]
mod quirks;

use std::time::{Duration, Instant};

use harness::{LspTestClient, include_name, same_file, test_uri, uri_for};
use lsp_types::request::{CodeLensRequest, CodeLensResolve, SemanticTokensFullRequest};
use lsp_types::{CodeLensParams, SemanticTokensParams, TextDocumentIdentifier};

/// Smoke test: spawn the harness, perform initialize, send a
/// `textDocument/codeLens` request, get a response. If this test
/// fails the harness itself is broken; every other test in this
/// binary builds on it.
/// `same_file` must not answer "yes" for two different files.
///
/// It once did, for any pair that does not exist on disk: it compared
/// `canonicalize().ok()` on both sides and `None == None` is true. Every
/// `test_uri` names a path that never exists, so thirteen assertions built on
/// this helper would have matched a notification about a DIFFERENT file. No
/// test failed, because each happens to have only one file in play — the bug
/// was latent, not absent, and the next multi-file test would have inherited a
/// guard that cannot fail.
#[test]
fn same_file_distinguishes_two_paths_that_do_not_exist() {
    let a: lsp_types::Uri = test_uri("aaa.beancount").parse().expect("uri");
    let b = test_uri("bbb.beancount");
    assert!(
        !same_file(&a, &b),
        "different names must not be the same file"
    );
    assert!(
        same_file(&a, &test_uri("aaa.beancount")),
        "identical must match"
    );
}

#[test]
fn harness_smoke_initialize_and_codelens() {
    let mut client = LspTestClient::spawn();
    client.initialize();

    let uri = test_uri("smoke.beancount");
    client.open_document(&uri, "2024-01-01 open Assets:Bank USD\n");

    let lenses: Option<Vec<lsp_types::CodeLens>> =
        client.request::<CodeLensRequest>(CodeLensParams {
            text_document: TextDocumentIdentifier {
                uri: uri.parse().unwrap(),
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        });

    let lenses = lenses.expect("codeLens returned Some on a non-empty document");
    assert!(
        !lenses.is_empty(),
        "open directive should produce at least one lens"
    );
}

/// Regression for issue #1253: a balance assertion must ship with
/// its final ✓ / ⚠ title on the *initial* `textDocument/codeLens`
/// response, with no `data` payload that would require a
/// `codeLens/resolve` round-trip. That structural invariant is what
/// closes the exposure to nvim's resolve-cancellation race: with no
/// resolve round-trip, there is nothing for the cancel to discard.
///
/// Note on what this test does NOT exercise: `textDocument/codeLens`
/// is synchronously dispatched on the main loop
/// (`main_loop::try_dispatch_async` only async-dispatches
/// `codeLens/resolve` and `semanticTokens/full`), so the server
/// processes the request to completion before it ever reads the
/// `$/cancelRequest` notification we fire after it. The cancel is
/// sent anyway, as belt-and-braces: if a future refactor moves
/// codeLens into async dispatch, the cancel would then actually race
/// the response. The substantive assertions are the lens-shape
/// invariants (✓ title, no `data`), which hold regardless of whether
/// the cancel "won" the race.
#[test]
fn issue_1253_balance_lens_ships_eagerly_resolved_with_cancel_belt_and_braces() {
    let mut client = LspTestClient::spawn();
    client.initialize();

    let uri = test_uri("issue_1253.beancount");
    client.open_document(
        &uri,
        "2012-01-01 open Assets:Bank\n\
         2012-01-01 open Income:Employment\n\
         \n\
         2012-02-01 * \"Salary\"\n  \
           Assets:Bank                   1000 USD\n  \
           Income:Employment\n\
         \n\
         2012-02-02 balance Assets:Bank  1000 USD\n",
    );

    // Issue the codeLens request and immediately fire the nvim
    // cancellation quirk. The codeLens path is synchronously
    // dispatched (see test rustdoc), so the cancel won't actually
    // race the response in-harness — but we still send it as
    // belt-and-braces in case a future refactor moves codeLens into
    // async dispatch.
    let id = client.next_request_id();
    let req = lsp_server::Request {
        id: id.clone(),
        method: <CodeLensRequest as lsp_types::request::Request>::METHOD.to_string(),
        params: serde_json::to_value(CodeLensParams {
            text_document: TextDocumentIdentifier {
                uri: uri.parse().unwrap(),
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        })
        .unwrap(),
    };
    client.raw_send_request(req).expect("send codeLens request");
    quirks::nvim_cancel_race(&client, &id);

    // Drain messages manually until the codeLens response arrives,
    // capturing every publishDiagnostics along the way. This avoids
    // the fixed-timeout drain pattern that has a timing window: on
    // slow CI, a didOpen diagnostic could be in-flight when a
    // pre-codeLens drain times out, then be silently consumed by
    // `expect_response_timeout` and missed by a post-response drain.
    // The manual loop captures everything between request and
    // response, which is exactly the window the server has to
    // publish diagnostics for the document we just opened.
    let mut diagnostic_payloads: Vec<lsp_types::PublishDiagnosticsParams> = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(10);
    let resp = loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let msg = client
            .recv_with_timeout(remaining)
            .expect("timed out waiting for codeLens response");
        match msg {
            lsp_server::Message::Response(r) if r.id == id => break r,
            lsp_server::Message::Notification(n)
                if n.method == "textDocument/publishDiagnostics" =>
            {
                let p: lsp_types::PublishDiagnosticsParams =
                    serde_json::from_value(n.params).unwrap();
                diagnostic_payloads.push(p);
            }
            // Other notifications and unrelated responses are
            // discarded (no test currently asserts on them).
            _ => {}
        }
    };

    let bad: Vec<_> = diagnostic_payloads
        .iter()
        .filter(|p| !p.diagnostics.is_empty())
        .collect();
    assert!(
        bad.is_empty(),
        "valid balance assertion must not produce any diagnostic; \
         the user reported #1253's lens looking like an error, but \
         the underlying validator must not flag it. captured payloads: \
         {bad:?}"
    );

    let result = harness::response_ok(resp)
        .expect("server returned a result, not an error, for cancelled-but-completed codeLens");
    let lenses: Option<Vec<lsp_types::CodeLens>> = serde_json::from_value(result).unwrap();
    let lenses = lenses.expect("lenses should be Some on a non-empty document");

    let balance_lens = lenses
        .iter()
        .find(|l| {
            l.command
                .as_ref()
                .is_some_and(|c| c.title.contains("Balance:"))
        })
        .expect("balance lens emitted");

    let cmd = balance_lens
        .command
        .as_ref()
        .expect("balance lens carries a command (no placeholder, no resolve)");
    assert!(
        cmd.title.contains('✓'),
        "issue #1253: passing assertion must ship with the real ✓ \
         title on the initial response, not a `(checking…)` \
         placeholder. got {:?}",
        cmd.title
    );
    assert!(
        !cmd.title.contains("checking"),
        "issue #1253: title must not contain the `(checking…)` \
         placeholder; that's the stuck-state symptom. got {:?}",
        cmd.title
    );
    assert!(
        balance_lens.data.is_none(),
        "issue #1253: balance lens must not carry a resolve-data \
         payload; the round-trip is what nvim could race against. \
         got data = {:?}",
        balance_lens.data
    );
}

/// Exercise the async-dispatch path of `try_dispatch_async`.
///
/// `semanticTokens/full` is one of the two async-dispatched request
/// methods (the other is `codeLens/resolve`). The dispatch sends the
/// request to a background worker, then the worker's result is routed
/// back through `Event::Task` to the main loop and out as a response.
///
/// This test pins that the async round-trip works end to end: a
/// successful response with a `data` array reaches the client. The
/// codeLens smoke test alone would not catch a regression in the
/// async event loop (codeLens is synchronously dispatched).
#[test]
fn semantic_tokens_round_trip_through_async_dispatch() {
    let mut client = LspTestClient::spawn();
    client.initialize();

    let uri = test_uri("semtok.beancount");
    client.open_document(
        &uri,
        "2024-01-01 open Assets:Cash USD\n\
         2024-02-01 * \"Coffee\"\n  \
           Assets:Cash  -5.00 USD\n  \
           Expenses:Food\n",
    );

    let tokens: Option<lsp_types::SemanticTokensResult> = client
        .request::<SemanticTokensFullRequest>(SemanticTokensParams {
            text_document: TextDocumentIdentifier {
                uri: uri.parse().unwrap(),
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        });

    let tokens = tokens.expect("semanticTokens/full returns Some on a parsed document");
    let data_len = match tokens {
        lsp_types::SemanticTokensResult::Tokens(t) => t.data.len(),
        lsp_types::SemanticTokensResult::Partial(p) => p.data.len(),
    };
    assert!(
        data_len > 0,
        "non-empty document must produce at least one semantic token \
         delta entry"
    );
}

/// An unknown LSP method must come back as a structured JSON-RPC error
/// (MethodNotFound = -32601), not as a server panic, a dropped
/// connection, or a 200-OK-with-garbage. This is the behavior the
/// `DispatchError::MethodNotFound` arm encodes; if a future refactor
/// swaps the error code or stops emitting a response at all, this
/// test catches it before users do.
#[test]
fn unknown_method_returns_method_not_found_error() {
    let mut client = LspTestClient::spawn();
    client.initialize();

    let id = client.next_request_id();
    client
        .raw_send_request(lsp_server::Request {
            id: id.clone(),
            method: "textDocument/doesNotExist".to_string(),
            params: serde_json::json!({}),
        })
        .expect("send bogus request");

    let resp = client.expect_response(&id);
    let err = harness::response_err(resp)
        .expect("server returned an error, not a result, for an unknown method");
    assert_eq!(
        err.code,
        lsp_server::ErrorCode::MethodNotFound as i32,
        "unknown method must map to JSON-RPC -32601 MethodNotFound; \
         got code {} with message {:?}",
        err.code,
        err.message
    );
}

/// `codeLens/resolve` is dispatched through `try_dispatch_async` to the
/// background worker (`main_loop::try_dispatch_async` line 333), so a
/// real resolve request exercises:
///   1. `req.params` deserialization into `CodeLens`
///   2. `dispatch_async` id propagation through the task channel
///   3. `Event::Task` routing back to the main loop
///   4. response delivery
///
/// Today every lens kind ships with `command: Some(...)` after #1253,
/// so `handle_code_lens_resolve` only ever takes the
/// `command.is_none()` defensive branch on the wire. This test sends
/// a synthetic `command: None` lens and verifies the fallback
/// produces the documented `rledger.noop` command. If a future change
/// breaks the async dispatch wiring (wrong id propagation, lost
/// response, panic in the worker), the smoke would be lost without
/// a test that drives the full path.
#[test]
fn code_lens_resolve_round_trip_through_async_dispatch() {
    let mut client = LspTestClient::spawn();
    client.initialize();

    // No didOpen needed: the resolve fallback doesn't read document
    // state (signature dropped its parse_result + ledger_directives
    // params in PR #1261). We just send a synthetic lens with
    // command: None and assert on the round-trip.
    let synthetic_lens = lsp_types::CodeLens {
        range: lsp_types::Range {
            start: lsp_types::Position::new(0, 0),
            end: lsp_types::Position::new(0, 0),
        },
        command: None,
        data: None,
    };

    let resolved: lsp_types::CodeLens = client.request::<CodeLensResolve>(synthetic_lens);

    let cmd = resolved
        .command
        .expect("defensive fallback must populate command on a command:None lens");
    assert_eq!(
        cmd.command, "rledger.noop",
        "fallback command must be rledger.noop so strict clients \
         render something benign instead of nvim's literal \
         'Unresolved lens'. got {:?}",
        cmd.command
    );
}

/// Regression for issue #1264: a balance lens carrying
/// `⚠ ... (see diagnostic)` MUST correspond to a real ERROR diagnostic
/// at the same line. Pre-#1264 the lens ran its own evaluator that
/// dropped plugins (`effective_date`, `lazy_balance`, ...) and
/// silently disagreed with `rledger check` — producing the dead-link
/// UX of a ⚠ lens pointing at a diagnostic that didn't exist.
///
/// The structural fix is for the lens to consult the validator's
/// diagnostic cache instead of re-deriving. This test pins the
/// dead-link-impossibility invariant at the protocol level:
/// drain all publishDiagnostics, request codeLens, and verify every
/// ⚠ lens line is matched by an ERROR diagnostic line. The test
/// doesn't need the effective_date plugin to actually load — the
/// invariant holds regardless of what the validator computes, because
/// the lens now follows the validator.
///
/// The document used is the exact reproduction from the issue.
#[test]
fn issue_1264_no_balance_lens_without_matching_diagnostic() {
    let mut client = LspTestClient::spawn();
    client.initialize();

    let uri = test_uri("issue_1264.beancount");
    // Exact bytes from the issue: effective_date plugin shifts the
    // 2012-02-03 food purchase to 2012-02-05, so balance assertions
    // on 02-03 through 02-04 pass at 1000 USD (validator's verdict).
    let source = "option \"operating_currency\" \"USD\"\n\
\n\
2012-01-01 open Assets:Bank\n\
2012-01-01 open Equity:Transfer\n\
2012-01-01 open Expenses:Food\n\
2012-01-01 open Income:Employment\n\
\n\
plugin \"beancount_reds_plugins.effective_date.effective_date\" \"{\n\
  'Assets':   {'earlier': 'Equity:Transfer', 'later': 'Equity:Transfer'},\n\
}\"\n\
\n\
2012-02-01 * \"Salary\"\n  \
  Assets:Bank                   1000 USD\n  \
  Income:Employment\n\
\n\
2012-02-02 balance Assets:Bank  1000 USD\n\
\n\
2012-02-03 * \"Delayed food purchase\"\n  \
  Expenses:Food                  100 USD\n  \
  Assets:Bank                   -100 USD\n    \
    effective_date: 2012-02-05\n\
\n\
2012-02-03 balance Assets:Bank  1000 USD\n\
2012-02-04 balance Assets:Bank  1000 USD\n\
2012-02-05 balance Assets:Bank  1000 USD\n\
2012-02-06 balance Assets:Bank   900 USD\n";
    client.open_document(&uri, source);

    // Issue the codeLens request and drain everything until the
    // response arrives, capturing every publishDiagnostics on the way.
    // Same drain pattern as the #1253 test — guarantees we capture
    // the diagnostic state matching the codeLens response.
    let id = client.next_request_id();
    let req = lsp_server::Request {
        id: id.clone(),
        method: <CodeLensRequest as lsp_types::request::Request>::METHOD.to_string(),
        params: serde_json::to_value(CodeLensParams {
            text_document: TextDocumentIdentifier {
                uri: uri.parse().unwrap(),
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        })
        .unwrap(),
    };
    client.raw_send_request(req).expect("send codeLens request");

    let mut diagnostic_payloads: Vec<lsp_types::PublishDiagnosticsParams> = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(15);
    let resp = loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let msg = client
            .recv_with_timeout(remaining)
            .expect("timed out waiting for codeLens response");
        match msg {
            lsp_server::Message::Response(r) if r.id == id => break r,
            lsp_server::Message::Notification(n)
                if n.method == "textDocument/publishDiagnostics" =>
            {
                let p: lsp_types::PublishDiagnosticsParams =
                    serde_json::from_value(n.params).unwrap();
                diagnostic_payloads.push(p);
            }
            _ => {}
        }
    };

    let result = harness::response_ok(resp).expect("codeLens returned a result");
    let lenses: Option<Vec<lsp_types::CodeLens>> = serde_json::from_value(result).unwrap();
    let lenses = lenses.expect("lenses emitted on a non-empty document");

    // Latest diagnostics for our URI (the server may publish multiple
    // times; the last one is the authoritative current state). Fail
    // loudly if no publishDiagnostics arrived for the URI — otherwise
    // a URI-canonicalization mismatch (`p.uri.as_str()` vs the test's
    // `uri: String`) could silently fall through to an empty slice,
    // and a regression that emits ⚠ lenses without diagnostics could
    // still pass the assertion vacuously.
    let latest_payload = diagnostic_payloads
        .iter()
        .rev()
        .find(|p| same_file(&p.uri, &uri))
        .unwrap_or_else(|| {
            panic!(
                "no publishDiagnostics arrived for {uri}; captured \
                 payloads: {:?}",
                diagnostic_payloads
                    .iter()
                    .map(|p| p.uri.as_str())
                    .collect::<Vec<_>>()
            )
        });
    let error_lines: std::collections::HashSet<u32> = latest_payload
        .diagnostics
        .iter()
        .filter(|d| d.severity == Some(lsp_types::DiagnosticSeverity::ERROR))
        .map(|d| d.range.start.line)
        .collect();

    // The dead-link-impossibility invariant: every ⚠ balance lens
    // (which says "see diagnostic") must have a real ERROR diagnostic
    // at the same line.
    let dead_links: Vec<_> = lenses
        .iter()
        .filter(|l| {
            let title = l.command.as_ref().map(|c| c.title.as_str()).unwrap_or("");
            title.contains("Balance:") && title.contains("see diagnostic")
        })
        .filter(|l| !error_lines.contains(&l.range.start.line))
        .collect();

    assert!(
        dead_links.is_empty(),
        "issue #1264: balance lens(es) carry `(see diagnostic)` but no \
         ERROR diagnostic exists at the same line(s). This is exactly \
         the dead-link UX the issue reported. error lines: {error_lines:?}, \
         dead-link lenses: {dead_links:?}"
    );
}

/// Companion to `issue_1264_no_balance_lens_without_matching_diagnostic`:
/// the opposite direction. A real balance-arithmetic failure (validator
/// emits `E2001`) MUST surface as `⚠ Balance: X USD (see diagnostic)`
/// on the lens, with a matching diagnostic at the same line.
///
/// Without this assertion, a future regression where the lens reads
/// the wrong cache key, URI canonicalization drifts, or the new
/// `validation_would_run` gate is misconfigured would silently
/// downgrade every failing assertion to ✓ — the inverse of #1264 and
/// just as misleading. The one-direction test (`issue_1264_*`) only
/// catches the false-⚠ class; this catches the false-✓ class.
#[test]
fn real_balance_failure_round_trips_to_warning_lens() {
    let mut client = LspTestClient::spawn();
    client.initialize();

    let uri = test_uri("real_balance_failure.beancount");
    // Deposit 50, assert 100 — guaranteed to fail balance-arithmetic.
    let source = "2024-01-01 open Assets:Bank USD\n\
2024-01-01 open Income:Salary\n\
2024-01-15 * \"Deposit\"\n  \
  Assets:Bank  50.00 USD\n  \
  Income:Salary\n\
2024-01-31 balance Assets:Bank 100 USD\n";
    client.open_document(&uri, source);

    let id = client.next_request_id();
    let req = lsp_server::Request {
        id: id.clone(),
        method: <CodeLensRequest as lsp_types::request::Request>::METHOD.to_string(),
        params: serde_json::to_value(CodeLensParams {
            text_document: TextDocumentIdentifier {
                uri: uri.parse().unwrap(),
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        })
        .unwrap(),
    };
    client.raw_send_request(req).expect("send codeLens request");

    let mut diagnostic_payloads: Vec<lsp_types::PublishDiagnosticsParams> = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(15);
    let resp = loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let msg = client
            .recv_with_timeout(remaining)
            .expect("timed out waiting for codeLens response");
        match msg {
            lsp_server::Message::Response(r) if r.id == id => break r,
            lsp_server::Message::Notification(n)
                if n.method == "textDocument/publishDiagnostics" =>
            {
                let p: lsp_types::PublishDiagnosticsParams =
                    serde_json::from_value(n.params).unwrap();
                diagnostic_payloads.push(p);
            }
            _ => {}
        }
    };

    let result = harness::response_ok(resp).expect("codeLens returned a result");
    let lenses: Option<Vec<lsp_types::CodeLens>> = serde_json::from_value(result).unwrap();
    let lenses = lenses.expect("lenses emitted on a non-empty document");

    // Verify the validator emitted an E2001 (balance assertion failed)
    // diagnostic — otherwise the test premise is broken.
    let latest_payload = diagnostic_payloads
        .iter()
        .rev()
        .find(|p| same_file(&p.uri, &uri))
        .unwrap_or_else(|| {
            panic!(
                "no publishDiagnostics arrived for {uri}; captured \
                 payloads: {:?}",
                diagnostic_payloads
                    .iter()
                    .map(|p| p.uri.as_str())
                    .collect::<Vec<_>>()
            )
        });
    let balance_error = latest_payload.diagnostics.iter().find(|d| {
        d.severity == Some(lsp_types::DiagnosticSeverity::ERROR)
            && matches!(
                &d.code,
                Some(lsp_types::NumberOrString::String(s)) if s == "E2001",
            )
    });
    let balance_error = balance_error.unwrap_or_else(|| {
        panic!(
            "test premise: validator must emit an E2001 for `balance \
             Assets:Bank 100 USD` against a 50 USD deposit. captured \
             diagnostics: {:?}",
            latest_payload.diagnostics
        )
    });

    // The balance lens for that line must be ⚠.
    let balance_lens = lenses
        .iter()
        .find(|l| {
            l.range.start.line == balance_error.range.start.line
                && l.command
                    .as_ref()
                    .is_some_and(|c| c.title.contains("Balance:"))
        })
        .unwrap_or_else(|| {
            panic!(
                "no balance lens emitted at line {} (where the E2001 \
                 lives). lenses: {:?}",
                balance_error.range.start.line, lenses
            )
        });
    let cmd = balance_lens.command.as_ref().expect("ships resolved");
    assert!(
        cmd.title.contains('⚠') && cmd.title.contains("see diagnostic"),
        "real validator failure (E2001) MUST surface as ⚠ on the \
         balance lens. got {:?}",
        cmd.title
    );
}

/// Replacement for the unit-level
/// `test_code_lens_balance_uses_full_ledger_in_multi_file_mode` deleted
/// in #1265. That test fed the old lens a multi-file directives
/// snapshot directly and asserted the lens used cross-file aggregation
/// (issue #470 coverage). The new lens reads from the validator's
/// diagnostic cache; cross-file aggregation now lives in the validator,
/// not the lens.
///
/// This protocol test pins the end-to-end story: a journal that
/// includes two files, where file A asserts a balance that's only
/// correct when file B's offsetting transaction is considered, must
/// produce a `✓` lens on file A. Without multi-file aggregation, the
/// validator would emit `E2001` on file A and the lens would render
/// `⚠`. The test passing means the validator's cross-file overlay
/// AND the lens's verdict propagation both work.
///
#[test]
fn multi_file_balance_lens_reflects_cross_file_aggregation() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let journal_path = tmp.path().join("journal.beancount");
    let bank_path = tmp.path().join("bank.beancount");
    let credit_card_path = tmp.path().join("credit_card.beancount");

    // bank.beancount asserts 4950 USD — only correct if credit_card.beancount's
    // -50 USD transfer is visible.
    std::fs::write(
        &bank_path,
        "2024-01-01 open Assets:Bank:Checking USD\n\
         2024-01-01 open Income:Salary\n\
         2024-01-15 * \"Paycheck\"\n  \
           Assets:Bank:Checking   5000 USD\n  \
           Income:Salary\n\
         2024-01-21 balance Assets:Bank:Checking 4950 USD\n",
    )
    .expect("write bank.beancount");
    std::fs::write(
        &credit_card_path,
        "2024-01-01 open Liabilities:Credit-Card\n\
         2024-01-20 * \"Pay off credit card\"\n  \
           Assets:Bank:Checking  -50 USD\n  \
           Liabilities:Credit-Card\n",
    )
    .expect("write credit_card.beancount");
    std::fs::write(
        &journal_path,
        format!(
            "include \"{}\"\ninclude \"{}\"\n",
            // Relative, because a backslash is an ESCAPE inside a beancount
            // string: an absolute Windows path embedded here parses as
            // `C:Users<tab>...`, the include never resolves, and the test waits
            // for a diagnostic that is never produced. Real ledgers are written
            // this way too.
            include_name(&bank_path),
            include_name(&credit_card_path)
        ),
    )
    .expect("write journal.beancount");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path));
    client.initialize();

    let bank_uri = uri_for(&bank_path);
    let source = std::fs::read_to_string(&bank_path).expect("read bank");
    client.open_document(&bank_uri, &source);

    let id = client.next_request_id();
    let req = lsp_server::Request {
        id: id.clone(),
        method: <CodeLensRequest as lsp_types::request::Request>::METHOD.to_string(),
        params: serde_json::to_value(CodeLensParams {
            text_document: TextDocumentIdentifier {
                uri: bank_uri.parse().unwrap(),
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        })
        .unwrap(),
    };
    client.raw_send_request(req).expect("send codeLens request");

    let mut diagnostic_payloads: Vec<lsp_types::PublishDiagnosticsParams> = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(15);
    let resp = loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let msg = client
            .recv_with_timeout(remaining)
            .expect("timed out waiting for codeLens response");
        match msg {
            lsp_server::Message::Response(r) if r.id == id => break r,
            lsp_server::Message::Notification(n)
                if n.method == "textDocument/publishDiagnostics" =>
            {
                let p: lsp_types::PublishDiagnosticsParams =
                    serde_json::from_value(n.params).unwrap();
                diagnostic_payloads.push(p);
            }
            _ => {}
        }
    };

    let result = harness::response_ok(resp).expect("codeLens returned a result");
    let lenses: Option<Vec<lsp_types::CodeLens>> = serde_json::from_value(result).unwrap();
    let lenses = lenses.expect("lenses emitted");

    // bank.beancount's diagnostics must contain no E2001 for the
    // balance: the validator saw both files via the journal and
    // accepted the assertion.
    let bank_diags = diagnostic_payloads
        .iter()
        .rev()
        .find(|p| same_file(&p.uri, &bank_uri))
        .unwrap_or_else(|| {
            panic!(
                "no publishDiagnostics for {bank_uri}; captured: {:?}",
                diagnostic_payloads
                    .iter()
                    .map(|p| p.uri.as_str())
                    .collect::<Vec<_>>()
            )
        });
    let unexpected_balance_error = bank_diags.diagnostics.iter().find(|d| {
        d.severity == Some(lsp_types::DiagnosticSeverity::ERROR)
            && matches!(
                &d.code,
                Some(lsp_types::NumberOrString::String(s)) if s == "E2001",
            )
    });
    assert!(
        unexpected_balance_error.is_none(),
        "multi-file validator should have aggregated the -50 USD from \
         credit_card.beancount; got an unexpected E2001 on bank.beancount: {:?}",
        unexpected_balance_error,
    );

    let balance_lens = lenses
        .iter()
        .find(|l| {
            l.command
                .as_ref()
                .is_some_and(|c| c.title.contains("Balance:"))
        })
        .expect("balance lens emitted");
    let cmd = balance_lens.command.as_ref().expect("ships resolved");
    assert!(
        cmd.title.contains('✓') && cmd.title.contains("4950"),
        "multi-file aggregation makes the assertion hold; lens must \
         reflect the validator's ✓ verdict. got {:?}",
        cmd.title
    );
}

/// Regression for F1 from the round-3 deep review: when a journal is
/// loaded AND the user opens a `.beancount` file that is NOT part of
/// the journal, `handle_code_lens_request`'s `contains_file` gate
/// must fall back to single-file mode rather than feed the lens the
/// other ledger's bookkeeping.
///
/// Pre-fix the snapshot was used unconditionally, so a scratch file
/// asserting `balance Assets:Bank 1000 USD` would render ⚠ against
/// the journal's (unrelated) Assets:Bank balance, with no diagnostic
/// to explain the warning.
#[test]
fn scratch_file_not_in_journal_uses_single_file_mode() {
    // Write a journal whose Assets:Bank ends 2024 at 100 USD.
    let tmp = tempfile::tempdir().expect("tempdir");
    let journal_path = tmp.path().join("journal.beancount");
    std::fs::write(
        &journal_path,
        "2024-01-01 open Assets:Bank USD\n\
         2024-01-01 open Income:Salary\n\
         2024-01-15 * \"Paycheck\"\n  \
           Assets:Bank   100 USD\n  \
           Income:Salary\n",
    )
    .expect("write journal");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path));
    client.initialize();

    // Now open a SCRATCH file (different path, NOT in the journal)
    // that asserts a balance the journal would fail (1000 USD). The
    // scratch file's own postings sum to 1000 USD; in single-file
    // mode the lens shows ✓. Pre-fix the snapshot path would have
    // shown ⚠ because the journal's Assets:Bank ends at 100.
    let scratch_uri = test_uri("scratch_not_in_journal.beancount");
    client.open_document(
        &scratch_uri,
        "2024-01-01 open Assets:Bank USD\n\
         2024-01-01 open Income:Other\n\
         2024-02-01 * \"Scratch deposit\"\n  \
           Assets:Bank   1000 USD\n  \
           Income:Other\n\
         2024-02-02 balance Assets:Bank 1000 USD\n",
    );

    let lenses: Option<Vec<lsp_types::CodeLens>> =
        client.request::<CodeLensRequest>(CodeLensParams {
            text_document: TextDocumentIdentifier {
                uri: scratch_uri.parse().unwrap(),
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        });
    let lenses = lenses.expect("scratch file has directives, lenses emitted");

    let balance_lens = lenses
        .iter()
        .find(|l| {
            l.command
                .as_ref()
                .is_some_and(|c| c.title.contains("Balance:"))
        })
        .expect("balance lens emitted on the scratch file");
    let cmd = balance_lens
        .command
        .as_ref()
        .expect("balance lens carries a command");
    assert!(
        cmd.title.contains('✓'),
        "scratch file's balance is valid against ITS OWN postings; \
         the contains_file gate must keep the journal's snapshot \
         from leaking into the scratch lens. got {:?}",
        cmd.title
    );
}

/// Reproduction for #1408: `completionItem/resolve` must return a SINGLE
/// `CompletionItem` (not an array — a protocol violation), and when a
/// `journalFile` is configured its documentation must aggregate over the whole
/// loaded ledger, not the ephemeral buffer the completion was triggered in.
#[test]
fn completion_resolve_returns_single_item_and_uses_journal() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let journal_path = tmp.path().join("main.beancount");
    std::fs::write(
        &journal_path,
        "2024-01-01 open Assets:Bank:Checking USD\n\
         2024-01-01 open Income:Salary\n\
         2024-01-15 * \"Paycheck\"\n  \
           Assets:Bank:Checking   5000 USD\n  \
           Income:Salary\n\
         2024-02-20 * \"Rent\"\n  \
           Assets:Bank:Checking  -1500 USD\n  \
           Expenses:Rent\n",
    )
    .expect("write journal");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path.clone()));
    client.initialize();

    // An *ephemeral* buffer distinct from the journal (mirrors a client's
    // __test__.bean completion buffer).
    let buf_uri = uri_for(&tmp.path().join("__buf__.beancount"));
    client.open_document(&buf_uri, "2024-03-01 * \"x\"\n  Assets:Bank:Checking\n");

    // Resolve an account completion item whose `data.uri` points at the
    // ephemeral buffer — resolve must still aggregate over the loaded journal.
    let item = serde_json::json!({
        "label": "Assets:Bank:Checking",
        "detail": "Account",
        "data": { "uri": buf_uri },
    });
    let id = client.next_request_id();
    let req = lsp_server::Request {
        id: id.clone(),
        method: <lsp_types::request::ResolveCompletionItem as lsp_types::request::Request>::METHOD
            .to_string(),
        params: item,
    };
    client.raw_send_request(req).expect("send resolve");
    let resp = client.expect_response(&id);
    let result = harness::response_ok(resp).expect("resolve returned a result");

    // Finding 1: the result must be a single object, not an array.
    assert!(
        result.is_object(),
        "completionItem/resolve must return a single CompletionItem object, got: {result}"
    );

    // Finding 2: documentation must reflect the loaded journal (2 txns, 3500 net).
    let resolved: lsp_types::CompletionItem =
        serde_json::from_value(result).expect("deserialize CompletionItem");
    // The ledger summary is also surfaced in `detail` (issue #1408), where
    // clients that don't render the documentation popup can still see it.
    let detail = resolved.detail.clone().expect("detail summary set");
    assert!(
        detail.contains("3500") && detail.contains("2 txns"),
        "detail should summarize the journal balance/count; got: {detail}"
    );
    let doc = match resolved.documentation {
        Some(lsp_types::Documentation::MarkupContent(m)) => m.value,
        other => panic!("expected markdown documentation, got {other:?}"),
    };
    assert!(
        doc.contains("2 transactions"),
        "resolve should aggregate over the journal (2 txns); got:\n{doc}"
    );
    assert!(
        doc.contains("3500"),
        "resolve should show the journal balance 5000-1500=3500; got:\n{doc}"
    );
}

/// Regression for #2: a validation error living in an `include`d file that the
/// user has NOT opened must still be surfaced — the server publishes
/// diagnostics for the included file's own URI. Pre-fix the error was filtered
/// out (only the open file's errors were kept) and the included file, having no
/// open buffer, never received a `publishDiagnostics`, so the problem was
/// completely invisible.
///
#[test]
fn included_file_validation_errors_are_published() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let journal_path = tmp.path().join("journal.beancount");
    let good_path = tmp.path().join("good.beancount");
    let bad_path = tmp.path().join("bad.beancount");

    // good.beancount opens the accounts so the only error in bad.beancount is
    // the unbalanced transaction (no unopened-account noise).
    std::fs::write(
        &good_path,
        "2024-01-01 open Assets:Cash USD\n2024-01-01 open Expenses:Food USD\n",
    )
    .expect("write good");
    // bad.beancount: an unbalanced transaction (-5 vs +3).
    std::fs::write(
        &bad_path,
        "2024-02-01 * \"unbalanced in include\"\n  \
           Assets:Cash   -5 USD\n  \
           Expenses:Food   3 USD\n",
    )
    .expect("write bad");
    std::fs::write(
        &journal_path,
        format!(
            "include \"{}\"\ninclude \"{}\"\n",
            // Relative, because a backslash is an ESCAPE inside a beancount
            // string: an absolute Windows path embedded here parses as
            // `C:Users<tab>...`, the include never resolves, and the test waits
            // for a diagnostic that is never produced. Real ledgers are written
            // this way too.
            include_name(&good_path),
            include_name(&bad_path)
        ),
    )
    .expect("write journal");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path));
    client.initialize();

    // Open ONLY good.beancount; bad.beancount stays unopened.
    let good_uri = uri_for(&good_path);
    let good_src = std::fs::read_to_string(&good_path).expect("read good");
    client.open_document(&good_uri, &good_src);

    let bad_uri = uri_for(&bad_path);

    // Drain publishDiagnostics until bad.beancount's (non-empty) arrive.
    let deadline = Instant::now() + Duration::from_secs(15);
    let mut seen: Vec<String> = Vec::new();
    let bad_diags = loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            break None;
        }
        let Some(msg) = client.recv_with_timeout(remaining) else {
            break None;
        };
        if let lsp_server::Message::Notification(n) = msg
            && n.method == "textDocument/publishDiagnostics"
        {
            let p: lsp_types::PublishDiagnosticsParams =
                serde_json::from_value(n.params).expect("valid publishDiagnostics");
            seen.push(p.uri.as_str().to_string());
            if same_file(&p.uri, &bad_uri) && !p.diagnostics.is_empty() {
                break Some(p);
            }
        }
    };

    let bad_diags = bad_diags.unwrap_or_else(|| {
        panic!("no non-empty publishDiagnostics for the unopened included file {bad_uri}; saw URIs: {seen:?}")
    });
    let has_unbalanced = bad_diags.diagnostics.iter().any(|d| {
        d.severity == Some(lsp_types::DiagnosticSeverity::ERROR)
            && matches!(&d.code, Some(lsp_types::NumberOrString::String(s)) if s == "E3001")
    });
    assert!(
        has_unbalanced,
        "expected an E3001 (unbalanced) diagnostic for the unopened included file {bad_uri}; got {:?}",
        bad_diags.diagnostics
    );
}

/// A workspace folder for root-discovery tests: `<tmp>/ws`, which the test
/// declares to the server with `initialize_with_workspace`.
///
/// Its parent `<tmp>` stands for everything above a real workspace
/// (`$HOME`, `/tmp`), so [`Self::plant_strays_for`] puts ledgers there that
/// would be adopted if the search reached them. The tests pass with them in
/// place, which is what makes them independent of whatever sits in the
/// machine's TMPDIR: a search bounded by the workspace cannot reach that
/// either.
struct StrayedWorkspace {
    tmp: tempfile::TempDir,
    ws: std::path::PathBuf,
}

impl StrayedWorkspace {
    fn new() -> Self {
        let tmp = tempfile::tempdir().expect("tempdir");
        let ws = tmp.path().join("ws");
        std::fs::create_dir_all(&ws).expect("mkdir ws");
        Self { tmp, ws }
    }

    fn path(&self) -> &std::path::Path {
        &self.ws
    }

    /// Ledgers above the workspace that include `target` and nothing else.
    /// One has a conventional root name, so the old unbounded search tried
    /// it before any include-declaring root inside the workspace, and it
    /// reaches `target`, so it would have been ADOPTED, leaving every account
    /// `target` uses reported as never opened.
    fn plant_strays_for(&self, target: &std::path::Path) {
        for name in ["main.beancount", "stray.beancount"] {
            std::fs::write(
                self.tmp.path().join(name),
                format!(
                    "include \"{}\"\n",
                    relative_include(self.tmp.path(), target)
                ),
            )
            .expect("write stray");
        }
    }
}

/// `target` as an `include` path relative to `from`, with `/` separators,
/// which the loader accepts on every platform.
fn relative_include(from: &std::path::Path, target: &std::path::Path) -> String {
    target
        .strip_prefix(from)
        .expect("target below from")
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

/// Drain every `publishDiagnostics` for `uri` and return its E1001s.
///
/// Waits up to a hard deadline for the FIRST publish, then only for a short
/// quiet window, so a test costs the server's actual latency rather than a
/// fixed timeout. Draining every publish rather than asserting on the first
/// matters: the server may publish an empty set before the validated one, and
/// stopping there satisfies "no E1001" without ever seeing the real answer.
fn drain_e1001_for(client: &mut LspTestClient, uri: &str) -> Vec<lsp_types::Diagnostic> {
    let hard_deadline = Instant::now() + Duration::from_secs(15);
    let quiet = Duration::from_millis(500);
    let mut publishes = 0usize;
    let mut offenders: Vec<lsp_types::Diagnostic> = Vec::new();
    while Instant::now() < hard_deadline {
        let wait = if publishes == 0 {
            hard_deadline.saturating_duration_since(Instant::now())
        } else {
            quiet
        };
        let Some(msg) = client.recv_with_timeout(wait) else {
            break;
        };
        if let lsp_server::Message::Notification(n) = msg
            && n.method == "textDocument/publishDiagnostics"
        {
            let p: lsp_types::PublishDiagnosticsParams =
                serde_json::from_value(n.params).expect("valid publishDiagnostics");
            if same_file(&p.uri, uri) {
                publishes += 1;
                offenders.extend(p.diagnostics.into_iter().filter(|d| {
                    matches!(&d.code, Some(lsp_types::NumberOrString::String(s)) if s == "E1001")
                }));
            }
        }
    }
    assert!(publishes > 0, "no publishDiagnostics for {uri}");
    offenders
}

/// Regression for #2285: in SINGLE-FILE mode (no `rustledger.journalFile`),
/// an `open` directive living in an `include`d file must still count.
///
/// The reporter's case exactly: `rledger check` on the same file reports no
/// errors while the LSP reports "Account Assets:Cash was never opened". A
/// false error in the editor against a file the CLI calls clean is the worst
/// shape of wrong: the tool contradicts itself, and the one the user is
/// looking at is the one that is wrong.
#[test]
fn issue_2285_open_in_an_included_file_counts_without_a_journal_file() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let root_path = tmp.path().join("m1.beancount");
    let accounts_path = tmp.path().join("m1-accounts.beancount");

    std::fs::write(&accounts_path, "2025-01-01 open Assets:Cash\n").expect("write accounts");
    std::fs::write(
        &root_path,
        format!(
            "include \"{}\"\n2026-01-01 balance Assets:Cash               0.00 EUR\n",
            include_name(&accounts_path)
        ),
    )
    .expect("write root");

    // No journal file: single-file mode, the path most users follow and the
    // one the reporter was on.
    let mut client = LspTestClient::spawn();
    client.initialize();

    let root_uri = uri_for(&root_path);
    let root_src = std::fs::read_to_string(&root_path).expect("read root");
    client.open_document(&root_uri, &root_src);

    let offenders = drain_e1001_for(&mut client, &root_uri);
    assert!(
        offenders.is_empty(),
        "E1001 for an account opened in an included file; `rledger check` reports this file clean. got: {offenders:?}"
    );
}

/// #2285 for the file a user is far more likely to have open: a sub-file that
/// declares no includes of its own.
///
/// `ledger/2025-01.beancount` cannot be its own root, so the server looks
/// upward for a conventionally named one and adopts it once it proves to
/// reach this file. Without that, the reported `E1001` survives for everyone
/// who opens a transactions file rather than the root.
#[test]
fn issue_2285_a_sub_file_finds_its_root_upward() {
    let tmp = StrayedWorkspace::new();
    let sub_dir = tmp.path().join("ledger");
    std::fs::create_dir_all(&sub_dir).expect("mkdir");

    let accounts_path = tmp.path().join("accounts.beancount");
    let sub_path = sub_dir.join("2025-01.beancount");
    let root_path = tmp.path().join("main.beancount");

    std::fs::write(
        &accounts_path,
        "2025-01-01 open Assets:Cash EUR\n2025-01-01 open Expenses:Food EUR\n",
    )
    .expect("write accounts");
    std::fs::write(
        &sub_path,
        "2026-01-01 * \"lunch\"\n  Assets:Cash   -5 EUR\n  Expenses:Food  5 EUR\n",
    )
    .expect("write sub");
    std::fs::write(
        &root_path,
        format!(
            "include \"{}\"\ninclude \"ledger/2025-01.beancount\"\n",
            include_name(&accounts_path)
        ),
    )
    .expect("write root");

    tmp.plant_strays_for(&sub_path);

    let mut client = LspTestClient::spawn();
    client.initialize_with_workspace(&[tmp.path()]);

    let sub_uri = uri_for(&sub_path);
    let sub_src = std::fs::read_to_string(&sub_path).expect("read sub");
    client.open_document(&sub_uri, &sub_src);

    let offenders = drain_e1001_for(&mut client, &sub_uri);
    assert!(
        offenders.is_empty(),
        "E1001 in a sub-file whose accounts are opened in a sibling include; got: {offenders:?}"
    );
}

/// The upward search must not adopt a root that has nothing to do with the
/// file, which is what `contains_file` is for.
///
/// A stray `main.beancount` higher up the tree is common: one repo, several
/// unrelated ledgers. Adopting it is not visible in the opened file's own
/// diagnostics -- a file the ledger does not contain falls back to single-file
/// validation and looks the same either way -- so this asserts the part that
/// does show: adoption is STICKY, and a wrong one locks out the real root for
/// the rest of the session.
///
/// The first draft asserted on the opened file's diagnostics and passed with
/// `contains_file` removed.
#[test]
fn issue_2285_an_unrelated_root_upward_is_not_adopted() {
    let tmp = StrayedWorkspace::new();

    // Ledger A, unrelated, with the conventional name the upward search finds.
    let other_dir = tmp.path().join("other");
    std::fs::create_dir_all(&other_dir).expect("mkdir other");
    std::fs::write(
        other_dir.join("leaf.beancount"),
        "2025-01-01 open Assets:Other EUR\n",
    )
    .expect("write leaf");
    std::fs::write(
        tmp.path().join("main.beancount"),
        "include \"other/leaf.beancount\"\n",
    )
    .expect("write unrelated root");

    // Ledger B, the real one, rooted at a name discovery does not know.
    let proj = tmp.path().join("proj");
    std::fs::create_dir_all(&proj).expect("mkdir proj");
    std::fs::write(
        proj.join("accounts.beancount"),
        "2025-01-01 open Assets:Cash EUR\n",
    )
    .expect("write accounts");
    let real_root = proj.join("m1.beancount");
    std::fs::write(
        &real_root,
        "include \"accounts.beancount\"\n2026-01-01 balance Assets:Cash 0.00 EUR\n",
    )
    .expect("write real root");
    let sub_path = proj.join("txns.beancount");
    std::fs::write(&sub_path, "2026-02-01 balance Assets:Cash 0.00 EUR\n").expect("write sub");

    tmp.plant_strays_for(&sub_path);

    let mut client = LspTestClient::spawn();
    client.initialize_with_workspace(&[tmp.path()]);

    // Opening the sub-file first is what triggers the upward search, and
    // ledger A is what it finds. Without `contains_file` that gets adopted.
    let sub_uri = uri_for(&sub_path);
    let sub_src = std::fs::read_to_string(&sub_path).expect("read sub");
    client.open_document(&sub_uri, &sub_src);
    let _ = drain_e1001_for(&mut client, &sub_uri);

    // Now the real root. It can only be adopted if the unrelated one did not
    // already claim `journal_file`.
    let root_uri = uri_for(&real_root);
    let root_src = std::fs::read_to_string(&real_root).expect("read real root");
    client.open_document(&root_uri, &root_src);

    let offenders = drain_e1001_for(&mut client, &root_uri);
    assert!(
        offenders.is_empty(),
        "an unrelated root upward was adopted and locked out the real one; got: {offenders:?}"
    );
}

/// Adopting a root must correct the files that are ALREADY open.
///
/// A user opens their transactions file first and sees its accounts reported
/// unopened, then opens the root to find out why. Adoption fires on that
/// second open and fixes the ledger, but only the second file was
/// republished, so the first sat there contradicting the ledger until it was
/// touched. The wrong diagnostic is exactly the one the user went looking at
/// the root to explain.
///
/// The root lives in a SIBLING directory, which is what keeps this reachable
/// now that unconventionally named roots are discovered: the search walks
/// ancestors, so a root beside the data directory rather than above it is
/// still invisible until it is opened. An earlier fixture put the root one
/// level up, and once discovery found it there was no "before" state left to
/// correct; the test said so rather than passing vacuously.
#[test]
fn issue_2285_adoption_corrects_documents_already_open() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let data = tmp.path().join("data");
    let roots = tmp.path().join("roots");
    std::fs::create_dir_all(&data).expect("mkdir data");
    std::fs::create_dir_all(&roots).expect("mkdir roots");

    std::fs::write(
        data.join("accounts.beancount"),
        "2025-01-01 open Assets:Cash EUR\n2025-01-01 open Expenses:Food EUR\n",
    )
    .expect("write accounts");
    let sub_path = data.join("txns.beancount");
    std::fs::write(
        &sub_path,
        "2026-01-01 * \"lunch\"\n  Assets:Cash   -5 EUR\n  Expenses:Food  5 EUR\n",
    )
    .expect("write sub");
    let root_path = roots.join("m1.beancount");
    std::fs::write(
        &root_path,
        "include \"../data/accounts.beancount\"\ninclude \"../data/txns.beancount\"\n",
    )
    .expect("write root");

    let mut client = LspTestClient::spawn();
    client.initialize();

    let sub_uri = uri_for(&sub_path);
    let sub_src = std::fs::read_to_string(&sub_path).expect("read sub");
    client.open_document(&sub_uri, &sub_src);

    // Single-file mode: the accounts really do look unopened from here. If
    // this is ever empty the test has stopped exercising the correction.
    let before = drain_e1001_for(&mut client, &sub_uri);
    assert!(
        !before.is_empty(),
        "expected the pre-adoption false E1001s; the fixture no longer sets up the case"
    );

    let root_uri = uri_for(&root_path);
    let root_src = std::fs::read_to_string(&root_path).expect("read root");
    client.open_document(&root_uri, &root_src);

    // The LAST word on the sub-file, not any publish: the stale set is still
    // in the stream ahead of the corrected one.
    let hard_deadline = Instant::now() + Duration::from_secs(15);
    let quiet = Duration::from_millis(500);
    let mut latest: Option<Vec<lsp_types::Diagnostic>> = None;
    while Instant::now() < hard_deadline {
        let wait = if latest.is_none() {
            hard_deadline.saturating_duration_since(Instant::now())
        } else {
            quiet
        };
        let Some(msg) = client.recv_with_timeout(wait) else {
            break;
        };
        if let lsp_server::Message::Notification(n) = msg
            && n.method == "textDocument/publishDiagnostics"
        {
            let p: lsp_types::PublishDiagnosticsParams =
                serde_json::from_value(n.params).expect("valid publishDiagnostics");
            if same_file(&p.uri, &sub_uri) {
                latest = Some(p.diagnostics);
            }
        }
    }

    let latest = latest.expect("the already-open file was never republished after adoption");
    let unopened: Vec<_> = latest
        .iter()
        .filter(|d| matches!(&d.code, Some(lsp_types::NumberOrString::String(s)) if s == "E1001"))
        .collect();
    assert!(
        unopened.is_empty(),
        "an already-open file kept its pre-adoption diagnostics; got: {unopened:?}"
    );
}

/// A sub-file whose root is not conventionally named still finds it.
///
/// `discover_journal_upward_within` only knows `main.bean`, `ledger.beancount` and
/// the rest, so the reporter's own root, `m1.beancount`, was invisible to it.
/// Opening `ledger/2025-01.beancount` under such a ledger kept reporting
/// accounts as never opened: the same #2285 error, for everyone whose root
/// happens to be called something else.
#[test]
fn a_sub_file_finds_an_unconventionally_named_root() {
    let tmp = StrayedWorkspace::new();
    let sub_dir = tmp.path().join("ledger");
    std::fs::create_dir_all(&sub_dir).expect("mkdir");

    std::fs::write(
        tmp.path().join("accounts.beancount"),
        "2025-01-01 open Assets:Cash EUR\n2025-01-01 open Expenses:Food EUR\n",
    )
    .expect("write accounts");
    let sub_path = sub_dir.join("2025-01.beancount");
    std::fs::write(
        &sub_path,
        "2026-01-01 * \"lunch\"\n  Assets:Cash   -5 EUR\n  Expenses:Food  5 EUR\n",
    )
    .expect("write sub");
    // Deliberately a name no discovery list contains.
    std::fs::write(
        tmp.path().join("m1.beancount"),
        "include \"accounts.beancount\"\ninclude \"ledger/2025-01.beancount\"\n",
    )
    .expect("write root");

    tmp.plant_strays_for(&sub_path);

    let mut client = LspTestClient::spawn();
    client.initialize_with_workspace(&[tmp.path()]);

    let sub_uri = uri_for(&sub_path);
    let sub_src = std::fs::read_to_string(&sub_path).expect("read sub");
    client.open_document(&sub_uri, &sub_src);

    let offenders = drain_e1001_for(&mut client, &sub_uri);
    assert!(
        offenders.is_empty(),
        "E1001 under a root named `m1.beancount`; got: {offenders:?}"
    );
}

/// Probing a root against one file must not disqualify it for another.
///
/// Whether a root qualifies depends on the file being opened, so the answer
/// cannot be cached as a flat "rejected". It was, and the result was that a
/// root probed while looking for one file could never be adopted for any
/// other, including for ITSELF: open a scratch file first and the real ledger
/// stayed broken for the rest of the session.
#[test]
fn a_root_probed_for_one_file_is_still_adoptable_for_another() {
    let tmp = tempfile::tempdir().expect("tempdir");
    std::fs::write(
        tmp.path().join("accounts.beancount"),
        "2025-01-01 open Assets:Cash EUR\n2025-01-01 open Expenses:Food EUR\n",
    )
    .expect("write accounts");
    let txns = tmp.path().join("txns.beancount");
    std::fs::write(
        &txns,
        "2026-01-01 * \"lunch\"\n  Assets:Cash   -5 EUR\n  Expenses:Food  5 EUR\n",
    )
    .expect("write txns");
    std::fs::write(
        tmp.path().join("m1.beancount"),
        "include \"accounts.beancount\"\ninclude \"txns.beancount\"\n",
    )
    .expect("write root");

    // Not part of that ledger, and opened first, so the root is probed against
    // it and found not to reach it.
    let scratch = tmp.path().join("scratch.beancount");
    std::fs::write(&scratch, "2026-03-01 balance Assets:Other 0.00 EUR\n").expect("write scratch");

    let mut client = LspTestClient::spawn();
    client.initialize();

    let scratch_uri = uri_for(&scratch);
    let scratch_src = std::fs::read_to_string(&scratch).expect("read scratch");
    client.open_document(&scratch_uri, &scratch_src);
    // Its account really is unopened, so this is correct and only here to make
    // sure the probe has happened before the next open.
    let _ = drain_e1001_for(&mut client, &scratch_uri);

    let txns_uri = uri_for(&txns);
    let txns_src = std::fs::read_to_string(&txns).expect("read txns");
    client.open_document(&txns_uri, &txns_src);

    let offenders = drain_e1001_for(&mut client, &txns_uri);
    assert!(
        offenders.is_empty(),
        "a root probed against an unrelated file first was never adoptable again; got: {offenders:?}"
    );
}

/// A master ledger beats a nested sub-ledger that also reaches the file.
///
/// A master that includes self-contained sub-ledgers, each usable on its own,
/// is a legitimate beancount layout (#1546). Both roots reach the file, so the
/// order candidates are tried in decides which one answers, and the master is
/// the one that gives complete cross-file validation: adopting the inner
/// ledger validates against a partial one and reports accounts the master
/// opens as never opened, which is #2285 again by another route.
///
/// The ordering that produces this is by source, conventional names before
/// include-declaring files, rather than by distance. `discover_journal_upward_within`
/// documents "nearest wins" for its own search and this deliberately does not
/// extend that across sources, because nearest and most-complete point in
/// opposite directions here.
#[test]
fn a_master_ledger_beats_a_nested_sub_ledger() {
    let tmp = StrayedWorkspace::new();
    let sub = tmp.path().join("sub");
    std::fs::create_dir_all(&sub).expect("mkdir");

    std::fs::write(
        tmp.path().join("accounts.beancount"),
        "2025-01-01 open Assets:Cash EUR\n",
    )
    .expect("write accounts");
    let txns = sub.join("txns.beancount");
    std::fs::write(
        &txns,
        "2026-01-01 * \"x\"\n  Assets:Cash   -5 EUR\n  Expenses:Food  5 EUR\n",
    )
    .expect("write txns");

    // The master opens BOTH accounts.
    std::fs::write(
        tmp.path().join("main.beancount"),
        "2025-01-01 open Expenses:Food EUR\ninclude \"accounts.beancount\"\ninclude \"sub/txns.beancount\"\n",
    )
    .expect("write master");
    // The nested root opens only one, so adopting it leaves the other
    // reported as never opened.
    std::fs::write(
        sub.join("m1.beancount"),
        "include \"../accounts.beancount\"\ninclude \"txns.beancount\"\n",
    )
    .expect("write nested");

    tmp.plant_strays_for(&txns);

    let mut client = LspTestClient::spawn();
    client.initialize_with_workspace(&[tmp.path()]);

    let txns_uri = uri_for(&txns);
    let txns_src = std::fs::read_to_string(&txns).expect("read txns");
    client.open_document(&txns_uri, &txns_src);

    let offenders = drain_e1001_for(&mut client, &txns_uri);
    assert!(
        offenders.is_empty(),
        "the nested sub-ledger answered instead of the master, so an account \
         the master opens reads as never opened; got: {offenders:?}"
    );
}

/// A root ABOVE the workspace is never read, even one that would be the right
/// answer: the search stops at the workspace folder that contains the file.
///
/// Asserts the visible consequence: the root that would have opened the
/// account is not adopted, so the account still reads as never opened. With
/// the old unbounded search this root was found (it has a conventional name,
/// one level above the workspace) and this assertion fails.
#[test]
fn a_root_above_the_workspace_is_not_read() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let ws = tmp.path().join("ws");
    std::fs::create_dir_all(&ws).expect("mkdir ws");
    let accounts = tmp.path().join("accounts.beancount");
    std::fs::write(&accounts, "2025-01-01 open Assets:Cash EUR\n").expect("write accounts");
    let sub_path = ws.join("txns.beancount");
    std::fs::write(&sub_path, "2026-01-01 balance Assets:Cash 0.00 EUR\n").expect("write sub");
    std::fs::write(
        tmp.path().join("main.beancount"),
        format!(
            "include \"{}\"\ninclude \"{}\"\n",
            include_name(&accounts),
            relative_include(tmp.path(), &sub_path)
        ),
    )
    .expect("write root above the workspace");

    let mut client = LspTestClient::spawn();
    client.initialize_with_workspace(&[ws.as_path()]);

    let sub_uri = uri_for(&sub_path);
    let sub_src = std::fs::read_to_string(&sub_path).expect("read sub");
    client.open_document(&sub_uri, &sub_src);

    let offenders = drain_e1001_for(&mut client, &sub_uri);
    assert!(
        !offenders.is_empty(),
        "a root above the workspace was read and adopted"
    );
}

/// The opt-out for the case above: a configured `journalFile` is loaded
/// wherever it is, workspace or not, because the user named it.
#[test]
fn a_configured_journal_file_above_the_workspace_is_used() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let ws = tmp.path().join("ws");
    std::fs::create_dir_all(&ws).expect("mkdir ws");
    let accounts = tmp.path().join("accounts.beancount");
    std::fs::write(&accounts, "2025-01-01 open Assets:Cash EUR\n").expect("write accounts");
    let sub_path = ws.join("txns.beancount");
    std::fs::write(&sub_path, "2026-01-01 balance Assets:Cash 0.00 EUR\n").expect("write sub");
    let root = tmp.path().join("books.beancount");
    std::fs::write(
        &root,
        format!(
            "include \"{}\"\ninclude \"{}\"\n",
            include_name(&accounts),
            relative_include(tmp.path(), &sub_path)
        ),
    )
    .expect("write root");

    let mut client = LspTestClient::spawn_with_journal(Some(root));
    client.initialize_with_workspace(&[ws.as_path()]);

    let sub_uri = uri_for(&sub_path);
    let sub_src = std::fs::read_to_string(&sub_path).expect("read sub");
    client.open_document(&sub_uri, &sub_src);

    let offenders = drain_e1001_for(&mut client, &sub_uri);
    assert!(
        offenders.is_empty(),
        "the configured journal was not used; got: {offenders:?}"
    );
}

/// Single-file mode (no workspace folder) stops at the file's VCS root: a
/// root inside the repository is found, a stray above it is not.
///
/// The `.git` is what makes this hermetic: the search cannot climb past it
/// into the machine's TMPDIR whatever that holds. Rule 3 (no VCS root: only
/// the file's own directory) depends on `$HOME`, so it is pinned by the unit
/// tests that can inject it (`root_search_ceiling`'s, and the main loop's).
#[test]
fn single_file_mode_stops_at_the_vcs_root() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let repo = tmp.path().join("repo");
    let sub = repo.join("ledger");
    std::fs::create_dir_all(&sub).expect("mkdir");
    std::fs::create_dir(repo.join(".git")).expect("mkdir .git");
    std::fs::write(
        repo.join("accounts.beancount"),
        "2025-01-01 open Assets:Cash EUR\n2025-01-01 open Expenses:Food EUR\n",
    )
    .expect("write accounts");
    let sub_path = sub.join("2025-01.beancount");
    std::fs::write(
        &sub_path,
        "2026-01-01 * \"lunch\"\n  Assets:Cash   -5 EUR\n  Expenses:Food  5 EUR\n",
    )
    .expect("write sub");
    std::fs::write(
        repo.join("m1.beancount"),
        "include \"accounts.beancount\"\ninclude \"ledger/2025-01.beancount\"\n",
    )
    .expect("write root");
    // Above the repository, and conventionally named, so the old search
    // tried it first and adopted it.
    std::fs::write(
        tmp.path().join("main.beancount"),
        format!("include \"{}\"\n", relative_include(tmp.path(), &sub_path)),
    )
    .expect("write stray");

    let mut client = LspTestClient::spawn();
    client.initialize();

    let sub_uri = uri_for(&sub_path);
    let sub_src = std::fs::read_to_string(&sub_path).expect("read sub");
    client.open_document(&sub_uri, &sub_src);

    let offenders = drain_e1001_for(&mut client, &sub_uri);
    assert!(
        offenders.is_empty(),
        "the in-repository root was not the one adopted; got: {offenders:?}"
    );
}

/// A root that will not load must not be adopted, because adoption is sticky.
///
/// `journal_file.is_some()` is what stops a second adoption, so pinning it to
/// a path that failed to load would lock the session out of the real root for
/// good: every later file would keep falling through to single-file mode and
/// keep reporting #2285's false `E1001`.
///
/// Asserts a POSITIVE consequence of adoption rather than the absence of a
/// diagnostic: the error in the unopened included file is published under its
/// own URI, which can only happen once the ledger is loaded. An
/// absence-assertion is satisfied by an empty publish and so cannot tell
/// "clean" from "never checked" -- the first draft of this test passed with
/// the guard removed for exactly that reason.
#[test]
fn issue_2285_a_failed_adoption_does_not_block_the_real_root() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let broken_path = tmp.path().join("broken.beancount");
    std::fs::write(&broken_path, "include \"does-not-exist.beancount\"\n").expect("write broken");

    let good_path = tmp.path().join("m1.beancount");
    let included_path = tmp.path().join("m1-included.beancount");
    std::fs::write(
        &included_path,
        "2025-01-01 open Assets:Cash USD\n         2025-01-01 open Expenses:Food USD\n         2025-02-01 * \"unbalanced in the include\"\n  \
           Assets:Cash   -5 USD\n  \
           Expenses:Food   3 USD\n",
    )
    .expect("write included");
    std::fs::write(
        &good_path,
        format!("include \"{}\"\n", include_name(&included_path)),
    )
    .expect("write good");

    let mut client = LspTestClient::spawn();
    client.initialize();

    // The unloadable one first, so it gets the chance to pin `journal_file`.
    let broken_uri = uri_for(&broken_path);
    let broken_src = std::fs::read_to_string(&broken_path).expect("read broken");
    client.open_document(&broken_uri, &broken_src);

    let good_uri = uri_for(&good_path);
    let good_src = std::fs::read_to_string(&good_path).expect("read good");
    client.open_document(&good_uri, &good_src);

    // The include is never opened, so a diagnostic under its URI proves the
    // ledger was loaded, which proves the real root was adopted.
    let included_uri = uri_for(&included_path);
    let deadline = Instant::now() + Duration::from_secs(15);
    let mut seen: Vec<String> = Vec::new();
    let mut found = false;
    while Instant::now() < deadline && !found {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let Some(msg) = client.recv_with_timeout(remaining) else {
            break;
        };
        if let lsp_server::Message::Notification(n) = msg
            && n.method == "textDocument/publishDiagnostics"
        {
            let p: lsp_types::PublishDiagnosticsParams =
                serde_json::from_value(n.params).expect("valid publishDiagnostics");
            seen.push(p.uri.as_str().to_string());
            if same_file(&p.uri, &included_uri) && !p.diagnostics.is_empty() {
                found = true;
            }
        }
    }

    assert!(
        found,
        "a failed adoption pinned `journal_file` and locked out the real root: \
         no diagnostics for the unopened include {included_uri}; saw {seen:?}"
    );
}

/// Companion to the above: once the error in the unopened included file is
/// fixed, its diagnostics must be explicitly CLEARED (an empty publish), not
/// left lingering in the client. Exercises `publish_cross_file_diagnostics`'s
/// stale-clearing path via a watched-file change that reloads the journal.
#[test]
fn included_file_diagnostics_are_cleared_when_fixed() {
    use lsp_types::{DidChangeWatchedFilesParams, FileChangeType, FileEvent};

    let tmp = tempfile::tempdir().expect("tempdir");
    let journal_path = tmp.path().join("journal.beancount");
    let good_path = tmp.path().join("good.beancount");
    let bad_path = tmp.path().join("bad.beancount");
    std::fs::write(
        &good_path,
        "2024-01-01 open Assets:Cash USD\n2024-01-01 open Expenses:Food USD\n",
    )
    .expect("write good");
    // Start unbalanced (-5 vs +3).
    std::fs::write(
        &bad_path,
        "2024-02-01 * \"x\"\n  Assets:Cash   -5 USD\n  Expenses:Food   3 USD\n",
    )
    .expect("write bad");
    std::fs::write(
        &journal_path,
        format!(
            "include \"{}\"\ninclude \"{}\"\n",
            // Relative, because a backslash is an ESCAPE inside a beancount
            // string: an absolute Windows path embedded here parses as
            // `C:Users<tab>...`, the include never resolves, and the test waits
            // for a diagnostic that is never produced. Real ledgers are written
            // this way too.
            include_name(&good_path),
            include_name(&bad_path)
        ),
    )
    .expect("write journal");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path));
    client.initialize();
    let good_uri = uri_for(&good_path);
    client.open_document(
        &good_uri,
        &std::fs::read_to_string(&good_path).expect("read good"),
    );
    let bad_uri = uri_for(&bad_path);

    // Drain publishDiagnostics until bad.beancount reaches the desired emptiness.
    let drain = |client: &mut LspTestClient, want_empty: bool| -> bool {
        let deadline = Instant::now() + Duration::from_secs(15);
        loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return false;
            }
            let Some(msg) = client.recv_with_timeout(remaining) else {
                return false;
            };
            if let lsp_server::Message::Notification(n) = msg
                && n.method == "textDocument/publishDiagnostics"
            {
                let p: lsp_types::PublishDiagnosticsParams =
                    serde_json::from_value(n.params).expect("valid publishDiagnostics");
                if same_file(&p.uri, &bad_uri) && p.diagnostics.is_empty() == want_empty {
                    return true;
                }
            }
        }
    };

    assert!(
        drain(&mut client, false),
        "expected a non-empty diagnostic for the unopened included file first"
    );

    // Fix bad.beancount on disk and notify a watched-file change → the server
    // reloads the journal and revalidates the open document, which recomputes
    // (now-clean) cross-file diagnostics for bad.beancount.
    std::fs::write(
        &bad_path,
        "2024-02-01 * \"x\"\n  Assets:Cash   -5 USD\n  Expenses:Food   5 USD\n",
    )
    .expect("rewrite bad balanced");
    client.notify::<lsp_types::notification::DidChangeWatchedFiles>(DidChangeWatchedFilesParams {
        changes: vec![FileEvent {
            uri: bad_uri.parse().unwrap(),
            typ: FileChangeType::CHANGED,
        }],
    });

    assert!(
        drain(&mut client, true),
        "expected bad.beancount diagnostics to be cleared (empty publish) after the fix"
    );
}

/// #1813 review: editing a buffer that is NOT part of the multi-file ledger
/// (a scratch file) must not clear an unopened included file's genuine
/// diagnostics. The single-pass refactor's initial cut fell through to a path
/// that published an EMPTY cross-file set whenever `current_file_id` was
/// `None`, silently erasing real errors in unopened files.
#[test]
fn editing_a_non_ledger_buffer_keeps_unopened_file_diagnostics() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let journal_path = tmp.path().join("journal.beancount");
    let good_path = tmp.path().join("good.beancount");
    let bad_path = tmp.path().join("bad.beancount");
    let scratch_path = tmp.path().join("scratch.beancount"); // NOT included by the journal

    std::fs::write(
        &good_path,
        "2024-01-01 open Assets:Cash USD\n2024-01-01 open Expenses:Food USD\n",
    )
    .expect("write good");
    std::fs::write(
        &bad_path,
        "2024-02-01 * \"unbalanced\"\n  Assets:Cash   -5 USD\n  Expenses:Food   3 USD\n",
    )
    .expect("write bad");
    std::fs::write(
        &journal_path,
        format!(
            "include \"{}\"\ninclude \"{}\"\n",
            // Relative, because a backslash is an ESCAPE inside a beancount
            // string: an absolute Windows path embedded here parses as
            // `C:Users<tab>...`, the include never resolves, and the test waits
            // for a diagnostic that is never produced. Real ledgers are written
            // this way too.
            include_name(&good_path),
            include_name(&bad_path)
        ),
    )
    .expect("write journal");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path));
    client.initialize();

    let good_uri = uri_for(&good_path);
    client.open_document(
        &good_uri,
        &std::fs::read_to_string(&good_path).expect("read good"),
    );
    let bad_uri = uri_for(&bad_path);

    // Phase 1: wait until bad.beancount's error is published.
    let wait_bad = |client: &mut LspTestClient, want_empty: bool| -> bool {
        let deadline = Instant::now() + Duration::from_secs(15);
        loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return false;
            }
            let Some(msg) = client.recv_with_timeout(remaining) else {
                return false;
            };
            if let lsp_server::Message::Notification(n) = msg
                && n.method == "textDocument/publishDiagnostics"
            {
                let p: lsp_types::PublishDiagnosticsParams =
                    serde_json::from_value(n.params).expect("valid publishDiagnostics");
                if same_file(&p.uri, &bad_uri) && p.diagnostics.is_empty() == want_empty {
                    return true;
                }
            }
        }
    };
    assert!(
        wait_bad(&mut client, false),
        "bad.beancount's error must publish first"
    );

    // Phase 2: open + edit a scratch buffer that is NOT part of the ledger.
    let scratch_uri = uri_for(&scratch_path);
    client.open_document(&scratch_uri, "; scratch\n");
    client.notify::<lsp_types::notification::DidChangeTextDocument>(
        lsp_types::DidChangeTextDocumentParams {
            text_document: lsp_types::VersionedTextDocumentIdentifier {
                uri: scratch_uri.parse().expect("scratch uri"),
                version: 2,
            },
            content_changes: vec![lsp_types::TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: "; scratch edited\n".to_string(),
            }],
        },
    );

    // The scratch edit must NOT clear bad.beancount: any bad.beancount publish
    // we see after it must be NON-empty. Guard against a spurious empty publish
    // for a bounded window.
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            break;
        }
        let Some(msg) = client.recv_with_timeout(remaining) else {
            break;
        };
        if let lsp_server::Message::Notification(n) = msg
            && n.method == "textDocument/publishDiagnostics"
        {
            let p: lsp_types::PublishDiagnosticsParams =
                serde_json::from_value(n.params).expect("valid publishDiagnostics");
            assert!(
                !(same_file(&p.uri, &bad_uri) && p.diagnostics.is_empty()),
                "editing a non-ledger scratch buffer must not clear the unopened \
                 included file's diagnostics (#1813 review)"
            );
        }
    }
}

/// An async-dispatched request (`semanticTokens/full`) invalidated by a
/// concurrent edit must still receive a response — previously the stale result
/// was silently dropped, leaving a strict client waiting forever. The response
/// is either the (raced-in) tokens or a `ContentModified` (-32801) error.
#[test]
fn async_request_invalidated_by_edit_still_gets_a_response() {
    let mut client = LspTestClient::spawn();
    client.initialize();

    let uri = test_uri("async_stale.beancount");
    // A large document so `semanticTokens/full` takes long enough to be
    // invalidated by the edit we send immediately after.
    let mut big = String::new();
    for i in 0..4000 {
        big.push_str(&format!("2024-01-01 open Assets:A{i} USD\n"));
    }
    client.open_document(&uri, &big);

    let id = client.next_request_id();
    let req = lsp_server::Request {
        id: id.clone(),
        method: <SemanticTokensFullRequest as lsp_types::request::Request>::METHOD.to_string(),
        params: serde_json::to_value(SemanticTokensParams {
            text_document: TextDocumentIdentifier {
                uri: uri.parse().unwrap(),
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        })
        .unwrap(),
    };
    client
        .raw_send_request(req)
        .expect("send semanticTokens/full");

    // Immediately invalidate the world with an edit (bumps the revision).
    client.notify::<lsp_types::notification::DidChangeTextDocument>(
        lsp_types::DidChangeTextDocumentParams {
            text_document: lsp_types::VersionedTextDocumentIdentifier {
                uri: uri.parse().unwrap(),
                version: 2,
            },
            content_changes: vec![lsp_types::TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: "2024-01-01 open Assets:Edited USD\n".to_string(),
            }],
        },
    );

    // The request MUST get a response (pre-fix it was dropped → client hang).
    let deadline = Instant::now() + Duration::from_secs(15);
    let resp = loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        assert!(
            !remaining.is_zero(),
            "timed out waiting for a response to the async request — it was likely dropped (the bug)"
        );
        let msg = client
            .recv_with_timeout(remaining)
            .expect("no response for the async request — it was dropped (the bug)");
        if let lsp_server::Message::Response(r) = msg
            && r.id == id
        {
            break r;
        }
    };
    // If the result raced in as stale, it must be reported as ContentModified.
    if let Some(err) = harness::response_err(resp) {
        assert_eq!(
            err.code, -32801,
            "a stale async result must be reported as ContentModified, got {err:?}"
        );
    }
}

/// Regression: `workspace/symbol` must search the whole loaded ledger, not just
/// open buffers — an account declared in an unopened `include`d file must be
/// findable. Pre-fix the search only consulted open documents.
#[test]
fn workspace_symbol_finds_symbols_in_unopened_included_files() {
    use lsp_types::request::WorkspaceSymbolRequest;

    let tmp = tempfile::tempdir().expect("tempdir");
    let journal_path = tmp.path().join("journal.beancount");
    let main_path = tmp.path().join("main.beancount");
    let inc_path = tmp.path().join("inc.beancount");
    std::fs::write(&main_path, "2024-01-01 open Assets:Bank USD\n").expect("write main");
    std::fs::write(&inc_path, "2024-01-01 open Expenses:CrossFileOnly USD\n").expect("write inc");
    std::fs::write(
        &journal_path,
        format!(
            "include \"{}\"\ninclude \"{}\"\n",
            // Relative, because a backslash is an ESCAPE inside a beancount
            // string: an absolute Windows path embedded here parses as
            // `C:Users<tab>...`, the include never resolves, and the test waits
            // for a diagnostic that is never produced. Real ledgers are written
            // this way too.
            include_name(&main_path),
            include_name(&inc_path)
        ),
    )
    .expect("write journal");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path));
    client.initialize();
    // Open only main.beancount; inc.beancount stays unopened.
    let main_uri = uri_for(&main_path);
    client.open_document(
        &main_uri,
        &std::fs::read_to_string(&main_path).expect("read main"),
    );

    let resp: Option<lsp_types::WorkspaceSymbolResponse> = client
        .request::<WorkspaceSymbolRequest>(lsp_types::WorkspaceSymbolParams {
            query: "CrossFileOnly".to_string(),
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        });
    let symbols = match resp {
        Some(lsp_types::WorkspaceSymbolResponse::Flat(v)) => v,
        other => panic!("expected a flat workspace-symbol response, got {other:?}"),
    };
    assert!(
        symbols.iter().any(|s| s.name == "Expenses:CrossFileOnly"),
        "workspace/symbol must find an account from an unopened included file; got: {:?}",
        symbols.iter().map(|s| &s.name).collect::<Vec<_>>()
    );
}

/// Regression: renaming an account used across `include`d files must produce
/// edits for ALL files, not just the open one — otherwise the rename leaves
/// dangling references in the other files and corrupts the ledger.
#[test]
#[allow(clippy::mutable_key_type)] // Uri keys in the WorkspaceEdit changes map are safe to read
fn rename_account_spans_included_files() {
    use lsp_types::request::Rename;

    let tmp = tempfile::tempdir().expect("tempdir");
    let journal_path = tmp.path().join("journal.beancount");
    let main_path = tmp.path().join("main.beancount");
    let inc_path = tmp.path().join("inc.beancount");
    // main opens Assets:Bank; inc uses it in a posting.
    std::fs::write(&main_path, "2024-01-01 open Assets:Bank USD\n").expect("write main");
    std::fs::write(
        &inc_path,
        "2024-01-01 open Expenses:Food USD\n\
         2024-02-01 * \"x\"\n  Assets:Bank  -5 USD\n  Expenses:Food  5 USD\n",
    )
    .expect("write inc");
    std::fs::write(
        &journal_path,
        format!(
            "include \"{}\"\ninclude \"{}\"\n",
            // Relative, because a backslash is an ESCAPE inside a beancount
            // string: an absolute Windows path embedded here parses as
            // `C:Users<tab>...`, the include never resolves, and the test waits
            // for a diagnostic that is never produced. Real ledgers are written
            // this way too.
            include_name(&main_path),
            include_name(&inc_path)
        ),
    )
    .expect("write journal");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path));
    client.initialize();
    let main_uri = uri_for(&main_path);
    client.open_document(
        &main_uri,
        &std::fs::read_to_string(&main_path).expect("read main"),
    );

    // Rename `Assets:Bank` (col 16 on line 0 of main) -> `Assets:Checking`.
    let edit: Option<lsp_types::WorkspaceEdit> =
        client.request::<Rename>(lsp_types::RenameParams {
            text_document_position: lsp_types::TextDocumentPositionParams {
                text_document: TextDocumentIdentifier {
                    uri: main_uri.parse().unwrap(),
                },
                position: lsp_types::Position::new(0, 16),
            },
            new_name: "Assets:Checking".to_string(),
            work_done_progress_params: Default::default(),
        });

    let changes = edit
        .expect("rename returned an edit")
        .changes
        .expect("workspace edit has per-file changes");
    let inc_uri = uri_for(&inc_path);
    let edited_uris: Vec<&str> = changes.keys().map(|u| u.as_str()).collect();
    assert!(
        changes.keys().any(|u| same_file(u, &main_uri)),
        "rename must edit the open file; edited: {edited_uris:?}"
    );
    assert!(
        changes.keys().any(|u| same_file(u, &inc_uri)),
        "rename must also edit the included file (cross-file usage); edited: {edited_uris:?}"
    );
}

/// Regression: find-references on an account used across `include`d files must
/// return locations in ALL files, not just the open one.
#[test]
fn references_span_included_files() {
    use lsp_types::request::References;

    let tmp = tempfile::tempdir().expect("tempdir");
    let journal_path = tmp.path().join("journal.beancount");
    let main_path = tmp.path().join("main.beancount");
    let inc_path = tmp.path().join("inc.beancount");
    std::fs::write(&main_path, "2024-01-01 open Assets:Bank USD\n").expect("write main");
    std::fs::write(
        &inc_path,
        "2024-01-01 open Expenses:Food USD\n\
         2024-02-01 * \"x\"\n  Assets:Bank  -5 USD\n  Expenses:Food  5 USD\n",
    )
    .expect("write inc");
    std::fs::write(
        &journal_path,
        format!(
            "include \"{}\"\ninclude \"{}\"\n",
            // Relative, because a backslash is an ESCAPE inside a beancount
            // string: an absolute Windows path embedded here parses as
            // `C:Users<tab>...`, the include never resolves, and the test waits
            // for a diagnostic that is never produced. Real ledgers are written
            // this way too.
            include_name(&main_path),
            include_name(&inc_path)
        ),
    )
    .expect("write journal");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path));
    client.initialize();
    let main_uri = uri_for(&main_path);
    client.open_document(
        &main_uri,
        &std::fs::read_to_string(&main_path).expect("read main"),
    );

    // References on `Assets:Bank` (col 16, line 0 of main), include declaration.
    let locations: Option<Vec<lsp_types::Location>> =
        client.request::<References>(lsp_types::ReferenceParams {
            text_document_position: lsp_types::TextDocumentPositionParams {
                text_document: TextDocumentIdentifier {
                    uri: main_uri.parse().unwrap(),
                },
                position: lsp_types::Position::new(0, 16),
            },
            context: lsp_types::ReferenceContext {
                include_declaration: true,
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        });
    let locations = locations.unwrap_or_default();
    let inc_uri = uri_for(&inc_path);
    let uris: Vec<&str> = locations.iter().map(|l| l.uri.as_str()).collect();
    assert!(
        locations.iter().any(|l| same_file(&l.uri, &main_uri)),
        "references must include the open file's open directive; got: {uris:?}"
    );
    assert!(
        locations.iter().any(|l| same_file(&l.uri, &inc_uri)),
        "references must include the usage in the included file; got: {uris:?}"
    );
}

/// Format-on-save groups numerals when the journal ROOT asks for it, on a
/// buffer that is an `include`d file with no options of its own (#1896).
///
/// End-to-end through the real request dispatch, because the gate lives there:
/// the handler resolves a `GroupingStyle` from the loaded ledger keyed on the
/// buffer's own path. The unit tests cover the gate and the formatter
/// separately; this covers the wiring between them.
#[test]
fn format_on_save_groups_an_included_buffer_per_the_root_options() {
    use lsp_types::request::Formatting;
    use lsp_types::{DocumentFormattingParams, FormattingOptions};

    let dir = tempfile::tempdir().expect("tempdir");
    let journal_path = dir.path().join("journal.beancount");
    let postings_path = dir.path().join("postings.beancount");

    std::fs::write(
        &postings_path,
        "2024-01-02 * \"x\"\n  \
           Assets:Bank  1234567.89 USD\n  \
           Equity:Opening\n",
    )
    .expect("write postings");
    std::fs::write(
        &journal_path,
        format!(
            "option \"render_commas\" \"TRUE\"\n\
             2024-01-01 open Assets:Bank\n\
             2024-01-01 open Equity:Opening\n\
             include \"{}\"\n",
            include_name(&postings_path)
        ),
    )
    .expect("write journal");

    let mut client = LspTestClient::spawn_with_journal(Some(journal_path));
    client.initialize();

    let uri = uri_for(&postings_path);
    let source = std::fs::read_to_string(&postings_path).expect("read postings");
    client.open_document(&uri, &source);

    let edits: Option<Vec<lsp_types::TextEdit>> =
        client.request::<Formatting>(DocumentFormattingParams {
            text_document: TextDocumentIdentifier {
                uri: uri.parse().unwrap(),
            },
            options: FormattingOptions {
                tab_size: 2,
                insert_spaces: true,
                ..Default::default()
            },
            work_done_progress_params: Default::default(),
        });

    let edits = edits.expect("grouping changes the buffer, so edits are expected");

    // Apply the edits rather than inspecting them: these are MINIMAL diffs, so
    // a grouped numeral arrives as an edit like `,234,` and never appears whole
    // in any single `new_text`. Asserting on the concatenation would be
    // asserting on the diff algorithm, not on the result the editor shows.
    let after = apply_edits(&source, &edits);
    assert!(
        after.contains("1,234,567.89 USD"),
        "the root's `render_commas` must reach an included buffer's \
         format-on-save; buffer became:\n{after}"
    );
}

/// Apply LSP `TextEdit`s to `source` the way a client would.
///
/// Edits are non-overlapping, so applying them from the end backwards keeps
/// every remaining range valid. Test sources here are ASCII, so an LSP UTF-16
/// character offset is a byte offset.
fn apply_edits(source: &str, edits: &[lsp_types::TextEdit]) -> String {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|e| (e.range.start.line, e.range.start.character));
    let mut out = source.to_string();
    for edit in sorted.iter().rev() {
        let offset = |line: u32, character: u32| -> usize {
            let mut off = 0usize;
            for (n, l) in out.split('\n').enumerate() {
                if n as u32 == line {
                    return off + character as usize;
                }
                off += l.len() + 1;
            }
            out.len()
        };
        let start = offset(edit.range.start.line, edit.range.start.character);
        let end = offset(edit.range.end.line, edit.range.end.character);
        out.replace_range(start..end, &edit.new_text);
    }
    out
}

/// The native `effective_date` plugin runs in the LSP, so a config it cannot
/// read must reach the editor as a diagnostic, and the server must keep
/// answering. A deeply nested config used to overflow the stack in the
/// config parser and take the whole process down; it now stops at Python's
/// own nesting limit and reports that.
#[test]
fn an_unreadable_effective_date_config_is_a_diagnostic_not_a_crash() {
    let mut client = LspTestClient::spawn();
    client.initialize();

    for (name, config) in [
        ("hostile", "[".repeat(100_000)),
        ("unclosed", "{'Expenses': {'earlier': 'L:H'".to_string()),
    ] {
        let uri = test_uri(&format!("effective_date_{name}.beancount"));
        let source = format!(
            "plugin \"beancount_reds_plugins.effective_date.effective_date\" \"{config}\"\n\
             2020-01-01 open Assets:Bank\n\
             2020-01-01 open Expenses:Rent\n\
             2020-03-01 * \"rent\"\n  \
               Expenses:Rent  200 USD\n    \
                 effective_date: 2020-04-01\n  \
               Assets:Bank\n"
        );
        client.open_document(&uri, &source);

        // A request after the open: the server must answer it, which it
        // cannot do if loading the document killed it.
        let id = client.next_request_id();
        let req = lsp_server::Request {
            id: id.clone(),
            method: <CodeLensRequest as lsp_types::request::Request>::METHOD.to_string(),
            params: serde_json::to_value(CodeLensParams {
                text_document: TextDocumentIdentifier {
                    uri: uri.parse().unwrap(),
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            })
            .unwrap(),
        };
        client.raw_send_request(req).expect("send codeLens request");

        // Diagnostics may be published before or after the response; keep
        // reading until both have arrived.
        let mut messages: Vec<String> = Vec::new();
        let mut answered = false;
        let deadline = Instant::now() + Duration::from_secs(15);
        while !(answered
            && messages
                .iter()
                .any(|m| m.contains("cannot read the config")))
        {
            let remaining = deadline.saturating_duration_since(Instant::now());
            let Some(msg) = client.recv_with_timeout(remaining) else {
                assert!(answered, "{name}: the server stopped answering");
                break;
            };
            match msg {
                lsp_server::Message::Response(r) if r.id == id => answered = true,
                lsp_server::Message::Notification(n)
                    if n.method == "textDocument/publishDiagnostics" =>
                {
                    let p: lsp_types::PublishDiagnosticsParams =
                        serde_json::from_value(n.params).unwrap();
                    messages.extend(p.diagnostics.into_iter().map(|d| d.message));
                }
                _ => {}
            }
        }
        assert!(
            messages
                .iter()
                .any(|m| m.contains("cannot read the config")),
            "{name}: the config error must be a diagnostic: {messages:?}"
        );
    }
}

/// #3188: an amount nested 50,000 parentheses deep, opened in the editor.
/// The parser read it with one recursive call per `(` and overflowed the
/// server's threads, which run on the default stack (2 MB), long before
/// that depth, taking the whole server down. Now the document is parsed
/// and every request on it answered; the depth is reported as beancount's
/// parser reports it (its stack holds 10,000 states), on the amount's line.
#[test]
fn deeply_nested_amount_is_parsed_and_served() {
    const DEPTH: usize = 50_000;
    let mut client = LspTestClient::spawn();
    client.initialize();
    let uri = test_uri("deep-nesting-3188.beancount");
    let source = format!(
        "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n\n\
         2024-01-02 * \"deep\"\n  Assets:A  {}1{} USD\n  Assets:B\n",
        "(".repeat(DEPTH),
        ")".repeat(DEPTH)
    );
    client.open_document(&uri, &source);

    let document = || TextDocumentIdentifier {
        uri: uri.parse().unwrap(),
    };
    let requests = [
        (
            <SemanticTokensFullRequest as lsp_types::request::Request>::METHOD,
            serde_json::to_value(SemanticTokensParams {
                text_document: document(),
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            }),
        ),
        (
            <lsp_types::request::DocumentSymbolRequest as lsp_types::request::Request>::METHOD,
            serde_json::to_value(lsp_types::DocumentSymbolParams {
                text_document: document(),
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            }),
        ),
        (
            <lsp_types::request::FoldingRangeRequest as lsp_types::request::Request>::METHOD,
            serde_json::to_value(lsp_types::FoldingRangeParams {
                text_document: document(),
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            }),
        ),
        (
            <lsp_types::request::Formatting as lsp_types::request::Request>::METHOD,
            serde_json::to_value(lsp_types::DocumentFormattingParams {
                text_document: document(),
                options: lsp_types::FormattingOptions {
                    tab_size: 2,
                    insert_spaces: true,
                    ..Default::default()
                },
                work_done_progress_params: Default::default(),
            }),
        ),
        (
            <CodeLensRequest as lsp_types::request::Request>::METHOD,
            serde_json::to_value(CodeLensParams {
                text_document: document(),
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            }),
        ),
    ];
    let mut pending = Vec::new();
    for (method, params) in requests {
        let id = client.next_request_id();
        pending.push((id.clone(), method));
        client
            .raw_send_request(lsp_server::Request {
                id,
                method: method.to_string(),
                params: params.expect("params serialize"),
            })
            .expect("send request");
    }

    let mut diagnostics: Option<Vec<lsp_types::Diagnostic>> = None;
    let deadline = Instant::now() + Duration::from_secs(60);
    while !pending.is_empty() || diagnostics.is_none() {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let msg = client.recv_with_timeout(remaining).unwrap_or_else(|| {
            panic!("the server stopped answering; still waiting for {pending:?}")
        });
        match msg {
            lsp_server::Message::Response(r) => {
                let Some(at) = pending.iter().position(|(id, _)| *id == r.id) else {
                    continue;
                };
                let (_, method) = pending.remove(at);
                assert!(
                    r.response_result.is_ok(),
                    "{method} failed: {:?}",
                    r.response_result
                );
            }
            lsp_server::Message::Notification(n)
                if n.method == "textDocument/publishDiagnostics" =>
            {
                let p: lsp_types::PublishDiagnosticsParams =
                    serde_json::from_value(n.params).unwrap();
                if same_file(&p.uri, &uri) {
                    diagnostics = Some(p.diagnostics);
                }
            }
            _ => {}
        }
    }
    let diagnostics = diagnostics.expect("diagnostics published");
    let found: Vec<(u32, bool)> = diagnostics
        .iter()
        .map(|d| (d.range.start.line, d.message.contains("nests too deeply")))
        .collect();
    assert_eq!(found, [(4, true)], "{diagnostics:?}");
}

/// The codes of `diagnostics`, for assertions and failure messages.
fn diagnostic_codes(diagnostics: &[lsp_types::Diagnostic]) -> Vec<String> {
    diagnostics
        .iter()
        .map(|d| match &d.code {
            Some(lsp_types::NumberOrString::String(s)) => s.clone(),
            Some(lsp_types::NumberOrString::Number(n)) => n.to_string(),
            None => String::new(),
        })
        .collect()
}

/// A condition on the codes of the latest `publishDiagnostics` for a file.
type Want<'a> = (&'a str, &'a dyn Fn(&[String]) -> bool);

/// Wait until the latest `publishDiagnostics` for each file of `wants` has
/// codes its condition accepts, and return those codes, in order. The files
/// may be published in any order, and a file's earlier sets (an intermediate
/// one) are skipped; panics, listing every set seen, if that state is not
/// reached in time.
fn wait_for_codes(client: &mut LspTestClient, what: &str, wants: &[Want<'_>]) -> Vec<Vec<String>> {
    let deadline = Instant::now() + Duration::from_secs(15);
    let mut latest: Vec<Option<Vec<String>>> = vec![None; wants.len()];
    let mut seen: Vec<(String, Vec<String>)> = Vec::new();
    while let Some(msg) =
        client.recv_with_timeout(deadline.saturating_duration_since(Instant::now()))
    {
        if let lsp_server::Message::Notification(n) = msg
            && n.method == "textDocument/publishDiagnostics"
        {
            let p: lsp_types::PublishDiagnosticsParams =
                serde_json::from_value(n.params).expect("valid publishDiagnostics");
            let codes = diagnostic_codes(&p.diagnostics);
            seen.push((p.uri.as_str().to_string(), codes.clone()));
            for (i, (uri, _)) in wants.iter().enumerate() {
                if same_file_even_deleted(&p.uri, uri) {
                    latest[i] = Some(codes.clone());
                }
            }
            let done = wants
                .iter()
                .zip(&latest)
                .all(|((_, want), codes)| codes.as_deref().is_some_and(want));
            if done {
                return latest.into_iter().flatten().collect();
            }
        }
    }
    panic!("{what}: not reached; saw {seen:?}");
}

/// [`same_file`], also for a file that no longer exists: the same name in
/// the same directory, the directories compared resolved. The server spells a
/// path as the loader resolved it and a test as its temp dir is spelled (on
/// Windows `RUNNER~1` against `runneradmin`), and a deleted file cannot be
/// resolved to tell the two apart.
fn same_file_even_deleted(uri: &lsp_types::Uri, expected: &str) -> bool {
    if same_file(uri, expected) {
        return true;
    }
    let Ok(expected) = expected.parse::<lsp_types::Uri>() else {
        return false;
    };
    let (Ok(a), Ok(b)) = (
        rustledger_lsp::uri_to_path(uri),
        rustledger_lsp::uri_to_path(&expected),
    ) else {
        return false;
    };
    let (a, b) = (a.into_path_buf(), b.into_path_buf());
    let dir = |p: &std::path::Path| p.parent().and_then(|d| d.canonicalize().ok());
    a.file_name() == b.file_name() && dir(&a).is_some() && dir(&a) == dir(&b)
}

/// [`wait_for_codes`] for one file.
fn wait_for(
    client: &mut LspTestClient,
    uri: &str,
    what: &str,
    want: impl Fn(&[String]) -> bool,
) -> Vec<String> {
    wait_for_codes(client, what, &[(uri, &want)]).remove(0)
}
/// A ledger whose journal includes `txns/*.bean`, as in #3474: `main.bean`
/// opens the accounts and asserts the balance that two months of lunches
/// leave, and `txns/2024-01.bean` holds the first. Until a second month is
/// part of the ledger, `main.bean` has a balance error (E2001), which is how
/// the tests see which files the server's ledger holds.
fn include_glob_ledger() -> (tempfile::TempDir, std::path::PathBuf, std::path::PathBuf) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let main = tmp.path().join("main.bean");
    let txns = tmp.path().join("txns");
    std::fs::create_dir(&txns).expect("mkdir txns");
    std::fs::write(
        &main,
        "include \"txns/*.bean\"\n\n\
         2024-01-01 open Assets:Bank     USD\n\
         2024-01-01 open Expenses:Food   USD\n\n\
         2024-03-01 balance Assets:Bank  -20.00 USD\n",
    )
    .expect("write main");
    std::fs::write(txns.join("2024-01.bean"), lunch("2024-01-05")).expect("write january");
    (tmp, main, txns)
}

fn lunch(date: &str) -> String {
    format!(
        "{date} * \"Shop\" \"Lunch\"\n  Expenses:Food    10.00 USD\n  Assets:Bank     -10.00 USD\n"
    )
}

/// #3474, the reporter's steps: a file created in the editor under the
/// journal's include glob after the server started, typed and saved, is
/// validated as part of the ledger once saved, as `rledger check main.bean`
/// reads it. It used to be validated alone until the server restarted, every
/// account it uses reported never opened (E1001).
///
/// Only `didOpen` and `didSave` reach the server here, as from a client
/// that watches no files. Deleting the file then reloads the journal again:
/// `main.bean`'s balance error is back.
#[test]
fn a_file_saved_under_an_include_glob_joins_the_journal() {
    use lsp_types::{
        DidCloseTextDocumentParams, DidSaveTextDocumentParams, FileChangeType, FileEvent,
        TextDocumentIdentifier,
    };

    let (_tmp, main, txns) = include_glob_ledger();
    let mut client = LspTestClient::spawn_with_journal(Some(main.clone()));
    client.initialize();
    let main_uri = uri_for(&main);
    client.open_document(
        &main_uri,
        &std::fs::read_to_string(&main).expect("read main"),
    );
    wait_for(&mut client, &main_uri, "one month: balance error", |c| {
        c == ["E2001"]
    });

    // A new buffer, not on disk yet: beancount would not read it either, so
    // it is validated alone.
    let february = txns.join("2024-02.bean");
    let february_uri = uri_for(&february);
    let text = lunch("2024-02-05");
    client.open_document(&february_uri, &text);
    wait_for(&mut client, &february_uri, "unsaved: alone", |c| {
        c == ["E1001", "E1001"]
    });

    // Saved: on disk, so part of the ledger.
    std::fs::write(&february, &text).expect("save february");
    let identifier = TextDocumentIdentifier {
        uri: february_uri.parse().expect("uri"),
    };
    client.notify::<lsp_types::notification::DidSaveTextDocument>(DidSaveTextDocumentParams {
        text_document: identifier.clone(),
        text: None,
    });
    // Validated with the journal, so no E1001, and the balance holds.
    wait_for_codes(
        &mut client,
        "saved: part of the journal",
        &[
            (&february_uri, &|c: &[String]| c.is_empty()),
            (&main_uri, &|c: &[String]| c.is_empty()),
        ],
    );

    // Deleted: the client closes the buffer and reports the file gone.
    client.notify::<lsp_types::notification::DidCloseTextDocument>(DidCloseTextDocumentParams {
        text_document: identifier,
    });
    std::fs::remove_file(&february).expect("delete february");
    client.notify::<lsp_types::notification::DidChangeWatchedFiles>(
        lsp_types::DidChangeWatchedFilesParams {
            changes: vec![FileEvent {
                uri: february_uri.parse().expect("uri"),
                typ: FileChangeType::DELETED,
            }],
        },
    );
    wait_for(
        &mut client,
        &main_uri,
        "deleted: balance error again",
        |c| c == ["E2001"],
    );
}

/// #3474 through the watcher: a file created on disk under the include glob,
/// never opened, joins the ledger on its `Created` event; deleted, it leaves
/// it, and the diagnostics it had are cleared.
#[test]
fn a_watched_file_created_or_deleted_under_an_include_glob_reloads_the_journal() {
    use lsp_types::{DidChangeWatchedFilesParams, FileChangeType, FileEvent};

    let (_tmp, main, txns) = include_glob_ledger();
    let mut client = LspTestClient::spawn_with_journal(Some(main.clone()));
    client.initialize();
    let main_uri = uri_for(&main);
    client.open_document(
        &main_uri,
        &std::fs::read_to_string(&main).expect("read main"),
    );
    wait_for(&mut client, &main_uri, "one month: balance error", |c| {
        c == ["E2001"]
    });

    let notify = |client: &LspTestClient, uri: &str, typ: FileChangeType| {
        client.notify::<lsp_types::notification::DidChangeWatchedFiles>(
            DidChangeWatchedFilesParams {
                changes: vec![FileEvent {
                    uri: uri.parse().expect("uri"),
                    typ,
                }],
            },
        );
    };

    // February, with a second, unbalanced transaction: an error the server
    // reports for the unopened file only once the ledger holds it.
    let february = txns.join("2024-02.bean");
    let february_uri = uri_for(&february);
    std::fs::write(
        &february,
        format!(
            "{}\n2024-02-06 * \"Shop\" \"Dinner\"\n  Expenses:Food    3.00 USD\n  Assets:Bank     -5.00 USD\n",
            lunch("2024-02-05")
        ),
    )
    .expect("create february");
    notify(&client, &february_uri, FileChangeType::CREATED);
    let codes = wait_for(&mut client, &february_uri, "created: its own error", |c| {
        !c.is_empty()
    });
    assert!(
        !codes.iter().any(|c| c == "E1001"),
        "validated alone, not with the journal: {codes:?}"
    );

    std::fs::remove_file(&february).expect("delete february");
    notify(&client, &february_uri, FileChangeType::DELETED);
    wait_for_codes(
        &mut client,
        "deleted: its diagnostics cleared, the balance error back",
        &[
            (&february_uri, &|c: &[String]| c.is_empty()),
            (&main_uri, &|c: &[String]| c == ["E2001"]),
        ],
    );
}

/// The watched-file registrations a client declaring `dynamic_registration`
/// and `relative_pattern_support` is sent for `include_glob_ledger`, up to
/// the diagnostics of `main.bean`, which it opens after `initialized`: one
/// list of watchers per `client/registerCapability`.
fn watcher_registrations(
    dynamic_registration: Option<bool>,
    relative_pattern_support: Option<bool>,
) -> Vec<Vec<lsp_types::FileSystemWatcher>> {
    let (_tmp, main, _txns) = include_glob_ledger();
    let mut client = LspTestClient::spawn_with_journal(Some(main.clone()));
    client.initialize_with(
        &[],
        lsp_types::ClientCapabilities {
            workspace: Some(lsp_types::WorkspaceClientCapabilities {
                did_change_watched_files: Some(
                    lsp_types::DidChangeWatchedFilesClientCapabilities {
                        dynamic_registration,
                        relative_pattern_support,
                    },
                ),
                ..Default::default()
            }),
            ..Default::default()
        },
    );
    let main_uri = uri_for(&main);
    client.open_document(
        &main_uri,
        &std::fs::read_to_string(&main).expect("read main"),
    );
    // The server handles messages in order, so whatever `initialized` sends
    // arrives before the diagnostics of the `didOpen` that follows it.
    let mut registrations = Vec::new();
    loop {
        let message = client
            .recv_with_timeout(std::time::Duration::from_secs(30))
            .expect("diagnostics for main.bean");
        match message {
            lsp_server::Message::Request(request) => {
                assert_eq!(request.method, "client/registerCapability", "{request:?}");
                let params: lsp_types::RegistrationParams =
                    serde_json::from_value(request.params).expect("registration params");
                for registration in params.registrations {
                    assert_eq!(registration.method, "workspace/didChangeWatchedFiles");
                    let options: lsp_types::DidChangeWatchedFilesRegistrationOptions =
                        serde_json::from_value(registration.register_options.expect("options"))
                            .expect("watcher options");
                    registrations.push(options.watchers);
                }
            }
            lsp_server::Message::Notification(notification)
                if notification.method == "textDocument/publishDiagnostics" =>
            {
                let params: lsp_types::PublishDiagnosticsParams =
                    serde_json::from_value(notification.params).expect("diagnostics");
                if same_file(&params.uri, &main_uri) {
                    return registrations;
                }
            }
            _ => {}
        }
    }
}

/// #3549: the server registers watched files only with a client that
/// declares `dynamicRegistration` for them, and uses relative patterns only
/// with one that declares `relativePatternSupport`. A client that declares
/// neither still has a file saved under an include glob join the journal
/// (`a_file_saved_under_an_include_glob_joins_the_journal` runs with one).
///
/// The harness finishes the handshake as production does
/// (`Connection::initialize_finish`, which consumes `initialized`), so this
/// also pins that the watchers are registered at all: they once waited for
/// an `initialized` the main loop never saw.
#[test]
fn watched_file_registration_follows_the_client_capabilities() {
    for (dynamic, relative) in [(None, None), (Some(false), Some(true)), (None, Some(true))] {
        assert_eq!(
            watcher_registrations(dynamic, relative),
            Vec::<Vec<lsp_types::FileSystemWatcher>>::new(),
            "dynamicRegistration {dynamic:?}, relativePatternSupport {relative:?}"
        );
    }

    let is_relative = |w: &lsp_types::FileSystemWatcher| {
        matches!(w.glob_pattern, lsp_types::GlobPattern::Relative(_))
    };
    for (relative, want_relative) in [(None, false), (Some(false), false), (Some(true), true)] {
        let registrations = watcher_registrations(Some(true), relative);
        assert_eq!(registrations.len(), 2, "{registrations:?}");
        assert!(
            registrations[0].iter().all(|w| !is_relative(w)),
            "the extension watchers are strings: {registrations:?}"
        );
        assert_eq!(
            registrations[1].len(),
            1,
            "one include glob: {registrations:?}"
        );
        let glob = &registrations[1][0].glob_pattern;
        assert_eq!(is_relative(&registrations[1][0]), want_relative, "{glob:?}");
        match glob {
            lsp_types::GlobPattern::Relative(relative) => assert_eq!(relative.pattern, "*.bean"),
            lsp_types::GlobPattern::String(string) => {
                assert!(string.ends_with("/txns/*.bean"), "{string}");
            }
        }
    }
}

/// A hidden file under the glob is no part of the ledger, as beancount
/// leaves it out (#3524): its creation, save and open reload nothing, and it
/// is validated alone.
#[test]
fn a_hidden_file_under_an_include_glob_stays_out_of_the_journal() {
    use lsp_types::{
        DidChangeWatchedFilesParams, DidSaveTextDocumentParams, FileChangeType, FileEvent,
        TextDocumentIdentifier,
    };

    let (_tmp, main, txns) = include_glob_ledger();
    let mut client = LspTestClient::spawn_with_journal(Some(main.clone()));
    client.initialize();
    let main_uri = uri_for(&main);
    client.open_document(
        &main_uri,
        &std::fs::read_to_string(&main).expect("read main"),
    );
    wait_for(&mut client, &main_uri, "one month: balance error", |c| {
        c == ["E2001"]
    });

    let hidden = txns.join(".2024-02.bean");
    let hidden_uri = uri_for(&hidden);
    let text = lunch("2024-02-05");
    std::fs::write(&hidden, &text).expect("create hidden");
    client.notify::<lsp_types::notification::DidChangeWatchedFiles>(DidChangeWatchedFilesParams {
        changes: vec![FileEvent {
            uri: hidden_uri.parse().expect("uri"),
            typ: FileChangeType::CREATED,
        }],
    });
    client.notify::<lsp_types::notification::DidSaveTextDocument>(DidSaveTextDocumentParams {
        text_document: TextDocumentIdentifier {
            uri: hidden_uri.parse().expect("uri"),
        },
        text: None,
    });
    client.open_document(&hidden_uri, &text);
    // Had it joined the ledger, its accounts would be open and `main.bean`'s
    // balance would hold.
    wait_for(&mut client, &hidden_uri, "hidden: validated alone", |c| {
        c == ["E1001", "E1001"]
    });
}
