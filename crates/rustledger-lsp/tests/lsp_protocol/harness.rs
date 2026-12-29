//! In-process LSP integration test harness.
//!
//! Spawns [`run_main_loop`] on a worker thread driven by an
//! `lsp_server::Connection::memory()` channel pair. Tests own the
//! client side of the pair and drive the server through real LSP
//! JSON-RPC messages.
//!
//! # Why this exists
//!
//! Pre-#1260 every LSP bug we caught in CI was at the *handler*
//! layer (functions in isolation). Bugs in the *protocol interaction*
//! layer (message sequencing, cancellation, state ordering) shipped
//! to users and were only reported via issues like #1245, #1253. The
//! handler-level tests passed because the handler returned the right
//! value when called directly; the failures lived in HOW the server
//! and client exchanged messages.
//!
//! This harness is the missing layer-2 testing infrastructure (see
//! the architecture discussion in `docs/development/lsp-support.md`). Tests
//! written against [`LspTestClient`] can:
//!
//! - issue real `textDocument/codeLens`, `textDocument/completion`,
//!   etc. requests and assert on the responses
//! - send `$/cancelRequest` notifications interleaved with requests
//!   to exercise cancellation races
//! - simulate specific client quirks via the [`quirks`] module
//!
//! # Layering
//!
//! - **Unit tests** (in `src/handlers/*.rs`): handler-as-function
//!   tests. Cheap, fast, no protocol layer.
//! - **Integration tests** (this harness): protocol round-trip
//!   tests. Cover sequencing, cancellation, multi-message flows.
//! - **Manual smoke** (`docs/development/lsp-support.md`): verify in real nvim
//!   and VS Code before merging anything that changes lens or
//!   diagnostic display.
//!
//! See `docs/development/lsp-support.md` for the full testing taxonomy and the
//! supported-client contract.

use std::path::PathBuf;
use std::time::{Duration, Instant};

use lsp_server::{Connection, Message, Notification, Request, RequestId, Response};
use lsp_types::notification::Notification as NotificationTrait;
use lsp_types::request::Request as RequestTrait;
use serde::Serialize;
use serde::de::DeserializeOwned;

use rustledger_lsp::handlers::utils::PositionEncoding;
use rustledger_lsp::main_loop::run_main_loop_with_exit_action;

/// Default timeout for any blocking receive in the harness.
///
/// Set generously enough to absorb cold-cache cargo-test runs on
/// CI workers under parallel-test contention: each protocol test
/// spawns its own server thread + `lsp-worker` thread, and the
/// async-dispatch paths (codeLens/resolve, semanticTokens/full)
/// can be starved of CPU when 6+ tests run in parallel on a
/// limited core count. Empirically 5s wasn't enough on GitHub
/// Actions linux runners; 15s leaves plenty of headroom while
/// still failing fast on a genuinely stuck test.
///
/// A test that legitimately needs longer should pass an explicit
/// duration to [`LspTestClient::expect_response_timeout`].
pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(15);

/// An in-process LSP client connected to a freshly-spawned server.
///
/// On construction, spawns a worker thread that runs the server's
/// initialize handshake + [`run_main_loop`]. The client side of the
/// memory connection is owned by this struct.
///
/// Drop the client to shut down the server cleanly: the channel
/// drop triggers `run_main_loop`'s loop to exit, the worker thread
/// joins.
pub struct LspTestClient {
    /// Held in an `Option` so `Drop` can `take()` and explicitly drop
    /// the connection BEFORE joining the server thread. Dropping the
    /// sender closes the server's receive channel, which is how
    /// `run_main_loop` is signaled to exit. (We avoid the real `exit`
    /// notification because `handle_notification` calls
    /// `std::process::exit`, which would terminate the test binary
    /// mid-suite.)
    client: Option<Connection>,
    next_request_id: i32,
    /// Server thread join handle. Kept so `Drop` can wait briefly
    /// for clean shutdown; held in an `Option` so we can `take()` it.
    server_thread: Option<std::thread::JoinHandle<()>>,
}

impl LspTestClient {
    /// Spawn a server and return a connected client. The
    /// initialize/initialized handshake has not been performed yet;
    /// call [`Self::initialize`] before sending other requests.
    #[must_use]
    pub fn spawn() -> Self {
        Self::spawn_with_journal(None)
    }

    /// Spawn a server backed by `journal_file` for multi-file mode.
    /// `None` is single-file mode (the LSP path most users follow).
    ///
    /// When `Some(path)`, the spawned server loads the journal via
    /// `LedgerState::load` as part of `MainLoopState::new`, populating
    /// the cross-file directives snapshot. Tests that need to exercise
    /// the multi-file codeLens path (or the `contains_file` scratch-file
    /// gate) construct a temp-dir journal and pass its path here.
    #[must_use]
    pub fn spawn_with_journal(journal_file: Option<PathBuf>) -> Self {
        let (server, client) = Connection::memory();

        let server_thread = std::thread::spawn(move || {
            // Mirror `server::start_stdio`'s initialize handshake on
            // the server side. The test client sends `initialize`
            // as its first message; we accept it and reply with a
            // minimal `InitializeResult`. Position encoding is
            // hard-coded UTF-8 here (what modern clients negotiate);
            // tests that need UTF-16 behavior can switch via a
            // separate constructor (not yet needed).
            let (id, params) = match server.initialize_start() {
                Ok(pair) => pair,
                Err(e) => {
                    eprintln!("[harness server] initialize_start failed: {e}");
                    return;
                }
            };

            let init_result = serde_json::json!({
                "capabilities": minimal_server_capabilities(),
                "serverInfo": { "name": "rustledger-lsp-test", "version": "0.0.0" },
            });

            if let Err(e) = server.initialize_finish(id, init_result) {
                eprintln!("[harness server] initialize_finish failed: {e}");
                return;
            }

            // The workspace folders the client sent, read by the server's
            // own function, so a test that opens a workspace exercises the
            // same extraction production does. They bound the root search.
            let init: Option<lsp_types::InitializeParams> = serde_json::from_value(params).ok();
            let workspace_roots = init
                .as_ref()
                .map(rustledger_lsp::workspace_roots)
                .unwrap_or_default();
            // The client's options, parsed as production parses them, for the
            // settings the main loop takes directly (the root-search caps).
            let config = rustledger_lsp::LspConfig::from_init_options(
                init.as_ref()
                    .and_then(|p| p.initialization_options.as_ref()),
            );

            // No-op exit action: the `exit` notification will not
            // terminate the test process. The loop breaks cleanly via
            // the new `pending_exit_code` path (post-stdio-flake fix);
            // the returned code is discarded — the harness lets the
            // test process keep running.
            let _exit_code = run_main_loop_with_exit_action(
                server.receiver,
                server.sender,
                journal_file,
                workspace_roots,
                config.root_scan_limits,
                PositionEncoding::Utf8,
                // What the client declared, as production passes it, so a
                // test's client decides whether watchers are registered.
                init.map(|p| p.capabilities).unwrap_or_default(),
                |_code| {},
            );
        });

        Self {
            client: Some(client),
            next_request_id: 1,
            server_thread: Some(server_thread),
        }
    }

    /// Access the underlying `Connection`. Always returns `Some`
    /// during the lifetime of normal test code; the inner `Option`
    /// only becomes `None` inside [`Drop::drop`].
    fn conn(&self) -> &Connection {
        self.client
            .as_ref()
            .expect("connection accessed after harness drop")
    }

    /// Perform the `initialize` + `initialized` handshake.
    pub fn initialize(&mut self) {
        self.initialize_with_workspace(&[]);
    }

    /// [`Self::initialize`], declaring `folders` as the client's workspace
    /// folders. They bound the server's root search, so a test whose root
    /// sits above the opened file needs one; without, the server is in
    /// single-file mode and searches only the file's own directory.
    pub fn initialize_with_workspace(&mut self, folders: &[&std::path::Path]) {
        self.initialize_with(folders, lsp_types::ClientCapabilities::default());
    }

    /// [`Self::initialize_with_workspace`], declaring `capabilities` as the
    /// client's, with UTF-8 positions added when they name no encoding.
    pub fn initialize_with(
        &mut self,
        folders: &[&std::path::Path],
        mut capabilities: lsp_types::ClientCapabilities,
    ) {
        let workspace_folders = (!folders.is_empty()).then(|| {
            folders
                .iter()
                .map(|f| lsp_types::WorkspaceFolder {
                    uri: rustledger_lsp::path_to_uri(f).expect("workspace folder uri"),
                    name: f.display().to_string(),
                })
                .collect()
        });
        capabilities
            .general
            .get_or_insert_with(Default::default)
            .position_encodings
            .get_or_insert_with(|| vec![lsp_types::PositionEncodingKind::UTF8]);
        let init_params = lsp_types::InitializeParams {
            workspace_folders,
            capabilities,
            ..Default::default()
        };

        let _ = self.request::<lsp_types::request::Initialize>(init_params);
        self.notify::<lsp_types::notification::Initialized>(lsp_types::InitializedParams {});
    }

    /// Send a `textDocument/didOpen` notification for `uri` with
    /// `text` as the document body.
    pub fn open_document(&self, uri: &str, text: &str) {
        let params = lsp_types::DidOpenTextDocumentParams {
            text_document: lsp_types::TextDocumentItem {
                uri: uri.parse().expect("test uri must parse"),
                language_id: "beancount".to_string(),
                version: 1,
                text: text.to_string(),
            },
        };
        self.notify::<lsp_types::notification::DidOpenTextDocument>(params);
    }

    /// Send a typed LSP request and block until the matching response
    /// arrives. Returns the deserialized response payload.
    ///
    /// # Panics
    ///
    /// Panics if the server returns an error response or the
    /// payload fails to deserialize. Tests that expect an error
    /// response should use [`Self::request_raw`].
    pub fn request<R>(&mut self, params: R::Params) -> R::Result
    where
        R: RequestTrait,
        R::Params: Serialize,
        R::Result: DeserializeOwned,
    {
        let id = self.next_request_id();
        let req = Request {
            id: id.clone(),
            method: R::METHOD.to_string(),
            params: serde_json::to_value(params).expect("params serialize"),
        };
        self.conn()
            .sender
            .send(Message::Request(req))
            .expect("send to server");

        let resp = self.expect_response(&id);
        let result = match resp.response_result {
            Ok(result) => result,
            Err(error) => {
                panic!("server returned error on {}: {error:?}", R::METHOD)
            }
        };
        serde_json::from_value(result).expect("response deserialize")
    }

    /// Send a pre-built `lsp_server::Request` without waiting for the
    /// response. Returns immediately after the message is on the wire.
    ///
    /// Tests use this when they need to interleave a follow-up message
    /// (typically `$/cancelRequest`) between issuing a request and
    /// receiving its response. The typed [`Self::request`] blocks
    /// until the response arrives, which is the wrong primitive for
    /// race tests.
    ///
    /// Pair with [`Self::expect_response`] / [`Self::expect_response_timeout`]
    /// to retrieve the response later.
    pub fn raw_send_request(
        &self,
        req: Request,
    ) -> Result<(), crossbeam_channel::SendError<Message>> {
        self.conn().sender.send(Message::Request(req))
    }

    /// Send a typed notification.
    pub fn notify<N>(&self, params: N::Params)
    where
        N: NotificationTrait,
        N::Params: Serialize,
    {
        let notif = Notification {
            method: N::METHOD.to_string(),
            params: serde_json::to_value(params).expect("params serialize"),
        };
        self.conn()
            .sender
            .send(Message::Notification(notif))
            .expect("send to server");
    }

    /// Block until the response matching `id` arrives. Notifications
    /// and server-initiated requests that arrive in the meantime are
    /// silently drained; if the server returns a Response with a
    /// DIFFERENT id, this PANICS rather than dropping it on the
    /// floor — a wrong-id response is exactly the kind of bug the
    /// harness exists to catch, and silently discarding it would
    /// surface the bug as `timed out waiting for response`, pointing
    /// the diagnosis at the wrong layer.
    ///
    /// Tests that want to observe server notifications (e.g.,
    /// `publishDiagnostics`) should call [`Self::recv_with_timeout`]
    /// explicitly BEFORE issuing the request whose response they
    /// want; once `expect_response` is called, any intervening
    /// notification is gone.
    ///
    /// # Panics
    ///
    /// Panics on timeout, on channel close, or on a wrong-id Response.
    pub fn expect_response(&self, id: &RequestId) -> Response {
        self.expect_response_timeout(id, DEFAULT_TIMEOUT)
    }

    /// Same as [`Self::expect_response`] but with a caller-supplied
    /// timeout. Useful for tests that need to wait longer than the
    /// default (cold-cache cargo-test, heavy fixtures).
    pub fn expect_response_timeout(&self, id: &RequestId, timeout: Duration) -> Response {
        let deadline = Instant::now() + timeout;
        loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            let msg = self
                .conn()
                .receiver
                .recv_timeout(remaining)
                .unwrap_or_else(|e| panic!("timed out waiting for response to {id:?}: {e}"));
            match msg {
                Message::Response(resp) if resp.id == *id => return resp,
                Message::Response(other) => {
                    panic!(
                        "expected response for id {id:?}, got response for id {:?}: {other:?}",
                        other.id
                    );
                }
                Message::Notification(_) | Message::Request(_) => {
                    // Drain server-initiated traffic the test isn't
                    // interested in. Tests that want to observe these
                    // should call `recv_with_timeout` BEFORE the
                    // request whose response they want.
                }
            }
        }
    }

    /// Receive whatever the server sends next (response, notification,
    /// or request). Useful for tests that want to inspect the
    /// server's publishDiagnostics or showMessage traffic.
    pub fn recv_with_timeout(&self, timeout: Duration) -> Option<Message> {
        self.conn().receiver.recv_timeout(timeout).ok()
    }

    /// Send a `$/cancelRequest` for `id`. The server may still
    /// respond to the request (the cancellation race we're explicitly
    /// testing for some tests); other tests use this to verify the
    /// server *honors* cancellation. See [`quirks::nvim_cancel_race`]
    /// for the typical use site.
    pub fn cancel(&self, id: &RequestId) {
        let params = serde_json::json!({ "id": id });
        let notif = Notification {
            method: "$/cancelRequest".to_string(),
            params,
        };
        self.conn()
            .sender
            .send(Message::Notification(notif))
            .expect("send cancel");
    }

    /// Allocate the next request id and return it as an
    /// `lsp_server::RequestId`.
    pub fn next_request_id(&mut self) -> RequestId {
        let id = RequestId::from(self.next_request_id);
        self.next_request_id += 1;
        id
    }

    /// Send the `shutdown` request and wait briefly for its
    /// response. Deliberately does NOT send the `exit` notification:
    /// `main_loop`'s `exit` handler calls [`std::process::exit`],
    /// which would terminate the cargo-test process mid-suite (and
    /// take every other test in this binary with it).
    ///
    /// The shutdown response is observed (best-effort, with a short
    /// timeout) so the server has actually processed the request
    /// before the connection is dropped; otherwise channel-close
    /// could race the request and leave the server's
    /// `shutdown_requested` flag unset. The server is then wound
    /// down by dropping the connection in [`Drop::drop`]: channel
    /// closure makes `run_main_loop`'s `select!` return `Err`, which
    /// breaks the loop normally.
    ///
    /// Caveat: `MainLoopState::new` spawns an internal `lsp-worker`
    /// thread for background jobs (codeLens/resolve, semanticTokens).
    /// Its join handle is not exposed, so the harness can't join it.
    /// In practice the worker exits as soon as its `job_sender` is
    /// dropped (which happens when `MainLoopState` drops at the end
    /// of `run_main_loop`), but a long-running job in flight at
    /// shutdown time will keep the worker alive past this `Drop`.
    fn shutdown(&mut self) {
        let id = self.next_request_id();
        if self
            .conn()
            .sender
            .send(Message::Request(Request {
                id: id.clone(),
                method: "shutdown".to_string(),
                params: serde_json::json!(null),
            }))
            .is_err()
        {
            // Channel already closed (server panicked or exited).
            // Nothing to wait for.
            return;
        }
        // Short timeout: most tests have already drained their own
        // responses by this point, so the shutdown response is the
        // very next message. We don't reuse `expect_response_timeout`
        // because we don't want a panic in Drop on timeout (which
        // would abort the test process).
        let deadline = Instant::now() + Duration::from_millis(500);
        loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return;
            }
            match self.conn().receiver.recv_timeout(remaining) {
                Ok(Message::Response(resp)) if resp.id == id => return,
                Ok(_) => continue,
                Err(_) => return,
            }
        }
    }
}

impl Drop for LspTestClient {
    fn drop(&mut self) {
        self.shutdown();
        // Drop the connection BEFORE join: closing the sender is what
        // makes the server's `select! recv(receiver)` return `Err`
        // and `run_main_loop` break out cleanly. Without this, the
        // server thread would block forever and the join would hang.
        drop(self.client.take());
        if let Some(handle) = self.server_thread.take()
            && let Err(panic_payload) = handle.join()
        {
            // A panic inside `run_main_loop` is a real bug. Two
            // cases, picked apart by `std::thread::panicking()`:
            //
            // 1. Test thread NOT panicking: `resume_unwind` to
            //    propagate the server panic as the test failure.
            //    This is the case the eager-resolve harness was
            //    built to surface.
            //
            // 2. Test thread already panicking: `resume_unwind`
            //    inside Drop on an unwinding stack would abort the
            //    process via double-panic, taking down the rest of
            //    the test binary. We don't want to silence the
            //    server bug either, so write it to stderr with a
            //    loud, scrubbable prefix and a tagged payload. CI
            //    log scrapers should grep for `harness-fatal:` to
            //    surface these alongside the primary failure.
            if !std::thread::panicking() {
                std::panic::resume_unwind(panic_payload);
            }
            let payload_str = panic_payload
                .downcast_ref::<&'static str>()
                .copied()
                .or_else(|| panic_payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("<non-string panic payload>");
            eprintln!(
                "\n=== harness-fatal: server thread panicked during \
                 cleanup of an already-panicking test ===\n\
                 payload: {payload_str}\n\
                 (Not re-raised because we are mid-unwind; double-panic \
                 would abort the test binary and lose remaining \
                 tests. Grep CI logs for `harness-fatal:` to surface \
                 alongside the primary test failure.)\n"
            );
        }
    }
}

/// Minimal `ServerCapabilities` value used by the harness. Tests
/// shouldn't need to inspect what's advertised; the real server's
/// capabilities are exercised by handler-specific tests in
/// `src/handlers/`. The harness just needs SOME capabilities object
/// to satisfy `initialize_finish`.
fn minimal_server_capabilities() -> serde_json::Value {
    serde_json::json!({
        "positionEncoding": "utf-8",
        "textDocumentSync": 1,
        "codeLensProvider": { "resolveProvider": true },
        "completionProvider": { "resolveProvider": true },
        "diagnosticProvider": null,
    })
}

/// Compose a typical `file://` URI for a test document. Use this so
/// every test agrees on the URI format without each one having to
/// remember the `file:///` prefix.
///
/// The name is anchored to an absolute path for the RUNNING platform, not
/// pasted after `file:///`. `file:///smoke.beancount` has no drive letter, so
/// on Windows it is not a local file at all: the server cannot resolve it,
/// never answers, and the test fails 15 seconds later on a timeout rather than
/// on anything to do with its subject.
#[must_use]
pub fn test_uri(name: &str) -> String {
    let base = if cfg!(windows) {
        std::path::PathBuf::from("C:\\lsp-tests")
    } else {
        std::path::PathBuf::from("/lsp-tests")
    };
    uri_for(&base.join(name))
}

/// The `file:` URI for a real path on disk.
///
/// Through the crate's own converter, because these tests need A valid URI for
/// a temp file — the URI is not their subject, the protocol behavior is.
/// `format!("file://{}", path.display())` was used at fifteen sites and omits
/// the third slash of a Windows drive URI and percent-encodes nothing, so every
/// one of them failed the moment this suite first ran on Windows.
///
/// A test whose SUBJECT is the encoding must build its input independently
/// instead — see `a_relative_document_resolves_under_a_percent_encoded_directory`.
#[must_use]
pub fn uri_for(path: &std::path::Path) -> String {
    rustledger_lsp::path_to_uri(path)
        .unwrap_or_else(|e| panic!("no file URI for {}: {e}", path.display()))
        .as_str()
        .to_string()
}

/// The file name, for writing an `include` into a ledger fixture.
///
/// An `include` target is a beancount STRING, where `\` is an escape: an
/// absolute Windows path written into one parses as `C:Users<tab>...` — `\t`
/// really does become a tab — so the include silently resolves to nothing.
/// Four fixtures did this, and only one of them failed; the other three went on
/// passing on Windows while the ledger they set up was not the ledger they
/// meant. Includes here are relative to the journal's own directory, which is
/// how real ledgers are written anyway.
#[must_use]
pub fn include_name(path: &std::path::Path) -> String {
    path.file_name()
        .expect("fixture paths have a file name")
        .to_string_lossy()
        .into_owned()
}

/// Do these two URIs name the same file?
///
/// Compares PATHS, never the URI strings. One file has many URI spellings, and
/// the server builds its own from the loader's canonicalized source-map path
/// while a test builds one from the temp directory it created. On Linux those
/// happen to be the same string. On Windows they are not — `std::env::temp_dir`
/// hands back a path whose case, and sometimes 8.3 short form, differs from
/// what `canonicalize` returns — so `p.uri.as_str() == expected` silently never
/// matched and the test sat waiting for a notification that had already
/// arrived, failing 15 seconds later on a timeout.
///
/// This is the same defect the diagnostics cache had, in a test rather than in
/// the server: a `Uri` is a string, and a string is not an identity.
#[must_use]
pub fn same_file(uri: &lsp_types::Uri, expected: &str) -> bool {
    let expected: lsp_types::Uri = match expected.parse() {
        Ok(u) => u,
        Err(_) => return false,
    };
    match (
        rustledger_lsp::uri_to_path(uri),
        rustledger_lsp::uri_to_path(&expected),
    ) {
        // `canonical_for_loader_lookup`, not `canonicalize`: the server's path
        // comes from the loader's canonicalized source map and the test's from
        // the temp dir it made, so this is the loader-spelling question, not
        // the identity one. `AbsPathBuf` will not compile the latter.
        //
        // BOTH sides must resolve for the canonical comparison to mean
        // anything. An earlier version wrote `a.canonical() == b.canonical()`,
        // and for two paths that do not exist that is `None == None` — true.
        // Every `test_uri` names a path that never exists, so this helper
        // answered "same file" for ANY pair of unresolvable URIs, and thirteen
        // assertions built on it matched whatever notification arrived first.
        // The guard written to stop tests asserting nothing became one.
        (Ok(a), Ok(b)) => {
            if a == b {
                return true;
            }
            match (
                a.canonical_for_loader_lookup(),
                b.canonical_for_loader_lookup(),
            ) {
                (Some(a), Some(b)) => a == b,
                _ => false,
            }
        }
        _ => false,
    }
}

/// `Option` views of the response's result/error. lsp-server 0.10 stores these
/// as a flat `response_result: Result<Value, ResponseError>`
/// (rust-analyzer/lsp-server@0.10.0 reverted the 0.9 `ResponseKind` enum).
pub fn response_ok(resp: Response) -> Option<serde_json::Value> {
    resp.response_result.ok()
}

/// The error half of [`response_ok`].
pub fn response_err(resp: Response) -> Option<lsp_server::ResponseError> {
    resp.response_result.err()
}
