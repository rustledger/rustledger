//! Main LSP server implementation.

use crate::handlers::execute_command::COMMANDS;
use crate::handlers::on_type_formatting::{FIRST_TRIGGER_CHARACTER, MORE_TRIGGER_CHARACTERS};
use crate::handlers::semantic_tokens::get_capabilities as get_semantic_tokens_capabilities;
use crate::handlers::signature_help::TRIGGER_CHARACTERS as SIGNATURE_TRIGGER_CHARACTERS;
use crate::ledger_state::{LspConfig, discover_journal_file};
use crate::main_loop::run_main_loop;
use crate::uri_to_path;
use lsp_server::Connection;
use lsp_types::InitializeParams;

/// The LSP server.
pub struct Server {
    /// Connection to the LSP client.
    connection: Connection,
    /// Initialize parameters from client.
    init_params: InitializeParams,
    /// LSP configuration parsed from init options.
    config: LspConfig,
    /// Position encoding negotiated with the client during
    /// `initialize`. Handler code emitting `Position` values must
    /// consult this so output aligns with what the client expects.
    position_encoding: crate::handlers::utils::PositionEncoding,
}

impl Server {
    /// Create a new LSP server from a connection.
    /// `config` is parsed by the caller rather than here, because
    /// `start_stdio` already needs it to decide which capabilities to
    /// advertise. Parsing twice invited the two copies to disagree the moment
    /// an option gained validation or a default.
    pub fn new(
        connection: Connection,
        init_params: InitializeParams,
        position_encoding: crate::handlers::utils::PositionEncoding,
        config: LspConfig,
    ) -> Self {
        if let Some(ref journal) = config.journal_file {
            tracing::info!("Journal file configured: {}", journal.display());
        }

        Self {
            connection,
            init_params,
            config,
            position_encoding,
        }
    }

    /// Run the server's main loop. Returns the exit code produced by
    /// the `exit` notification (or 0 if the channel closed without
    /// one). The caller is responsible for draining IO threads
    /// (`io_threads.join()`) before terminating the process — without
    /// that drain, the writer can lose the shutdown response queued
    /// when the loop broke.
    #[must_use]
    pub fn run(self) -> i32 {
        tracing::info!("Starting Beancount Language Server v{}", crate::VERSION);

        // Resolve journal file path relative to workspace root if needed
        let journal_file = self.resolve_journal_path();

        if let Some(ref path) = journal_file {
            tracing::info!("Using journal file: {}", path.display());
        }

        if let Some(folders) = &self.init_params.workspace_folders
            && let Some(folder) = folders.first()
        {
            tracing::info!("Workspace root: {}", folder.uri.as_str());
        }

        // Run the main event loop with the journal file configuration
        // and the negotiated position encoding (so handlers emit
        // positions in the encoding the client expects).
        let (sender, receiver) = (self.connection.sender, self.connection.receiver);
        let code = run_main_loop(
            receiver,
            sender,
            journal_file,
            workspace_roots(&self.init_params),
            self.config.root_scan_limits,
            self.position_encoding,
            self.init_params.capabilities,
        );

        tracing::info!("Server shutdown complete (exit code {code})");
        code
    }

    /// Resolve the journal file path, making it absolute if necessary.
    /// If no explicit journal file is configured, attempts auto-discovery.
    fn resolve_journal_path(&self) -> Option<std::path::PathBuf> {
        // Get workspace root path for resolution and discovery
        let workspace_root = self.get_workspace_root();

        // If explicit config provided, resolve it
        if let Some(journal) = &self.config.journal_file {
            return self.resolve_explicit_journal(journal, workspace_root.as_deref());
        }

        let discovered = Self::discover_at_startup(workspace_root.as_deref());
        if discovered.is_none() {
            tracing::debug!("No journal file configured or discovered");
        }
        discovered
    }

    /// The root journal found at startup, with no `journalFile` configured: a
    /// conventionally named root directly in the workspace folder, and
    /// nothing at all without one.
    ///
    /// Without a workspace folder this used to look in the process cwd (#2290),
    /// which is wherever the editor happened to be launched, often `$HOME`, so
    /// a `~/main.beancount` was loaded for a file in an unrelated directory.
    /// Single-file mode now follows the same rule as every other search
    /// ([`rustledger_loader::root_search_ceiling`]): when a file is opened,
    /// its VCS root below `$HOME`, or else its own directory. The cwd is not
    /// an input here at all, so it cannot leak back in.
    fn discover_at_startup(workspace_root: Option<&std::path::Path>) -> Option<std::path::PathBuf> {
        workspace_root.and_then(discover_journal_file)
    }

    /// Get the workspace root path from init params: the first of
    /// [`workspace_roots`].
    fn get_workspace_root(&self) -> Option<std::path::PathBuf> {
        workspace_roots(&self.init_params).into_iter().next()
    }

    /// Resolve an explicitly configured journal path.
    fn resolve_explicit_journal(
        &self,
        journal: &std::path::Path,
        workspace_root: Option<&std::path::Path>,
    ) -> Option<std::path::PathBuf> {
        // If already absolute, use as-is
        if journal.is_absolute() {
            return Some(journal.to_path_buf());
        }

        // Try to resolve relative to workspace root
        if let Some(root) = workspace_root {
            let resolved = root.join(journal);
            if resolved.exists() {
                return Some(resolved);
            }
        }

        // Fall back to current directory
        let resolved = std::env::current_dir()
            .ok()
            .map(|cwd| cwd.join(journal))
            .filter(|p| p.exists());

        if resolved.is_none() {
            tracing::warn!(
                "Journal file '{}' not found relative to workspace or current directory",
                journal.display()
            );
        }

        resolved
    }
}

/// The client's workspace folders as local paths, from `initialize`.
///
/// `workspaceFolders` when the client sends them, otherwise the deprecated
/// `rootUri`, which older clients send alone. Both name the project the user
/// opened, and they bound the server's root search (see
/// [`rustledger_loader::root_search_ceiling`]), so a client that sent only
/// `rootUri` would otherwise be treated as having no workspace and get a
/// narrower search than its user expects.
///
/// A folder that is not a local path (`vscode-remote://`, a WSL UNC share,
/// `untitled:`) is skipped with a warning rather than silently: without it the
/// ledger may never load and every feature returns empty with nothing in the
/// log.
#[must_use]
pub fn workspace_roots(params: &InitializeParams) -> Vec<std::path::PathBuf> {
    let to_path = |uri: &lsp_types::Uri| {
        // `uri_to_path` yields an `AbsPathBuf`; the loader API wants a plain
        // `PathBuf`, so the invariant is dropped deliberately at this one
        // boundary rather than silently.
        uri_to_path(uri)
            .map_err(|e| {
                tracing::warn!("workspace root {} is not a local path: {e}", uri.as_str());
            })
            .ok()
            .map(crate::AbsPathBuf::into_path_buf)
    };
    if let Some(folders) = params.workspace_folders.as_ref().filter(|f| !f.is_empty()) {
        return folders.iter().filter_map(|f| to_path(&f.uri)).collect();
    }
    #[allow(deprecated)] // the fallback for clients that send nothing newer
    let root_uri = params.root_uri.as_ref();
    root_uri.and_then(to_path).into_iter().collect()
}

/// Start the LSP server using stdio transport.
///
/// Returns the exit code that the `exit` notification supplied (0 for
/// a clean shutdown, 1 for exit-without-prior-shutdown per LSP spec).
/// If the channel closed without an `exit` notification, returns 0.
///
/// Critically, `io_threads.join()` is called BEFORE returning, so the
/// shutdown response queued in the writer thread's channel is fully
/// flushed to stdout. Previously the production exit path called
/// `process::exit(code)` from inside the main loop, which terminated
/// the process before the writer could flush — losing the shutdown
/// response on slow runners (the `stdio_smoke` CI flake).
pub fn start_stdio() -> Result<i32, Box<dyn std::error::Error + Send + Sync>> {
    tracing::info!("Starting LSP server on stdio");

    // Create connection using stdio
    let (connection, io_threads) = Connection::stdio();

    // Wait for initialize request
    let (id, params) = connection.initialize_start()?;
    let init_params: InitializeParams = serde_json::from_value(params)?;

    // Negotiate position encoding. Our handler stack emits LSP
    // positions as UTF-8 byte offsets, so prefer UTF-8 if the
    // client advertises it (LSP 3.17+; VS Code, neovim, helix, and
    // most modern clients do). If the client doesn't advertise
    // UTF-8, the LSP spec requires the server to use UTF-16 (the
    // default), in which case our byte-based positions are wrong
    // for non-ASCII content — a server-wide latent bug tracked
    // separately. The negotiation here at least makes us correct
    // for modern clients without any handler-side conversion.
    let position_encoding = init_params
        .capabilities
        .general
        .as_ref()
        .and_then(|g| g.position_encodings.as_ref())
        .and_then(|encs| {
            encs.contains(&lsp_types::PositionEncodingKind::UTF8)
                .then_some(lsp_types::PositionEncodingKind::UTF8)
        });

    // Derive the handler-facing `PositionEncoding` once, BEFORE
    // `position_encoding` moves into the `ServerCapabilities` field
    // below. The `Option<PositionEncodingKind>` is non-Copy, so we
    // can't borrow it after the move; computing here also makes the
    // negotiated-encoding-vs-handler-encoding mapping explicit at
    // the negotiation site.
    let handler_encoding =
        crate::handlers::utils::PositionEncoding::from_negotiated(position_encoding.as_ref());

    // Parsed ONCE, here, and handed to `Server::new` below. Capability
    // advertisement needs it (a client that declines the amount swatch should
    // not be told the server offers one -- sign still reaches it through the
    // `negative` semantic-token modifier, which costs no layout, #2245) and so
    // does the running server, and two parses could drift.
    let config = LspConfig::from_init_options(init_params.initialization_options.as_ref());
    let amount_colors = config.amount_colors;

    // Build server capabilities
    let capabilities = lsp_types::ServerCapabilities {
        position_encoding,
        // `save`: a file created under an include glob joins the ledger when
        // it is saved, and a client that watches no files says so with
        // `didSave` alone (#3474). Without the text: it is read from disk.
        text_document_sync: Some(lsp_types::TextDocumentSyncCapability::Options(
            lsp_types::TextDocumentSyncOptions {
                open_close: Some(true),
                change: Some(lsp_types::TextDocumentSyncKind::FULL),
                save: Some(lsp_types::TextDocumentSyncSaveOptions::SaveOptions(
                    lsp_types::SaveOptions {
                        include_text: Some(false),
                    },
                )),
                ..Default::default()
            },
        )),
        completion_provider: Some(lsp_types::CompletionOptions {
            trigger_characters: Some(vec![
                ":".to_string(),  // Account segments
                " ".to_string(),  // After keywords
                "\"".to_string(), // Strings (payees, narrations)
                "#".to_string(),  // Tags
                "^".to_string(),  // Links
            ]),
            resolve_provider: Some(true), // Enable completion resolve for detailed info
            ..Default::default()
        }),
        definition_provider: Some(lsp_types::OneOf::Left(true)),
        references_provider: Some(lsp_types::OneOf::Left(true)),
        hover_provider: Some(lsp_types::HoverProviderCapability::Simple(true)),
        document_symbol_provider: Some(lsp_types::OneOf::Left(true)),
        semantic_tokens_provider: Some(get_semantic_tokens_capabilities()),
        code_action_provider: Some(lsp_types::CodeActionProviderCapability::Options(
            lsp_types::CodeActionOptions {
                code_action_kinds: Some(vec![
                    lsp_types::CodeActionKind::QUICKFIX,
                    lsp_types::CodeActionKind::REFACTOR,
                ]),
                resolve_provider: Some(true), // Enable resolve for lazy-loading edits
                work_done_progress_options: Default::default(),
            },
        )),
        workspace_symbol_provider: Some(lsp_types::OneOf::Left(true)),
        rename_provider: Some(lsp_types::OneOf::Right(lsp_types::RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: Default::default(),
        })),
        document_formatting_provider: Some(lsp_types::OneOf::Left(true)),
        document_range_formatting_provider: Some(lsp_types::OneOf::Left(true)),
        document_link_provider: Some(lsp_types::DocumentLinkOptions {
            resolve_provider: Some(true), // Enable resolve to verify file existence
            work_done_progress_options: Default::default(),
        }),
        inlay_hint_provider: Some(lsp_types::OneOf::Right(
            lsp_types::InlayHintServerCapabilities::Options(lsp_types::InlayHintOptions {
                resolve_provider: Some(true), // Enable resolve for rich tooltips
                work_done_progress_options: Default::default(),
            }),
        )),
        selection_range_provider: Some(lsp_types::SelectionRangeProviderCapability::Simple(true)),
        folding_range_provider: Some(lsp_types::FoldingRangeProviderCapability::Simple(true)),
        document_highlight_provider: Some(lsp_types::OneOf::Left(true)),
        linked_editing_range_provider: Some(
            lsp_types::LinkedEditingRangeServerCapabilities::Simple(true),
        ),
        document_on_type_formatting_provider: Some(lsp_types::DocumentOnTypeFormattingOptions {
            first_trigger_character: FIRST_TRIGGER_CHARACTER.to_string(),
            more_trigger_character: Some(
                MORE_TRIGGER_CHARACTERS
                    .iter()
                    .map(|s| s.to_string())
                    .collect(),
            ),
        }),
        code_lens_provider: Some(lsp_types::CodeLensOptions {
            resolve_provider: Some(true), // Enable resolve for lazy-loading balance verification
        }),
        color_provider: amount_colors.then_some(lsp_types::ColorProviderCapability::Simple(true)),
        declaration_provider: Some(lsp_types::DeclarationCapability::Simple(true)),
        call_hierarchy_provider: Some(lsp_types::CallHierarchyServerCapability::Simple(true)),
        signature_help_provider: Some(lsp_types::SignatureHelpOptions {
            trigger_characters: Some(
                SIGNATURE_TRIGGER_CHARACTERS
                    .iter()
                    .map(|s| s.to_string())
                    .collect(),
            ),
            retrigger_characters: None,
            work_done_progress_options: Default::default(),
        }),
        execute_command_provider: Some(lsp_types::ExecuteCommandOptions {
            commands: COMMANDS.iter().map(|s| s.to_string()).collect(),
            work_done_progress_options: Default::default(),
        }),
        // Type hierarchy: advertised via experimental until lsp-types adds native support
        experimental: Some(serde_json::json!({
            "typeHierarchyProvider": true
        })),
        // Workspace capabilities
        workspace: Some(lsp_types::WorkspaceServerCapabilities {
            workspace_folders: Some(lsp_types::WorkspaceFoldersServerCapabilities {
                supported: Some(true),
                change_notifications: Some(lsp_types::OneOf::Left(true)),
            }),
            file_operations: None, // File operations (create/rename/delete) not needed for Beancount
        }),
        ..Default::default()
    };

    let server_info = lsp_types::ServerInfo {
        name: "rledger-lsp".to_string(),
        version: Some(crate::VERSION.to_string()),
    };

    let init_result = lsp_types::InitializeResult {
        capabilities,
        server_info: Some(server_info),
    };

    // Complete initialization handshake
    connection.initialize_finish(id, serde_json::to_value(init_result)?)?;

    tracing::info!("LSP initialized successfully");

    // Create and run server with the handler-facing position encoding
    // (derived above at the negotiation site).
    let server = Server::new(connection, init_params, handler_encoding, config);
    let exit_code = server.run();

    // Drain the writer thread BEFORE returning. The main loop has
    // already broken (either via the `exit` notification or because
    // the channel closed), but the writer may still be flushing the
    // shutdown response queued just before. Without this drain, a
    // subsequent `process::exit` in `main()` would kill the writer
    // mid-flush; with it, the response reaches stdout before main
    // tears down.
    io_threads.join()?;

    Ok(exit_code)
}

#[cfg(test)]
mod tests {
    use super::{Server, workspace_roots};

    fn init_params(json: serde_json::Value) -> lsp_types::InitializeParams {
        serde_json::from_value(json).expect("valid InitializeParams")
    }

    /// Every workspace folder bounds the root search, not just the first,
    /// and `rootUri` is the fallback for clients that send nothing newer.
    #[test]
    fn test_workspace_roots_from_folders_then_root_uri() {
        let a = crate::test_abs("ws/a");
        let b = crate::test_abs("ws/b");
        let ua = crate::path_to_uri(&a).expect("uri");
        let ub = crate::path_to_uri(&b).expect("uri");

        let both = init_params(serde_json::json!({
            "capabilities": {},
            "rootUri": ub.as_str(),
            "workspaceFolders": [
                {"uri": ua.as_str(), "name": "a"},
                {"uri": ub.as_str(), "name": "b"},
            ],
        }));
        assert_eq!(workspace_roots(&both), vec![a.clone(), b.clone()]);

        let root_only = init_params(serde_json::json!({
            "capabilities": {},
            "rootUri": ua.as_str(),
            "workspaceFolders": [],
        }));
        assert_eq!(workspace_roots(&root_only), vec![a]);

        let none = init_params(serde_json::json!({"capabilities": {}, "rootUri": null}));
        assert!(workspace_roots(&none).is_empty());
    }

    /// Startup discovery looks in the workspace folder and nowhere else: with
    /// no workspace folder it finds nothing, whatever the launch directory
    /// holds (the file-open search then applies the single-file rule).
    #[test]
    fn test_discover_at_startup_uses_only_the_workspace_folder() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root = tmp.path().join("main.beancount");
        std::fs::write(&root, "").expect("write root");
        assert_eq!(Server::discover_at_startup(Some(tmp.path())), Some(root));
        assert_eq!(Server::discover_at_startup(None), None);
    }
}
