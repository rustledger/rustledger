//! Document links handler for clickable paths.
//!
//! Provides clickable links for:
//! - `include` directive paths
//! - `document` directive paths
//! - the string value of every metadata entry whose key starts with
//!   `document`, on any directive or posting, resolved as Fava's
//!   `statement_path` resolves it (#3483)
//!
//! Supports resolve for lazy-loading targets and verifying file existence.

use lsp_types::{DocumentLink, DocumentLinkParams, Range, Uri};
use rustledger_core::{Directive, MetaValue};
use rustledger_loader::{DiskFileSystem, FileSystem};
use rustledger_parser::cst::ast::{AstNode, AstToken, MetaEntry, Posting};
use rustledger_parser::{ParseResult, Spanned, SyntaxKind};
use std::path::{Path, PathBuf};

use super::utils::{LineIndex, PositionEncoding};

/// Handle a document links request.
///
/// `ledger` is the loaded ledger's directives, when one is loaded
/// (`rustledger.journalFile`, or a root found at startup): the `document`
/// entries a bare filename in `document:` metadata is looked up in. Without
/// it the lookup uses the open file's own `document` directives.
pub fn handle_document_links(
    params: &DocumentLinkParams,
    source: &str,
    parse_result: &ParseResult,
    ledger: Option<&[Spanned<Directive>]>,
    encoding: PositionEncoding,
) -> Option<Vec<DocumentLink>> {
    let mut links = Vec::new();
    let base_uri = &params.text_document.uri;

    // The document's own URI is what the resolve phase gets. NOT a path
    // string: `data` is JSON, a JSON string must be valid UTF-8, and a Unix
    // path is arbitrary bytes — so any path put here is `to_string_lossy`'d and
    // a directory whose name is not valid UTF-8 arrives as U+FFFD, naming
    // something that does not exist (#1877). A URI is ASCII by construction and
    // `proto::uri_to_path` inverts it exactly, so the bytes survive the trip.
    let line_index = LineIndex::new(source, encoding);

    for spanned in &parse_result.directives {
        if let Directive::Document(doc) = &spanned.value {
            // Create link for document path
            let path_str = doc.path.to_string();
            if let Some(link) =
                create_document_link(&line_index, spanned.span.start(), &path_str, base_uri)
            {
                links.push(link);
            }
        }
    }

    // `document:` metadata values, linked as Fava links them (#3483).
    links.extend(metadata_document_links(
        &line_index,
        parse_result,
        ledger,
        base_uri,
    ));

    // Also look for include directives in comments/options
    // (includes are typically parsed as options, not directives)
    for (line_num, line) in source.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.starts_with("include")
            && let Some(link) = parse_include_line(line, line_num as u32, &line_index, base_uri)
        {
            links.push(link);
        }
    }

    if links.is_empty() { None } else { Some(links) }
}

/// Handle a document link resolve request.
/// Resolves the target URI and verifies the file exists.
pub fn handle_document_link_resolve(link: DocumentLink) -> DocumentLink {
    let mut resolved = link.clone();

    if let Some(data) = &link.data {
        let path = data.get("path").and_then(|v| v.as_str()).unwrap_or("");
        // The ledger's own URI -> its directory, losslessly. `uri_to_path`
        // percent-decodes to real bytes, so a non-UTF-8 directory name survives
        // (#1877); the old payload carried a `to_string_lossy` path string and
        // turned those bytes into U+FFFD.
        let base_dir: Option<PathBuf> = data
            .get("base_uri")
            .and_then(|v| v.as_str())
            .and_then(|s| s.parse::<Uri>().ok())
            .and_then(|u| crate::uri_to_path(&u).ok())
            .and_then(|p| p.parent().map(Path::to_path_buf));
        let kind = data.get("kind").and_then(|v| v.as_str()).unwrap_or("file");

        // A bare filename in `document:` metadata that named a ledger
        // `document` entry carries that entry's file, found when the link was
        // made (`metadata_document_links`), and how many entries matched.
        let looked_up: Option<PathBuf> = data
            .get("target_uri")
            .and_then(|v| v.as_str())
            .and_then(|s| s.parse::<Uri>().ok())
            .and_then(|u| crate::uri_to_path(&u).ok())
            .map(crate::AbsPathBuf::into_path_buf);
        let matches = data.get("matches").and_then(serde_json::Value::as_u64);

        // A glob `include` (e.g. `transactions/*.bean`) is valid — the loader
        // expands it on load — so a literal path-exists check wrongly reports
        // "File not found" for the pattern (issue #1647). Only `include` paths
        // are glob-expanded by the loader; `document` paths are always literal
        // and may legitimately contain `[`/`*`/`?` in real filenames, so never
        // glob-detect those. `is_glob_pattern` is the loader's own detector,
        // shared so the two cannot disagree.
        let is_glob = kind == "include" && rustledger_loader::is_glob_pattern(path);

        // Resolve the path. A `document` path through the loader's own
        // resolver, so the link names the file the loaded entry names
        // (#3519); a literal `include` as the loader spells the file it opens
        // (#3545); a glob `include` as the pattern the loader expands, its
        // `..` left for the expansion, as the loader and beancount leave it.
        let resolved_path = if looked_up.is_some() {
            looked_up
        } else if kind == "document" {
            resolve_document_target(path, base_dir.as_deref())
        } else if is_glob {
            resolve_full_path(path, base_dir.as_deref())
        } else {
            resolve_include_target(path, base_dir.as_deref())
        };

        // For a glob, the first match (the clickable target) and the count, by
        // the loader's own expansion, so the link names the files a load reads.
        // `pattern_ok` distinguishes a syntactically invalid pattern (the
        // loader reports a distinct error) from one that matches nothing.
        //
        // A match is counted only if it exists at the path the loader opens.
        // The expansion lists directories through the OS, which follows a
        // symlink before applying `..`, while the loader opens the lexically
        // collapsed spelling; the two can differ, and then the loader (and
        // beancount 3.2.3) report the collapsed file missing (#3566).
        let (glob_first, glob_count, glob_missing, pattern_ok) = if is_glob {
            // `glob` takes a `&str` pattern, so a PATTERN under a non-UTF-8
            // directory is still lossy — a limitation of that crate, not of the
            // payload. The matches it returns are `PathBuf` and are kept as
            // such, and the far commoner literal-path branch below is fully
            // lossless now, which is what #1877 was about.
            match resolved_path
                .as_ref()
                .map(|p| DiskFileSystem.glob(&p.to_string_lossy()))
            {
                Some(Ok(paths)) => {
                    // Each match spelled as the loader opens it
                    // (`normalize_lexical`, as `Loader::load_recursive` does
                    // per matched path), so a `..` the expansion kept
                    // collapses textually here as it does there (#3545).
                    let (found, missing): (Vec<PathBuf>, Vec<PathBuf>) = paths
                        .into_iter()
                        .map(|p| DiskFileSystem.normalize_lexical(&p))
                        .partition(|p| p.exists());
                    // The target is the first match that exists; when none
                    // does, the first missing one, the file `rledger check`
                    // reports (the tooltip then says "File not found").
                    let count = found.len();
                    let first = found
                        .into_iter()
                        .next()
                        .or_else(|| missing.first().cloned());
                    (first, count, missing.len(), true)
                }
                Some(Err(_)) => (None, 0, 0, false),
                None => (None, 0, 0, true),
            }
        } else {
            (None, 0, 0, true)
        };

        let exists = if is_glob {
            glob_count > 0
        } else {
            resolved_path
                .as_ref()
                .map(|p| Path::new(p).exists())
                .unwrap_or(false)
        };

        // Set target URI. For a glob, point at the first matched file so the
        // link is still clickable; otherwise the resolved path itself.
        let target_path = if is_glob {
            glob_first
        } else {
            resolved_path.clone()
        };
        if let Some(ref full_path) = target_path {
            // Resolve symlinks through the OS before converting, as the
            // loader's file identity (`DiskFileSystem::normalize`) does, so
            // the target is the file `rledger check` reads, spelled as its
            // source map spells it.
            //
            // Every path arrives here with its `.` and `..` already collapsed
            // textually, as beancount (`normpath`) and the loader
            // (`normalize_lexical`) collapse them: a `document` path by
            // `resolve_document_target`, a literal `include` by
            // `resolve_include_target`, a glob's first match above. That
            // order matters: POSIX applies `..` AFTER following a symlink, so
            // with `a/link -> ../b/c`, `canonicalize("a/link/../x")` lands on
            // `b/x` while the loader reads `a/x` (#3545). `path_to_uri`
            // deliberately does not normalize, so the resolution belongs here.
            //
            // When the file does NOT exist there is nothing to resolve and the
            // lexical path is the honest answer; the tooltip says
            // "File not found" in that case anyway.
            let resolved_target =
                std::fs::canonicalize(full_path).unwrap_or_else(|_| full_path.clone());
            match crate::path_to_uri(&resolved_target) {
                Ok(uri) => resolved.target = Some(uri),
                // Every sibling site warns; this one silently produced a link
                // with no target, which an editor renders as unclickable text
                // with no way to find out why.
                Err(e) => tracing::warn!(
                    "document link: no file URI for {}: {e}",
                    full_path.display()
                ),
            }
        }

        // Set tooltip based on existence
        let tooltip = if is_glob {
            if !pattern_ok {
                format!("⚠ Invalid include pattern: {}", path)
            } else if exists && glob_missing == 0 {
                format!("Open {} included file(s) matching: {}", glob_count, path)
            } else if exists {
                format!(
                    "Open {} included file(s) matching: {} (⚠ {} matched file(s) not found)",
                    glob_count, path, glob_missing
                )
            } else if glob_missing > 0 {
                format!("⚠ File not found: {}", path)
            } else {
                format!("⚠ No files match include pattern: {}", path)
            }
        } else if exists {
            match kind {
                "include" => format!("Open included file: {}", path),
                "document" => match matches {
                    Some(n) if n > 1 => format!(
                        "Open document: {} (the first of {} matching documents)",
                        path, n
                    ),
                    _ => format!("Open document: {}", path),
                },
                _ => format!("Open {}", path),
            }
        } else {
            format!("⚠ File not found: {}", path)
        };
        resolved.tooltip = Some(tooltip);
    }

    resolved
}

/// Resolve a path to its full filesystem path.
///
/// `Path::join`, matching `rustledger_loader`'s own `base_dir.join(include_path)`
/// exactly — including that a backslash is NOT a separator on Unix.
///
/// A previous `file_uri` helper mapped `\` to `/` unconditionally while
/// building the URI, so a Windows-authored `document "statements\jan.pdf"`
/// opened on Linux got a link pointing at `statements/jan.pdf`. That looks
/// friendlier and is wrong: the loader joins the literal string, so
/// `rledger check` looks for a file NAMED `statements\jan.pdf` and reports it
/// missing. The link went somewhere the ledger does not. The same code checked
/// `exists()` on the un-normalized path, so the tooltip already said "File not
/// found" while the target claimed otherwise — one helper disagreeing with both
/// the loader and itself.
///
/// Showing what the loader will actually do is the point of the feature, so a
/// dead link for a genuinely dead include is the correct answer. Fixing it
/// belongs in the loader, for both tools at once, or nowhere.
fn resolve_full_path(path: &str, base_dir: Option<&Path>) -> Option<PathBuf> {
    if Path::new(path).is_absolute() {
        Some(PathBuf::from(path))
    } else {
        base_dir.map(|base| base.join(path))
    }
}

/// Where a literal `include` path points: the file the loader opens for it.
///
/// `Loader::load_recursive` joins the include onto the including file's
/// directory and spells the result with
/// [`FileSystem::normalize_lexical`] (absolute, `.` and `..` collapsed
/// textually, symlinks kept), as beancount's `normpath` does. This calls the
/// same function on the same join, so the link cannot drift from it. Unlike a
/// `document` path, an absolute include is collapsed too: the loader joins
/// (which keeps an absolute path) and normalizes either way.
///
/// Not [`resolve_full_path`]'s plain join: with a symlinked directory on the
/// way, the OS applies `..` after following the link, so the plain join can
/// name another file than the one `rledger check` reads (#3545).
fn resolve_include_target(path: &str, base_dir: Option<&Path>) -> Option<PathBuf> {
    let joined = resolve_full_path(path, base_dir)?;
    Some(DiskFileSystem.normalize_lexical(&joined))
}

/// Where a `document` directive's path points, by the loader's resolver
/// ([`rustledger_loader::resolve_document_path`]): joined onto the directory
/// the ledger was opened from, `.` and `..` collapsed textually, symlinks
/// kept, as beancount and the loaded entry spell it. An absolute path is kept
/// as written. A relative path whose resolved spelling is not UTF-8 (the
/// resolver declines it, and the loader keeps it as written) is joined as the
/// validator then joins it, next to its file.
///
/// Not [`resolve_full_path`]'s plain join: with a symlinked directory on the
/// way, the OS applies `..` after following the link, so the plain join can
/// name another file than the one `rledger check` looks for.
fn resolve_document_target(path: &str, base_dir: Option<&Path>) -> Option<PathBuf> {
    if Path::new(path).is_absolute() {
        return Some(PathBuf::from(path));
    }
    let base = base_dir?;
    Some(
        rustledger_loader::resolve_document_path(&DiskFileSystem, base, path)
            .map_or_else(|| base.join(path), PathBuf::from),
    )
}

/// The metadata keys Fava links to a file: every key starting with this
/// (`key.startswith('document')` in its journal template, which links the
/// value to `statement_path`).
const DOCUMENT_META_PREFIX: &str = "document";

/// A link over the string contents of every metadata entry in the file whose
/// key starts with [`DOCUMENT_META_PREFIX`] and whose value is a string, on a
/// directive or a posting (#3483).
///
/// The target follows Fava's `statement_path`, so the editor opens the file
/// Fava (and rustfava) opens:
///
/// 1. A path, absolute or relative to the file holding the entry, links to
///    that path, resolved as a `document` directive's path is
///    ([`resolve_document_target`], the loader's resolver). The resolve phase
///    checks it exists, as for a `document` directive.
/// 2. A bare filename (no directory component, as Fava's
///    `document_path.name == value` requires) links to the first `document`
///    entry, in ledger order, whose path is the value resolved as in 1, or
///    whose account is one of the entry's accounts and whose filename is the
///    value. The entry's accounts are Fava's `get_entry_accounts`: a
///    transaction's posting accounts, a pad's two accounts, a custom
///    directive's account values, another directive's account; for posting
///    metadata, the posting's account. With several matches the tooltip says
///    how many. With none it falls back to 1, so the resolve phase reports
///    "File not found" unless the file is there.
fn metadata_document_links(
    line_index: &LineIndex<'_>,
    parse_result: &ParseResult,
    ledger: Option<&[Spanned<Directive>]>,
    base_uri: &Uri,
) -> Vec<DocumentLink> {
    let cst = parse_result.syntax_node();
    // CST offsets exclude a leading BOM; directive spans and `line_index`
    // count it (see `selection_range`).
    let bom = if parse_result.has_leading_bom { 3 } else { 0 };
    let mut links = Vec::new();
    let mut documents: Option<Vec<(PathBuf, String)>> = None;
    let base_dir: Option<PathBuf> = crate::uri_to_path(base_uri)
        .ok()
        .and_then(|p| p.parent().map(Path::to_path_buf));

    for node in cst
        .descendants()
        .filter(|n| n.kind() == SyntaxKind::META_ENTRY)
    {
        let Some(entry) = MetaEntry::cast(node.clone()) else {
            continue;
        };
        let Some(key) = entry.key() else {
            continue;
        };
        if !key.text_without_colon().starts_with(DOCUMENT_META_PREFIX) {
            continue;
        }
        let Some(string) = entry.value_string() else {
            continue;
        };
        let Some(value) = string.text_decoded() else {
            continue;
        };
        let range = string.syntax().text_range();
        let start = usize::from(range.start()) + bom;
        let end = usize::from(range.end()) + bom;
        // Inside the quotes.
        let (start_line, start_char) = line_index.offset_to_position(start + 1);
        let (end_line, end_char) = line_index.offset_to_position(end.saturating_sub(1));

        let mut data = serde_json::json!({
            "path": value,
            "base_uri": base_uri.as_str(),
            "kind": "document",
        });
        if is_bare_filename(&value) {
            let documents = documents
                .get_or_insert_with(|| ledger_documents(ledger, parse_result, base_dir.as_deref()));
            let accounts = entry_accounts(&node, parse_result, start);
            let full_path = resolve_document_target(&value, base_dir.as_deref());
            let mut matches = documents.iter().filter(|(path, account)| {
                full_path.as_deref() == Some(path.as_path())
                    || (accounts.iter().any(|a| a == account)
                        && path.file_name() == Some(std::ffi::OsStr::new(&value)))
            });
            if let Some((first, _)) = matches.next() {
                let count = 1 + matches.count();
                match crate::path_to_uri(first) {
                    Ok(uri) => {
                        data["target_uri"] = uri.as_str().into();
                        data["matches"] = count.into();
                    }
                    Err(e) => {
                        tracing::warn!("document link: no file URI for {}: {e}", first.display())
                    }
                }
            }
        }

        links.push(DocumentLink {
            range: Range {
                start: lsp_types::Position::new(start_line, start_char),
                end: lsp_types::Position::new(end_line, end_char),
            },
            target: None,  // Resolved lazily
            tooltip: None, // Resolved lazily
            data: Some(data),
        });
    }
    links
}

/// Whether `value` is a bare filename: its own last component, as Fava's
/// `Path(document.filename).name == value` asks. `./r.pdf` and `a/r.pdf`
/// are not.
fn is_bare_filename(value: &str) -> bool {
    Path::new(value).file_name() == Some(std::ffi::OsStr::new(value))
}

/// The `(path, account)` of every `document` a bare filename is looked up
/// in, in order: the loaded ledger's (paths already resolved by the loader),
/// else this file's own, resolved as the loader resolves them.
fn ledger_documents(
    ledger: Option<&[Spanned<Directive>]>,
    parse_result: &ParseResult,
    base_dir: Option<&Path>,
) -> Vec<(PathBuf, String)> {
    let documents = |directives: &[Spanned<Directive>], resolve: bool| {
        directives
            .iter()
            .filter_map(|d| match &d.value {
                Directive::Document(doc) => {
                    let path = if resolve {
                        resolve_document_target(&doc.path, base_dir)?
                    } else {
                        PathBuf::from(&doc.path)
                    };
                    Some((path, doc.account.to_string()))
                }
                _ => None,
            })
            .collect()
    };
    match ledger {
        Some(directives) => documents(directives, false),
        None => documents(&parse_result.directives, true),
    }
}

/// The accounts a bare filename in the metadata entry `node` (at source
/// offset `offset`) is matched against, as Fava's `statement_path` takes
/// them: the posting's account for posting metadata, else
/// `get_entry_accounts` of the directive holding it.
fn entry_accounts(
    node: &rustledger_parser::SyntaxNode,
    parse_result: &ParseResult,
    offset: usize,
) -> Vec<String> {
    // Posting metadata: inside the posting, or after it in the transaction.
    let posting = node
        .ancestors()
        .skip(1)
        .find(|n| n.kind() == SyntaxKind::POSTING)
        .or_else(|| {
            std::iter::successors(
                node.prev_sibling(),
                rustledger_parser::SyntaxNode::prev_sibling,
            )
            .find(|n| n.kind() == SyntaxKind::POSTING)
        });
    if let Some(posting) = posting {
        return Posting::cast(posting)
            .and_then(|p| p.account())
            .map(|a| vec![a.syntax().text().to_string()])
            .unwrap_or_default();
    }
    let Some(directive) = parse_result
        .directives
        .iter()
        .find(|d| d.span.start() <= offset && offset < d.span.end())
    else {
        return Vec::new();
    };
    match &directive.value {
        Directive::Transaction(txn) => txn.postings.iter().map(|p| p.account.to_string()).collect(),
        Directive::Pad(pad) => vec![pad.account.to_string(), pad.source_account.to_string()],
        Directive::Custom(custom) => custom
            .values
            .iter()
            .filter_map(|v| match v {
                MetaValue::Account(a) => Some(a.to_string()),
                _ => None,
            })
            .collect(),
        Directive::Open(d) => vec![d.account.to_string()],
        Directive::Close(d) => vec![d.account.to_string()],
        Directive::Balance(d) => vec![d.account.to_string()],
        Directive::Note(d) => vec![d.account.to_string()],
        Directive::Document(d) => vec![d.account.to_string()],
        Directive::Commodity(_)
        | Directive::Price(_)
        | Directive::Event(_)
        | Directive::Query(_) => Vec::new(),
    }
}

/// Create a document link for a path found in source.
/// The target is deferred to the resolve phase for lazy verification.
fn create_document_link(
    line_index: &LineIndex<'_>,
    directive_start: usize,
    path: &str,
    base_uri: &Uri,
) -> Option<DocumentLink> {
    let (start_line, _) = line_index.offset_to_position(directive_start);

    // Find the path in the directive line
    let line = line_index.line_text(start_line)?;

    // Find the quoted path
    let quote_start = line.find('"')?;
    let after_quote = &line[quote_start + 1..];
    let quote_end = after_quote.find('"')?;

    let path_in_line = &after_quote[..quote_end];
    if path_in_line != path {
        return None;
    }

    // Convert the path's byte offsets to encoding-aware `Position`s. Emitting
    // `quote_start`/`path.len()` directly (raw byte offsets) misplaces the link
    // under UTF-16 whenever the line contains multibyte characters (a Unicode
    // account name or an accented path).
    let quote_byte = quote_start + 1;
    let start = line_index.byte_in_line_to_position(start_line, quote_byte)?;
    let end = line_index.byte_in_line_to_position(start_line, quote_byte + path.len())?;

    // Store data for resolve - defer target resolution
    let data = serde_json::json!({
        "path": path,
        "base_uri": base_uri.as_str(),
        "kind": "document",
    });

    Some(DocumentLink {
        range: Range { start, end },
        target: None,  // Resolved lazily
        tooltip: None, // Resolved lazily
        data: Some(data),
    })
}

/// Parse an include line and create a document link.
/// The target is deferred to the resolve phase for lazy verification.
fn parse_include_line(
    line: &str,
    line_num: u32,
    line_index: &LineIndex<'_>,
    base_uri: &Uri,
) -> Option<DocumentLink> {
    // Match patterns like: include "path/to/file.beancount"
    let trimmed = line.trim();
    if !trimmed.starts_with("include") {
        return None;
    }

    // Find the quoted path
    let quote_start = line.find('"')?;
    let after_quote = &line[quote_start + 1..];
    let quote_end = after_quote.find('"')?;

    let path = &after_quote[..quote_end];
    // Convert byte offsets to encoding-aware `Position`s (see
    // `create_document_link`): raw byte columns misplace the link under UTF-16.
    let quote_byte = quote_start + 1;
    let start = line_index.byte_in_line_to_position(line_num, quote_byte)?;
    let end = line_index.byte_in_line_to_position(line_num, quote_byte + path.len())?;

    // Store data for resolve - defer target resolution
    let data = serde_json::json!({
        "path": path,
        "base_uri": base_uri.as_str(),
        "kind": "include",
    });

    Some(DocumentLink {
        range: Range { start, end },
        target: None,  // Resolved lazily
        tooltip: None, // Resolved lazily
        data: Some(data),
    })
}

/// Resolve a relative path to a file URI (used in tests).
#[cfg(test)]
fn resolve_path_to_uri(path: &str, base_dir: Option<&Path>) -> Option<Uri> {
    let resolved = resolve_full_path(path, base_dir)?;
    crate::path_to_uri(Path::new(&resolved))
        .map_err(|e| {
            tracing::warn!("document link: no file URI for {}: {e}", resolved.display());
        })
        .ok()
}

#[cfg(test)]
/// A `base_uri` payload value for a DIRECTORY, as `handle_document_links`
/// builds it from the open document's URI.
///
/// The resolve phase takes the URI's PARENT, so a test fixture has to name a
/// file inside the directory it means — passing the directory itself would
/// resolve one level too high. `handle_document_links` passes the ledger's own
/// URI, hence the placeholder filename.
fn dir_uri(dir: &std::path::Path) -> String {
    crate::path_to_uri(&dir.join("main.beancount"))
        .expect("test dir is absolute")
        .as_str()
        .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use lsp_types::Position;

    #[test]
    fn test_parse_include_line() {
        let line = r#"include "accounts.beancount""#;
        let base_uri = crate::path_to_uri(&crate::test_abs("home/user/ledger")).expect("uri");
        let line_index = LineIndex::new(line, PositionEncoding::Utf16);

        let link = parse_include_line(line, 0, &line_index, &base_uri);
        assert!(link.is_some());

        let link = link.unwrap();
        assert_eq!(link.range.start.character, 9); // After the opening quote
        assert_eq!(link.range.end.character, 27); // "accounts.beancount" is 18 chars

        // Target should be None (resolved lazily)
        assert!(link.target.is_none());
        // Data should contain the path info
        assert!(link.data.is_some());
    }

    #[test]
    fn test_document_link_columns_are_utf16() {
        // A multibyte account name precedes the path, and the path itself
        // contains multibyte chars. Under UTF-16, columns must count code
        // units, not bytes — otherwise the clickable span is misplaced.
        let source = "2024-01-02 document Assets:Café \"réçu.pdf\"\n";
        let result = rustledger_parser::parse(source);
        let params = DocumentLinkParams {
            text_document: lsp_types::TextDocumentIdentifier {
                uri: "file:///x/main.beancount".parse().unwrap(),
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        };
        let links =
            handle_document_links(&params, source, &result, None, PositionEncoding::Utf16).unwrap();
        let link = &links[0];
        // The opening quote sits at UTF-16 col 32 (`Café` is 4 units, not 5
        // bytes), so the path starts at col 33; `réçu.pdf` is 8 UTF-16 units →
        // end (exclusive) at col 41. Raw byte offsets would give 34/44 — the
        // pre-fix bug.
        assert_eq!(
            link.range.start.character, 33,
            "path start must be a UTF-16 column"
        );
        assert_eq!(
            link.range.end.character, 41,
            "path end must be a UTF-16 column"
        );
    }

    #[test]
    fn test_resolve_path_to_uri() {
        let base = crate::test_abs("home/user/ledger");

        let uri = resolve_path_to_uri("accounts.beancount", Some(base.as_path()));
        assert!(uri.is_some());
        assert!(uri.unwrap().as_str().contains("accounts.beancount"));
    }

    #[test]
    fn test_document_link_resolve() {
        // Create a link with data (as returned by handle_document_links)
        let link = DocumentLink {
            range: Range {
                start: Position::new(0, 9),
                end: Position::new(0, 27),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": "accounts.beancount",
                "base_uri": dir_uri(&crate::test_abs("home/user/ledger")),
                "kind": "include",
            })),
        };

        let resolved = handle_document_link_resolve(link);

        // Should now have a target
        assert!(resolved.target.is_some());
        let target = resolved.target.unwrap();
        assert!(target.as_str().contains("accounts.beancount"));

        // Should have a tooltip (file won't exist, so will show warning)
        assert!(resolved.tooltip.is_some());
        let tooltip = resolved.tooltip.unwrap();
        assert!(tooltip.contains("not found") || tooltip.contains("Open"));
    }

    #[test]
    fn test_document_link_resolve_glob_include() {
        // #1647: a glob include must not show "File not found" — the loader
        // expands it on load. With matching files present, the resolved link
        // reports the match count and stays clickable.
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("a.bean"), "").unwrap();
        std::fs::write(dir.path().join("b.bean"), "").unwrap();

        let link = DocumentLink {
            range: Range {
                start: Position::new(0, 9),
                end: Position::new(0, 20),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": "*.bean",
                "base_uri": dir_uri(dir.path()),
                "kind": "include",
            })),
        };

        let resolved = handle_document_link_resolve(link);
        let tooltip = resolved.tooltip.unwrap();
        assert!(
            !tooltip.contains("not found"),
            "glob include wrongly reported missing: {tooltip}"
        );
        assert!(tooltip.contains("matching"), "tooltip: {tooltip}");
        assert!(
            resolved.target.is_some(),
            "glob link should still be clickable"
        );
    }

    #[test]
    fn test_document_link_resolve_glob_leaves_out_hidden_files() {
        // #3518: the link counts and opens the files a load reads. `.a.bean`
        // sorts first, so it was the target.
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join(".a.bean"), "").unwrap();
        std::fs::write(dir.path().join("b.bean"), "").unwrap();

        let link = DocumentLink {
            range: Range {
                start: Position::new(0, 9),
                end: Position::new(0, 20),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": "*.bean",
                "base_uri": dir_uri(dir.path()),
                "kind": "include",
            })),
        };

        let resolved = handle_document_link_resolve(link);
        let tooltip = resolved.tooltip.unwrap();
        assert!(tooltip.contains("Open 1 included"), "tooltip: {tooltip}");
        let target = resolved.target.expect("a target");
        assert!(target.as_str().ends_with("/b.bean"), "{target:?}");
    }

    /// #3526: on Windows beancount's glob ignores case, in a wildcard part
    /// (`fnmatch` lower-cases both sides there) and in a part without one (the
    /// filesystem looks it up). The loader's own test of this cannot run on
    /// Windows in CI; this crate's tests do (`LSP (windows-latest)`).
    #[cfg(windows)]
    #[test]
    fn test_document_link_resolve_glob_ignores_case_on_windows() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir(dir.path().join("Sub")).unwrap();
        std::fs::write(dir.path().join("Sub").join("b.Bean"), "").unwrap();
        std::fs::write(dir.path().join("Sub").join(".c.bean"), "").unwrap();

        let link = DocumentLink {
            range: Range {
                start: Position::new(0, 9),
                end: Position::new(0, 20),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": "SUB/*.BEAN",
                "base_uri": dir_uri(dir.path()),
                "kind": "include",
            })),
        };

        let resolved = handle_document_link_resolve(link);
        let tooltip = resolved.tooltip.unwrap();
        assert!(tooltip.contains("Open 1 included"), "tooltip: {tooltip}");
        let target = resolved.target.expect("a target");
        assert!(target.as_str().ends_with("/b.Bean"), "{target:?}");
    }

    #[test]
    fn test_document_link_resolve_glob_no_match() {
        // A glob that matches nothing is the one case that *should* warn.
        let dir = tempfile::tempdir().unwrap();
        let link = DocumentLink {
            range: Range {
                start: Position::new(0, 9),
                end: Position::new(0, 20),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": "*.bean",
                "base_uri": dir_uri(dir.path()),
                "kind": "include",
            })),
        };
        let resolved = handle_document_link_resolve(link);
        let tooltip = resolved.tooltip.unwrap();
        assert!(tooltip.contains("No files match"), "tooltip: {tooltip}");
    }

    #[test]
    fn test_document_link_resolve_document_with_glob_char_is_literal() {
        // #1651 review: a `document` whose real filename contains a glob
        // metacharacter (legal on Linux/macOS) must be treated literally, never
        // glob-expanded — otherwise an existing document link falsely 404s.
        let dir = tempfile::tempdir().unwrap();
        let fname = "Statement[2024-01].pdf";
        std::fs::write(dir.path().join(fname), "").unwrap();

        let link = DocumentLink {
            range: Range {
                start: Position::new(0, 9),
                end: Position::new(0, 30),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": fname,
                "base_uri": dir_uri(dir.path()),
                "kind": "document",
            })),
        };
        let resolved = handle_document_link_resolve(link);
        let tooltip = resolved.tooltip.unwrap();
        // The key assertion: a literal document is NOT glob-detected, so it
        // resolves as an existing document rather than "no files match".
        assert!(
            tooltip.contains("Open document"),
            "document with [] in name must resolve literally: {tooltip}"
        );
        // And it is CLICKABLE. This used to say the bracketed path "won't
        // round-trip through a `file://` URI — a separate, pre-existing
        // encoding limitation — so we don't assert on `target`", which is why
        // the limitation survived: the one end-to-end test over the exact
        // reported symptom declined to look at the thing that was broken.
        // `url` leaves `[` and `]` literal and `fluent_uri` refuses them, so
        // `target` was `None` and the link was dead.
        let target = resolved
            .target
            .expect("a bracketed document must be clickable");
        assert!(
            target.as_str().ends_with("Statement%5B2024-01%5D.pdf"),
            "brackets must be percent-encoded: {}",
            target.as_str()
        );
        // Compared in ONE spelling, because three are in play for this file and
        // no two of them are the same string:
        //
        //   raw TempDir     macOS `/var/...`      Windows `...\RUNNER~1\...`
        //   canonicalized   macOS `/private/var/` Windows `\\?\C:\...`
        //   through the URI both prefixes dropped by `url`'s conversion
        //
        // The claim worth asserting is that the target NAMES THE FIXTURE, so
        // both sides are resolved and then compared. Asserting on any single
        // spelling passes on one platform and fails on the others, which is
        // how the raw-path version of this got through review.
        let target_path = crate::uri_to_path(&target).expect("target inverts");
        assert_eq!(
            target_path
                .canonical_for_loader_lookup()
                .expect("the target exists"),
            dir.path()
                .join(fname)
                .canonicalize()
                .expect("the fixture exists")
        );
    }

    #[test]
    fn test_document_link_resolve_invalid_glob_pattern() {
        // An unbalanced `[` is syntactically invalid — reported as such, not as a
        // misleading "no files match".
        let dir = tempfile::tempdir().unwrap();
        let link = DocumentLink {
            range: Range {
                start: Position::new(0, 9),
                end: Position::new(0, 20),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": "foo[.bean",
                "base_uri": dir_uri(dir.path()),
                "kind": "include",
            })),
        };
        let resolved = handle_document_link_resolve(link);
        let tooltip = resolved.tooltip.unwrap();
        assert!(
            tooltip.contains("Invalid include pattern"),
            "tooltip: {tooltip}"
        );
    }

    #[test]
    fn test_resolve_full_path() {
        let base = crate::test_abs("home/user/ledger");

        // Relative path: joined onto the base, with the platform's separator —
        // `Path::join`, exactly as the loader does it.
        let resolved = resolve_full_path("accounts.beancount", Some(base.as_path()));
        assert_eq!(
            resolved.as_deref(),
            Some(base.join("accounts.beancount").as_path())
        );

        // Absolute path: passed through untouched, base ignored.
        let absolute = crate::test_abs("absolute/path.beancount");
        let resolved = resolve_full_path(&absolute.to_string_lossy(), Some(base.as_path()));
        assert_eq!(resolved.as_deref(), Some(absolute.as_path()));

        // No base dir
        assert_eq!(resolve_full_path("relative.beancount", None), None);
    }
}

#[cfg(test)]
mod uri_resolution_tests {
    use super::*;
    use std::str::FromStr;

    /// A relative document resolves under a directory whose name is NOT valid
    /// UTF-8 (#1877).
    ///
    /// A Unix path is arbitrary bytes. The link payload is JSON, and a JSON
    /// string must be valid UTF-8, so the old `base_dir` path string went
    /// through `to_string_lossy` and every non-UTF-8 byte became U+FFFD — the
    /// payload named a directory that does not exist, and every relative
    /// `include`/`document` under it rendered "⚠ File not found" for a file
    /// that was right there.
    ///
    /// Carrying the ledger's URI instead is lossless: percent-encoding is
    /// ASCII, and `uri_to_path` decodes back to the original bytes.
    ///
    /// `cfg(target_os = "linux")`, not `cfg(unix)`, and not a runtime skip.
    ///
    /// The fixture cannot be CREATED on the other two CI platforms, so the bug
    /// is unreachable there rather than untested:
    ///
    /// - macOS: APFS/HFS+ enforce valid UTF-8 filenames. `create_dir_all`
    ///   fails with `EILSEQ` "Illegal byte sequence" — measured, this test
    ///   failed exactly that way on `macos-latest` before the gate.
    /// - Windows: filenames are UTF-16; the byte sequence has no spelling.
    ///
    /// A runtime "skip if creation fails" would have been the tempting fix and
    /// the wrong one — AGENTS.md's rule is that an availability-gated test
    /// which silently skips is a test that runs nowhere. A `cfg` states the
    /// platform property instead, and the Linux leg always runs it.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_relative_document_resolves_under_a_non_utf8_directory() {
        use std::os::unix::ffi::OsStrExt;

        // 0xFF is not valid UTF-8 in any position.
        let root = std::env::temp_dir().join(format!("rl-1877-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let dir = root.join(std::ffi::OsStr::from_bytes(b"led\xffger"));
        std::fs::create_dir_all(&dir).expect("create non-UTF-8 dir");
        std::fs::write(dir.join("invoice.pdf"), b"pdf").expect("write doc");

        assert!(
            std::str::from_utf8(dir.as_os_str().as_bytes()).is_err(),
            "the fixture must actually be non-UTF-8, or this proves nothing"
        );

        let link = DocumentLink {
            range: lsp_types::Range {
                start: lsp_types::Position::new(0, 9),
                end: lsp_types::Position::new(0, 30),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": "invoice.pdf",
                "base_uri": dir_uri(&dir),
                "kind": "document",
            })),
        };
        let resolved = handle_document_link_resolve(link);

        let tooltip = resolved.tooltip.clone().unwrap_or_default();
        assert!(
            tooltip.starts_with("Open document"),
            "the file exists, so the tooltip must say so — got {tooltip:?}"
        );
        let target = resolved
            .target
            .expect("an existing document must be clickable");
        let target_path = crate::uri_to_path(&target).expect("target inverts");
        assert_eq!(
            target_path
                .canonical_for_loader_lookup()
                .expect("target exists"),
            dir.join("invoice.pdf")
                .canonicalize()
                .expect("fixture exists"),
            "the target must name the real file, not a U+FFFD-mangled path"
        );

        let _ = std::fs::remove_dir_all(&root);
    }

    /// The #3545 layout: `a/link -> ../b/c`, with an `x.beancount` in both
    /// `a/` and `b/`. The loader (and beancount 3.2.3) collapse `..` by text
    /// and read `a/x.beancount`; the OS, following `a/link` first, would land
    /// on `b/x.beancount`.
    #[cfg(unix)]
    fn symlinked_include_layout() -> tempfile::TempDir {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root = tmp.path();
        std::fs::create_dir_all(root.join("a")).expect("mkdir");
        std::fs::create_dir_all(root.join("b/c")).expect("mkdir");
        std::os::unix::fs::symlink("../b/c", root.join("a/link")).expect("symlink");
        std::fs::write(
            root.join("a/x.beancount"),
            "2020-01-01 open Assets:LoaderLexical\n",
        )
        .expect("write");
        std::fs::write(
            root.join("b/x.beancount"),
            "2020-01-01 open Assets:OsResolved\n",
        )
        .expect("write");
        tmp
    }

    /// The include link's target for `include "<path>"` in `root/main.beancount`.
    #[cfg(unix)]
    fn include_link_target(root: &Path, path: &str) -> (PathBuf, String) {
        let link = DocumentLink {
            range: lsp_types::Range {
                start: lsp_types::Position::new(0, 9),
                end: lsp_types::Position::new(0, 30),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": path,
                "base_uri": dir_uri(root),
                "kind": "include",
            })),
        };
        let resolved = handle_document_link_resolve(link);
        let tooltip = resolved.tooltip.clone().unwrap_or_default();
        let target = resolved
            .target
            .expect("an existing include must be clickable");
        let target = crate::uri_to_path(&target)
            .expect("target inverts")
            .into_path_buf();
        (target, tooltip)
    }

    /// The file the loader reads for `include "<path>"` in
    /// `root/main.beancount`, as its source map spells it.
    #[cfg(unix)]
    fn loader_included_file(root: &Path, path: &str) -> PathBuf {
        let main = root.join("main.beancount");
        std::fs::write(&main, format!("include \"{path}\"\n")).expect("write");
        let loaded = rustledger_loader::Loader::new().load(&main).expect("load");
        let canonical_main = main.canonicalize().expect("canon");
        let files: Vec<PathBuf> = loaded
            .source_map
            .files()
            .iter()
            .map(|f| f.path.clone())
            .filter(|p| *p != canonical_main)
            .collect();
        assert_eq!(
            files.len(),
            1,
            "the loader reads one included file: {files:?}"
        );
        files[0].clone()
    }

    /// #3545: a literal `include` whose `..` follows a symlinked directory
    /// links to the file the loader reads, `..` collapsed by text first, not
    /// to the one the OS reaches by following the link.
    ///
    /// `cfg(unix)`: creating a symlink on Windows needs elevation or developer
    /// mode, so the fixture cannot be built there.
    #[cfg(unix)]
    #[test]
    fn test_document_link_resolve_include_dot_dot_after_symlink_is_the_loaders_file() {
        let tmp = symlinked_include_layout();
        let root = tmp.path();
        let (target, tooltip) = include_link_target(root, "a/link/../x.beancount");
        assert!(
            tooltip.starts_with("Open included file"),
            "the loader reads this file, so the tooltip must say so: {tooltip}"
        );
        assert_eq!(
            target,
            loader_included_file(root, "a/link/../x.beancount"),
            "the link must name the file the loader reads"
        );
        assert_eq!(
            target,
            root.join("a/x.beancount").canonicalize().expect("canon"),
            "beancount 3.2.3 reads a/x.beancount too"
        );
    }

    /// #3545, glob form: the pattern is expanded as the loader expands it, and
    /// its first match spelled as the loader opens it, so a `..` after a
    /// symlinked directory names the loader's file here too.
    #[cfg(unix)]
    #[test]
    fn test_document_link_resolve_glob_include_dot_dot_after_symlink_is_the_loaders_file() {
        let tmp = symlinked_include_layout();
        let root = tmp.path();
        let (target, tooltip) = include_link_target(root, "a/link/../x*.beancount");
        assert!(
            tooltip.starts_with("Open 1 included file(s)"),
            "one file matches: {tooltip}"
        );
        assert_eq!(
            target,
            loader_included_file(root, "a/link/../x*.beancount"),
            "the link must name the file the loader reads"
        );
    }

    /// The #3566 layout: `a/link -> ../b/c`, `b/xb.beancount` present and
    /// `a/xb.beancount` absent, so `a/link/../x*.beancount` matches through
    /// the OS (`b/`) a file the loader then opens as the missing
    /// `a/xb.beancount`. With `both`, `xa.beancount` exists in `a/` and `b/`,
    /// so a second match is there where the loader opens it.
    #[cfg(unix)]
    fn glob_match_missing_layout(both: bool) -> tempfile::TempDir {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root = tmp.path();
        std::fs::create_dir_all(root.join("a")).expect("mkdir");
        std::fs::create_dir_all(root.join("b/c")).expect("mkdir");
        std::os::unix::fs::symlink("../b/c", root.join("a/link")).expect("symlink");
        std::fs::write(root.join("b/xb.beancount"), "2020-01-01 open Assets:B\n").expect("write");
        if both {
            for dir in ["a", "b"] {
                std::fs::write(
                    root.join(dir).join("xa.beancount"),
                    "2020-01-01 open Assets:A\n",
                )
                .expect("write");
            }
        }
        tmp
    }

    /// The paths the loader reports missing (E0001) for `include "<path>"`
    /// in `root/main.beancount`.
    #[cfg(unix)]
    fn loader_missing_files(root: &Path, path: &str) -> Vec<PathBuf> {
        let main = root.join("main.beancount");
        std::fs::write(&main, format!("include \"{path}\"\n")).expect("write");
        let loaded = rustledger_loader::Loader::new().load(&main).expect("load");
        loaded
            .errors
            .iter()
            .filter_map(|e| match e {
                rustledger_loader::LoadError::Io { path, .. } => Some(path.clone()),
                _ => None,
            })
            .collect()
    }

    /// #3566: a glob match that does not exist where the loader opens it is
    /// not counted. Its only match is missing, so the tooltip says
    /// "File not found", as for a missing literal include, and the target is
    /// the file the loader (and beancount 3.2.3) report missing.
    #[cfg(unix)]
    #[test]
    fn test_document_link_resolve_glob_include_match_missing_where_loader_opens_it() {
        let tmp = glob_match_missing_layout(false);
        let root = tmp.path();
        let pattern = "a/link/../x*.beancount";
        let (target, tooltip) = include_link_target(root, pattern);
        assert_eq!(tooltip, format!("⚠ File not found: {pattern}"));
        let missing = loader_missing_files(root, pattern);
        assert_eq!(missing.len(), 1, "the loader reports one missing file");
        assert_eq!(
            target, missing[0],
            "the link names the loader's missing file"
        );
        assert_eq!(
            target,
            DiskFileSystem.normalize_lexical(&root.join("a/xb.beancount"))
        );
    }

    /// #3566, mixed: one match exists where the loader opens it, one does
    /// not. Only the existing one is counted and targeted; the missing one is
    /// named in the tooltip.
    #[cfg(unix)]
    #[test]
    fn test_document_link_resolve_glob_include_counts_only_matches_that_exist() {
        let tmp = glob_match_missing_layout(true);
        let root = tmp.path();
        let pattern = "a/link/../x*.beancount";
        let (target, tooltip) = include_link_target(root, pattern);
        assert_eq!(
            tooltip,
            format!("Open 1 included file(s) matching: {pattern} (⚠ 1 matched file(s) not found)")
        );
        assert_eq!(
            target,
            root.join("a/xa.beancount").canonicalize().expect("canon")
        );
        assert_eq!(loader_missing_files(root, pattern).len(), 1);
    }

    /// A `..` that crosses a symlink collapses textually, as beancount and
    /// the loader collapse it (#3519), so the link names the file
    /// `rledger check` looks for.
    ///
    /// The OS applies `..` AFTER following the link and lands elsewhere:
    /// both files exist here, and the link must take the loader's. Target and
    /// tooltip must still agree (#1869): the tooltip says "Open document"
    /// and the target names a file that exists.
    ///
    /// `cfg(unix)`: creating a symlink on Windows needs elevation or developer
    /// mode, so the fixture cannot be built there.
    #[cfg(unix)]
    #[test]
    fn a_dot_dot_across_a_symlink_collapses_as_the_loader_does() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root = tmp.path();
        std::fs::create_dir_all(root.join("real/ledger")).expect("mkdir");
        std::fs::create_dir_all(root.join("real/attachments")).expect("mkdir");
        std::fs::create_dir_all(root.join("attachments")).expect("mkdir");
        // Where the OS lands, and where beancount and the loader look.
        std::fs::write(root.join("real/attachments/jan.pdf"), b"os").expect("write");
        std::fs::write(root.join("attachments/jan.pdf"), b"loader").expect("write");
        let view = root.join("view");
        std::os::unix::fs::symlink(root.join("real/ledger"), &view).expect("symlink");

        let link = DocumentLink {
            range: lsp_types::Range {
                start: lsp_types::Position::new(0, 9),
                end: lsp_types::Position::new(0, 30),
            },
            target: None,
            tooltip: None,
            data: Some(serde_json::json!({
                "path": "../attachments/jan.pdf",
                "base_uri": dir_uri(&view),
                "kind": "document",
            })),
        };
        let resolved = handle_document_link_resolve(link);

        let tooltip = resolved.tooltip.clone().unwrap_or_default();
        assert!(
            tooltip.starts_with("Open document"),
            "the loader finds this file, so the tooltip must say so: {tooltip}"
        );
        let target = resolved
            .target
            .expect("a resolvable document must be clickable");
        let target_path = crate::uri_to_path(&target).expect("target inverts");
        assert_eq!(
            target_path.as_path(),
            root.join("attachments/jan.pdf")
                .canonicalize()
                .expect("canon"),
            "it must be the file the loader resolves to"
        );
    }

    /// A relative `document` path must resolve under a directory whose URI is
    /// percent-encoded (issue #1866).
    ///
    /// The directory has a SPACE in it deliberately. The report came from
    /// Windows, where `file:///C:/…` leaves both a leading slash and a `%3A`
    /// drive colon, so no relative document path ever resolved. But the cause is
    /// the URI decoding, not the platform: any encoded character breaks it, and
    /// a space reproduces the same failure on Linux and macOS. Testing the
    /// portable trigger means this runs everywhere, rather than on the one OS CI
    /// might not have.
    #[test]

    fn a_relative_document_resolves_under_a_percent_encoded_directory() {
        // Unique per process: a fixed name collides when two `cargo test`
        // processes run at once, or when a previous failed run left the
        // directory behind.
        let dir = std::env::temp_dir().join(format!("rledger lsp 1866 {}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create fixture dir");
        std::fs::write(dir.join("neighbor.txt"), b"invoice").expect("write doc");
        let ledger = dir.join("main.beancount");
        let source = "2020-01-01 open Expenses:Probe\n\
                      2026-07-27 document Expenses:Probe \"neighbor.txt\"\n";
        std::fs::write(&ledger, source).expect("write ledger");

        // The URI an editor actually sends. Built through `url` rather than by
        // hand: an editor percent-encodes the space AND, on Windows, produces
        // the three-slash drive form, which `format!("file://{}", ..)` does not.
        // This is the client's job, not `proto`'s, so it is spelled out here
        // rather than borrowed from `path_to_uri` — a test that builds its
        // input with the code under test asserts only self-consistency.
        let uri_str = url::Url::from_file_path(&ledger)
            .expect("fixture path is absolute")
            .to_string();
        assert!(
            uri_str.contains("%20"),
            "the fixture must exercise encoding"
        );
        let uri = Uri::from_str(&uri_str).expect("uri");

        let parse = rustledger_parser::parse(source);
        let params = DocumentLinkParams {
            text_document: lsp_types::TextDocumentIdentifier { uri },
            work_done_progress_params: lsp_types::WorkDoneProgressParams::default(),
            partial_result_params: lsp_types::PartialResultParams::default(),
        };
        let links = handle_document_links(&params, source, &parse, None, PositionEncoding::Utf16)
            .expect("a document link");
        assert_eq!(links.len(), 1, "{links:?}");

        let resolved = handle_document_link_resolve(links.into_iter().next().unwrap());
        let tooltip = resolved.tooltip.unwrap_or_default();
        assert!(
            tooltip.starts_with("Open document:"),
            "the file exists, so the link must be openable, got {tooltip:?}"
        );
        // ...and the target must be a URI the editor can actually open, which
        // means the space is encoded rather than embedded raw.
        let target = resolved.target.expect("a target").as_str().to_string();
        assert!(target.contains("%20"), "target not encoded: {target}");
        assert!(!target.contains(' '), "raw space in a URI: {target}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// `document:` metadata links (#3483), each rule of `statement_path`.
    mod document_metadata {
        use super::*;

        /// One link the file at `dir/main.beancount` holding `source` gets,
        /// resolved: the text it covers, where it points, and its tooltip.
        #[derive(Debug, PartialEq)]
        struct Resolved {
            text: String,
            target: Option<PathBuf>,
            tooltip: String,
        }

        /// The `document:` metadata links of `source` (the `document`
        /// directive links left out), resolved, with `ledger` loaded.
        fn meta_links(
            dir: &Path,
            source: &str,
            ledger: Option<&[Spanned<Directive>]>,
        ) -> Vec<Resolved> {
            let parse = rustledger_parser::parse(source);
            let params = DocumentLinkParams {
                text_document: lsp_types::TextDocumentIdentifier {
                    uri: crate::path_to_uri(&dir.join("main.beancount")).unwrap(),
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            };
            let line_index = LineIndex::new(source, PositionEncoding::Utf16);
            handle_document_links(&params, source, &parse, ledger, PositionEncoding::Utf16)
                .unwrap_or_default()
                .into_iter()
                .filter_map(|link| {
                    let line = line_index.line_text(link.range.start.line)?;
                    // A `document` directive's own link is not metadata.
                    if line.contains(" document ") {
                        return None;
                    }
                    let start = line_index
                        .position_to_offset(link.range.start.line, link.range.start.character)?;
                    let end = line_index
                        .position_to_offset(link.range.end.line, link.range.end.character)?;
                    let text = source[start..end].to_string();
                    let resolved = handle_document_link_resolve(link);
                    Some(Resolved {
                        text,
                        // Canonical when the file exists, to compare with
                        // `canonical` (a `\\?\` path on Windows).
                        target: resolved.target.map(|u| {
                            let p = crate::uri_to_path(&u).unwrap().into_path_buf();
                            p.canonicalize().unwrap_or(p)
                        }),
                        tooltip: resolved.tooltip.unwrap_or_default(),
                    })
                })
                .collect()
        }

        /// `path` as the contents of a beancount string: a backslash (a
        /// Windows separator) escaped.
        fn quoted(path: &Path) -> String {
            path.display().to_string().replace('\\', "\\\\")
        }

        /// A temporary ledger directory holding `files` (empty PDFs).
        fn ledger_dir(files: &[&str]) -> tempfile::TempDir {
            let dir = tempfile::tempdir().unwrap();
            for file in files {
                let path = dir.path().join(file);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, "%PDF").unwrap();
            }
            dir
        }

        fn canonical(path: &Path) -> Option<PathBuf> {
            Some(path.canonicalize().unwrap())
        }

        /// Rule 1: a path relative to the file links to that file, on a
        /// transaction and on a posting; the link covers the string's
        /// contents.
        #[test]
        fn test_metadata_links_a_relative_path_on_a_transaction_and_a_posting() {
            let dir = ledger_dir(&["docs/inv.pdf", "docs/receipt.pdf"]);
            let source = "2026-11-04 * \"Acme\" \"October services\"\n  \
                          document: \"docs/inv.pdf\"\n  \
                          Assets:Receivable   1000.00 USD\n    \
                          document-receipt: \"docs/receipt.pdf\"\n  \
                          Income:Sales\n";
            assert_eq!(
                meta_links(dir.path(), source, None),
                [
                    Resolved {
                        text: "docs/inv.pdf".into(),
                        target: canonical(&dir.path().join("docs/inv.pdf")),
                        tooltip: "Open document: docs/inv.pdf".into(),
                    },
                    Resolved {
                        text: "docs/receipt.pdf".into(),
                        target: canonical(&dir.path().join("docs/receipt.pdf")),
                        tooltip: "Open document: docs/receipt.pdf".into(),
                    },
                ]
            );
        }

        /// Rule 1 for an absolute path, and on a directive other than a
        /// transaction (Fava renders every entry's metadata). A path that is
        /// not there is still linked, with the directive links' tooltip.
        #[test]
        fn test_metadata_links_an_absolute_path_and_a_missing_one() {
            let dir = ledger_dir(&["docs/a.pdf"]);
            let abs = dir.path().join("docs/a.pdf");
            let source = format!(
                "2026-01-01 open Assets:Cash\n  document: \"{}\"\n\
                 2026-01-02 note Assets:Cash \"n\"\n  document: \"docs/gone.pdf\"\n",
                quoted(&abs)
            );
            assert_eq!(
                meta_links(dir.path(), &source, None),
                [
                    Resolved {
                        text: quoted(&abs),
                        target: canonical(&abs),
                        tooltip: format!("Open document: {}", abs.display()),
                    },
                    Resolved {
                        text: "docs/gone.pdf".into(),
                        target: Some(dir.path().join("docs/gone.pdf")),
                        tooltip: "⚠ File not found: docs/gone.pdf".into(),
                    },
                ]
            );
        }

        /// Only a key starting with `document` whose value is a string.
        #[test]
        fn test_metadata_links_only_document_keys_with_string_values() {
            let dir = ledger_dir(&["docs/a.pdf"]);
            let source = "2026-11-04 * \"x\"\n  \
                          invoice: \"docs/a.pdf\"\n  \
                          mydocument: \"docs/a.pdf\"\n  \
                          document-n: 12\n  \
                          document2: \"docs/a.pdf\"\n  \
                          Assets:Cash   1 USD\n  \
                          Income:Sales\n";
            let links = meta_links(dir.path(), source, None);
            assert_eq!(links.len(), 1, "{links:?}");
            assert_eq!(links[0].text, "docs/a.pdf");
        }

        /// Rule 2: a bare filename links to the ledger's `document` entry
        /// with that filename on one of the transaction's posting accounts,
        /// wherever that file is (here a `documents/` tree beside the
        /// ledger, as `option "documents"` discovers it).
        #[test]
        fn test_metadata_links_a_bare_filename_to_the_ledger_document() {
            let dir = ledger_dir(&["documents/Assets/Receivable/2026-11-04 - Invoice - Acme.pdf"]);
            let file = dir
                .path()
                .join("documents/Assets/Receivable/2026-11-04 - Invoice - Acme.pdf");
            let ledger = rustledger_parser::parse(&format!(
                "2026-11-04 document Assets:Receivable \"{}\"\n",
                quoted(&file)
            ))
            .directives;
            let source = "2026-11-04 * \"Acme\" \"October services\"\n  \
                          document: \"2026-11-04 - Invoice - Acme.pdf\"\n  \
                          Assets:Receivable   1000.00 USD\n  \
                          Income:Sales\n";
            assert_eq!(
                meta_links(dir.path(), source, Some(&ledger)),
                [Resolved {
                    text: "2026-11-04 - Invoice - Acme.pdf".into(),
                    target: canonical(&file),
                    tooltip: "Open document: 2026-11-04 - Invoice - Acme.pdf".into(),
                }]
            );
        }

        /// Several matches: the first in ledger order, and the tooltip says
        /// how many.
        #[test]
        fn test_metadata_bare_filename_with_several_matches_takes_the_first() {
            let dir = ledger_dir(&["a/r.pdf", "b/r.pdf"]);
            let ledger = rustledger_parser::parse(&format!(
                "2026-01-01 document Assets:Cash \"{}\"\n\
                 2026-01-02 document Expenses:Food \"{}\"\n",
                quoted(&dir.path().join("a/r.pdf")),
                quoted(&dir.path().join("b/r.pdf"))
            ))
            .directives;
            let source = "2026-11-04 * \"x\"\n  \
                          document: \"r.pdf\"\n  \
                          Assets:Cash   -1 USD\n  \
                          Expenses:Food\n";
            assert_eq!(
                meta_links(dir.path(), source, Some(&ledger)),
                [Resolved {
                    text: "r.pdf".into(),
                    target: canonical(&dir.path().join("a/r.pdf")),
                    tooltip: "Open document: r.pdf (the first of 2 matching documents)".into(),
                }]
            );
        }

        /// No match: a document on another account is not one, and the link
        /// falls back to rule 1, the file beside the ledger, which is not
        /// there: "File not found", as for a `document` directive.
        #[test]
        fn test_metadata_bare_filename_with_no_match_is_not_found() {
            let dir = ledger_dir(&["a/r.pdf"]);
            let ledger = rustledger_parser::parse(&format!(
                "2026-01-01 document Liabilities:Card \"{}\"\n",
                quoted(&dir.path().join("a/r.pdf"))
            ))
            .directives;
            let source = "2026-11-04 * \"x\"\n  \
                          document: \"r.pdf\"\n  \
                          Assets:Cash   -1 USD\n  \
                          Expenses:Food\n";
            assert_eq!(
                meta_links(dir.path(), source, Some(&ledger)),
                [Resolved {
                    text: "r.pdf".into(),
                    target: Some(dir.path().join("r.pdf")),
                    tooltip: "⚠ File not found: r.pdf".into(),
                }]
            );
        }

        /// Fava's other match: a `document` entry whose path IS the value
        /// resolved next to the file matches whatever its account.
        #[test]
        fn test_metadata_bare_filename_matches_a_document_at_its_full_path() {
            let dir = ledger_dir(&["r.pdf"]);
            let ledger = rustledger_parser::parse(&format!(
                "2026-01-01 document Liabilities:Card \"{}\"\n",
                quoted(&dir.path().join("r.pdf"))
            ))
            .directives;
            let source = "2026-11-04 * \"x\"\n  \
                          document: \"r.pdf\"\n  \
                          Assets:Cash   -1 USD\n  \
                          Expenses:Food\n";
            let links = meta_links(dir.path(), source, Some(&ledger));
            assert_eq!(links.len(), 1, "{links:?}");
            assert_eq!(links[0].target, canonical(&dir.path().join("r.pdf")));
            assert_eq!(links[0].tooltip, "Open document: r.pdf");
        }

        /// Posting metadata matches the posting's own account only, as
        /// Fava's `accounts = {posting.account}`; directive metadata on an
        /// `open` matches the opened account.
        #[test]
        fn test_metadata_bare_filename_on_a_posting_uses_its_account() {
            let dir = ledger_dir(&["a/r.pdf"]);
            let file = dir.path().join("a/r.pdf");
            let ledger = rustledger_parser::parse(&format!(
                "2026-01-01 document Assets:Cash \"{}\"\n",
                quoted(&file)
            ))
            .directives;
            let source = "2026-01-01 open Assets:Cash\n  document: \"r.pdf\"\n\
                          2026-11-04 * \"x\"\n  \
                          Expenses:Food   1 USD\n    \
                          document: \"r.pdf\"\n  \
                          Assets:Cash\n    \
                          document: \"r.pdf\"\n";
            let targets: Vec<_> = meta_links(dir.path(), source, Some(&ledger))
                .into_iter()
                .map(|l| l.target)
                .collect();
            assert_eq!(
                targets,
                [
                    canonical(&file),
                    Some(dir.path().join("r.pdf")),
                    canonical(&file),
                ]
            );
        }

        /// Without a loaded ledger, the lookup uses the file's own
        /// `document` directives, resolved next to the file.
        #[test]
        fn test_metadata_bare_filename_without_a_ledger_uses_the_file() {
            let dir = ledger_dir(&["docs/2026/r.pdf"]);
            let source = "2026-01-01 document Assets:Cash \"docs/2026/r.pdf\"\n\
                          2026-11-04 * \"x\"\n  \
                          document: \"r.pdf\"\n  \
                          Assets:Cash   -1 USD\n  \
                          Expenses:Food\n";
            let links = meta_links(dir.path(), source, None);
            assert_eq!(links.len(), 1, "{links:?}");
            assert_eq!(
                links[0].target,
                canonical(&dir.path().join("docs/2026/r.pdf"))
            );
        }

        /// The link covers the string's contents exactly in UTF-16 columns,
        /// after a BOM (which the CST's offsets leave out) and multibyte
        /// characters, and an escape (an unknown one, `\1`, drops its
        /// backslash, as in beancount; a quote is no Windows filename) is
        /// decoded in the path.
        #[test]
        fn test_metadata_link_range_after_a_bom_and_multibyte_text() {
            let dir = ledger_dir(&["réçu-1.pdf"]);
            let source = "\u{feff}2026-11-04 * \"Café\"\n  \
                          document: \"réçu-\\1.pdf\"\n  \
                          Assets:Cash   -1 USD\n  \
                          Expenses:Food\n";
            assert_eq!(
                meta_links(dir.path(), source, None),
                [Resolved {
                    text: "réçu-\\1.pdf".into(),
                    target: canonical(&dir.path().join("réçu-1.pdf")),
                    tooltip: "Open document: réçu-1.pdf".into(),
                }]
            );
        }

        #[test]
        fn test_is_bare_filename() {
            assert!(is_bare_filename("2026-11-04 - Invoice.pdf"));
            assert!(!is_bare_filename("./r.pdf"));
            assert!(!is_bare_filename("a/r.pdf"));
            assert!(!is_bare_filename(""));
        }
    }
}
