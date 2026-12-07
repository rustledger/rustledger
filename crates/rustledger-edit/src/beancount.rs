//! The beancount grammar: edits over the parser's lossless syntax tree.
//!
//! Every position comes from the CST `rustledger_parser::parse_structured`
//! builds, whose Directive-Terminator Rule decides what text an entry owns:
//! its content, its same-line comment, its body lines and its terminating
//! newline, but not the comments and blank lines above it. New text is
//! rendered by the canonical renderer the formatter and `rledger add` use
//! (`rustledger_parser::format::canonicalize_directives`,
//! `rustledger_core::format`), and the result is certified with the
//! formatter's own meaning check (`rustledger_parser::format::same_directive`).
//!
//! The addressable entries are the dated directives (the ones a parse returns
//! as `Directive`s). `option`, `include`, `plugin` and the push/pop
//! directives are text the edit leaves alone.

use rustledger_core::format::{FormatConfig, format_amount_with, format_meta_value};
use rustledger_core::{Amount, Directive, IncompleteAmount, MetaMap, MetaValue};
use rustledger_parser::cst::ast::{AstNode, AstToken, Directive as Node, MetaEntry, Transaction};
use rustledger_parser::format::{canonicalize_directives, same_directive};
use rustledger_parser::{NodeOrToken, SyntaxKind, SyntaxNode, SyntaxToken};

use crate::text::{line_ending, line_start};
use crate::{Document, Edit, EditError, EntrySpan, Grammar, Side, TextEdit};

/// An edit of a beancount file.
pub type BeancountEdit = Edit<Directive, MetaValue, Amount>;

/// The beancount grammar.
#[derive(Debug, Clone, Default)]
pub struct Beancount {
    /// How inserted and replaced entries, metadata values and amounts are
    /// rendered. The default is the formatter's canonical form.
    pub format: FormatConfig,
}

/// A parsed beancount file.
#[derive(Debug)]
pub struct BeancountDocument {
    source: String,
    entries: Vec<EntrySpan>,
    /// Each entry's syntax node, parallel to `entries`.
    nodes: Vec<SyntaxNode>,
    /// Each entry's meaning, parallel to `entries`.
    directives: Vec<Directive>,
}

impl BeancountDocument {
    /// The entries' meanings, parallel to [`Document::entries`].
    #[must_use]
    pub fn directives(&self) -> &[Directive] {
        &self.directives
    }
}

impl Document for BeancountDocument {
    fn source(&self) -> &str {
        &self.source
    }

    fn entries(&self) -> &[EntrySpan] {
        &self.entries
    }
}

/// Whether a directive node is a dated entry (not an option, include, plugin
/// or push/pop).
const fn is_entry(node: &Node) -> bool {
    !matches!(
        node,
        Node::Option(_)
            | Node::Include(_)
            | Node::Plugin(_)
            | Node::Pushtag(_)
            | Node::Poptag(_)
            | Node::Pushmeta(_)
            | Node::Popmeta(_)
    )
}

/// The first token of `node` that is not trivia: where its content starts,
/// after the comments and blank lines it owns above it.
fn first_content_token(node: &SyntaxNode) -> Option<SyntaxToken> {
    node.descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .find(|t| !t.kind().is_trivia())
}

fn offset(at: rustledger_parser::TextSize) -> usize {
    u32::from(at) as usize
}

impl Grammar for Beancount {
    type Document = BeancountDocument;
    type Entry = Directive;
    type MetaValue = MetaValue;
    type Amount = Amount;

    fn parse(&self, source: &str) -> Result<BeancountDocument, EditError> {
        let parsed = rustledger_parser::parse(source);
        if let Some(first) = parsed.errors.first() {
            return Err(EditError::ParseErrors {
                count: parsed.errors.len(),
                first: first.to_string(),
            });
        }
        let root = rustledger_parser::parse_structured(source);
        let mut entries = Vec::new();
        let mut nodes = Vec::new();
        for node in root.children().filter_map(Node::cast).filter(is_entry) {
            let syntax = node.syntax().clone();
            let Some(first) = first_content_token(&syntax) else {
                continue;
            };
            let start = offset(first.text_range().start());
            let end = offset(syntax.text_range().end());
            entries.push(EntrySpan { span: start..end });
            nodes.push(syntax);
        }
        // The tree and the parse must agree entry for entry; a file where
        // they do not is not one this can edit safely.
        let agree = parsed.directives.len() == entries.len()
            && parsed
                .directives
                .iter()
                .zip(&entries)
                .all(|(d, e)| d.span.start() == e.span.start);
        if !agree {
            return Err(EditError::NotApplicable(
                "the file's entries could not be matched to its syntax tree".into(),
            ));
        }
        let directives = parsed.directives.into_iter().map(|d| d.value).collect();
        Ok(BeancountDocument {
            source: source.to_owned(),
            entries,
            nodes,
            directives,
        })
    }

    fn plan(
        &self,
        doc: &BeancountDocument,
        target: Option<usize>,
        edit: &BeancountEdit,
    ) -> Result<TextEdit, EditError> {
        let source = doc.source.as_str();
        let Some(t) = target else {
            // `apply` only passes no target for an insert at the end.
            let Edit::Insert { entry, .. } = edit else {
                return Err(EditError::NotApplicable(
                    "this edit needs a target entry".into(),
                ));
            };
            let eol = line_ending(source);
            return Ok(insert_at_end(
                source,
                source.len(),
                &self.render(entry, eol)?,
                eol,
            ));
        };
        let span = doc.entries[t].span.clone();
        let node = &doc.nodes[t];
        let eol = entry_eol(node).unwrap_or_else(|| line_ending(source));
        match edit {
            Edit::Insert { entry, side } => {
                let text = self.render(entry, eol)?;
                Ok(match side {
                    Side::After => insert_at_end(source, span.end, &text, eol),
                    Side::Before => {
                        let at = above_attached_comments(source, node, span.start);
                        // At the top of the file (after a BOM, if any), or
                        // below a blank line, no blank line is added above.
                        let at_top = source[..at].trim_start_matches('\u{feff}').is_empty();
                        let blank_above = source[..at].ends_with(&format!("{eol}{eol}"));
                        let mut insert = String::new();
                        if !(at_top || blank_above) {
                            insert.push_str(eol);
                        }
                        insert.push_str(&text);
                        insert.push_str(eol);
                        TextEdit::insert(at, insert)
                    }
                })
            }
            Edit::Replace { entry } => {
                // A replacement is rendered from a value, which holds no
                // comments: refuse rather than drop the entry's own.
                let lines = comment_lines(source, node, span.start);
                if !lines.is_empty() {
                    return Err(EditError::InnerComments { lines });
                }
                let mut text = self.render(entry, eol)?;
                if !source[..span.end].ends_with('\n') {
                    // The entry ended the file without a line break; so
                    // does its replacement.
                    text.truncate(text.len() - eol.len());
                }
                Ok(TextEdit::replace(span, text))
            }
            Edit::Delete => Ok(TextEdit::delete(span)),
            Edit::SetMeta { key, value } => {
                check_key(key)?;
                let rendered = format_meta_value(value, &self.format);
                if let Some(meta) = find_meta(node, key) {
                    let (value_range, key_end) = meta_value_range(&meta);
                    return Ok(match value_range {
                        Some(r) => TextEdit::replace(r, rendered),
                        None => TextEdit::insert(key_end, format!(" {rendered}")),
                    });
                }
                let at = new_meta_at(node);
                let line = format!("{}{key}: {rendered}", meta_indent(node));
                Ok(if source[..at].ends_with('\n') {
                    TextEdit::insert(at, format!("{line}{eol}"))
                } else {
                    TextEdit::insert(at, format!("{eol}{line}"))
                })
            }
            Edit::RemoveMeta { key } => {
                let meta =
                    find_meta(node, key).ok_or_else(|| EditError::KeyNotFound(key.clone()))?;
                let key_start = meta
                    .key()
                    .map_or(span.start, |k| offset(k.syntax().text_range().start()));
                let mut start = line_start(source, key_start);
                let end = offset(meta.syntax().text_range().end());
                if !source[..end].ends_with('\n') {
                    // The last line of the file, without a line break: take
                    // the break before it instead, so no blank line is left.
                    start -= if source[..start].ends_with("\r\n") {
                        2
                    } else {
                        1
                    };
                }
                Ok(TextEdit::delete(start..end))
            }
            Edit::SetPostingAmount { posting, amount } => {
                let txn = Transaction::cast(node.clone()).ok_or_else(|| {
                    EditError::NotApplicable("only a transaction has postings".into())
                })?;
                let p = txn.postings().nth(*posting).ok_or_else(|| {
                    EditError::NotApplicable(format!("the transaction has no posting {posting}"))
                })?;
                let rendered = format_amount_with(amount, &self.format);
                if let Some(a) = p.amount() {
                    let r = content_range(a.syntax()).ok_or_else(|| {
                        EditError::NotApplicable("the posting's amount is empty".into())
                    })?;
                    Ok(TextEdit::replace(r, rendered))
                } else {
                    let account = p.account().ok_or_else(|| {
                        EditError::NotApplicable("the posting has no account".into())
                    })?;
                    let at = offset(account.syntax().text_range().end());
                    Ok(TextEdit::insert(at, format!("  {rendered}")))
                }
            }
        }
    }

    fn certify(
        &self,
        doc: &BeancountDocument,
        target: Option<usize>,
        edit: &BeancountEdit,
        edited: &str,
    ) -> Result<(), EditError> {
        let mut expected = doc.directives.clone();
        let len = expected.len();
        match (edit, target) {
            (Edit::Insert { entry, .. }, None) => expected.push(entry.clone()),
            (Edit::Insert { entry, side }, Some(t)) => {
                let at = if *side == Side::After { t + 1 } else { t };
                expected.insert(at.min(len), entry.clone());
            }
            (_, None) => return Err(EditError::NotApplicable("no target entry".into())),
            (Edit::Replace { entry }, Some(t)) => expected[t] = entry.clone(),
            (Edit::Delete, Some(t)) => {
                expected.remove(t);
            }
            (Edit::SetMeta { key, value }, Some(t)) => {
                meta_mut(&mut expected[t]).insert(key.as_str(), value.clone());
            }
            (Edit::RemoveMeta { key }, Some(t)) => {
                meta_mut(&mut expected[t]).remove(key);
            }
            (Edit::SetPostingAmount { posting, amount }, Some(t)) => {
                if let Directive::Transaction(txn) = &mut expected[t]
                    && let Some(p) = txn.postings.get_mut(*posting)
                {
                    p.units = Some(IncompleteAmount::Complete(amount.clone()));
                }
            }
        }
        let parsed = rustledger_parser::parse(edited);
        if let Some(first) = parsed.errors.first() {
            return Err(EditError::NotCertified(format!(
                "the edited file does not parse: {first}"
            )));
        }
        if parsed.directives.len() != expected.len() {
            return Err(EditError::NotCertified(format!(
                "the edited file has {} entries, expected {}",
                parsed.directives.len(),
                expected.len()
            )));
        }
        for (i, (got, want)) in parsed.directives.iter().zip(&expected).enumerate() {
            if !same_directive(&got.value, want) {
                return Err(EditError::NotCertified(format!(
                    "entry {} (line {}) would read back as {:?}, not {:?}; \
                     a pushtag/pushmeta around it, or a value that does not \
                     round-trip, can cause this",
                    i + 1,
                    edited[..got.span.start().min(edited.len())]
                        .matches('\n')
                        .count()
                        + 1,
                    got.value,
                    want
                )));
            }
        }
        Ok(())
    }
}

impl Beancount {
    /// `entry` in canonical form, its lines ended by `eol` (the line breaks
    /// inside a multi-line string stay as they are: they are its value).
    fn render(&self, entry: &Directive, eol: &str) -> Result<String, EditError> {
        let text = canonicalize_directives(std::iter::once(entry), &self.format)
            .map_err(|e| EditError::NotApplicable(format!("the entry cannot be rendered: {e}")))?;
        let mut text = if eol == "\n" {
            text
        } else {
            let tree = rustledger_parser::parse_structured(&text);
            let mut out = String::with_capacity(text.len() + 16);
            for token in tree
                .descendants_with_tokens()
                .filter_map(NodeOrToken::into_token)
            {
                if token.kind() == SyntaxKind::NEWLINE {
                    out.push_str(eol);
                } else {
                    out.push_str(token.text());
                }
            }
            out
        };
        if !text.ends_with('\n') {
            text.push_str(eol);
        }
        Ok(text)
    }
}

/// The lines (1-based, ascending, each once) of the comments inside an
/// entry: after its content starts at `content_start`, so a same-line comment
/// or a comment line in its body, not the comments above it.
fn comment_lines(source: &str, node: &SyntaxNode, content_start: usize) -> Vec<usize> {
    let mut lines: Vec<usize> = node
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|t| matches!(t.kind(), SyntaxKind::COMMENT | SyntaxKind::PERCENT_COMMENT))
        .map(|t| offset(t.text_range().start()))
        .filter(|&at| at >= content_start)
        .map(|at| source[..at].matches('\n').count() + 1)
        .collect();
    lines.dedup();
    lines
}

/// An insertion of `text` (an entry, ended by `eol`) at `at`, the end of an
/// entry or of the file, with a blank line on each side of it.
fn insert_at_end(source: &str, at: usize, text: &str, eol: &str) -> TextEdit {
    let before = &source[..at];
    let after = &source[at..];
    let mut insert = String::with_capacity(text.len() + 3 * eol.len());
    if !before.is_empty() {
        if !before.ends_with('\n') {
            insert.push_str(eol);
        }
        if !(before.ends_with("\n\n") || before.ends_with("\n\r\n")) {
            insert.push_str(eol);
        }
    }
    insert.push_str(text);
    if !(after.is_empty() || after.starts_with('\n') || after.starts_with("\r\n")) {
        insert.push_str(eol);
    }
    TextEdit::insert(at, insert)
}

/// The line break that ends the entry's first line, if it has one.
fn entry_eol(node: &SyntaxNode) -> Option<&'static str> {
    let content = first_content_token(node)?;
    let start = content.text_range().start();
    node.descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .find(|t| t.kind() == SyntaxKind::NEWLINE && t.text_range().start() >= start)
        .map(|t| {
            if t.text().starts_with('\r') {
                "\r\n"
            } else {
                "\n"
            }
        })
}

/// Where an entry inserted before `node` goes: above the run of comment
/// lines directly over it (no blank line between), which describe it.
fn above_attached_comments(source: &str, node: &SyntaxNode, content_start: usize) -> usize {
    let node_start = offset(node.text_range().start());
    let mut at = content_start;
    while at > node_start {
        let prev = line_start(source, at - 1);
        if prev < node_start || source[prev..at].trim().is_empty() {
            break;
        }
        at = prev;
    }
    at
}

/// The entry-level metadata line of `node` with `key`.
fn find_meta(node: &SyntaxNode, key: &str) -> Option<MetaEntry> {
    node.children()
        .filter_map(MetaEntry::cast)
        .find(|m| m.key().is_some_and(|k| k.text_without_colon() == key))
}

/// The value tokens' range of a metadata line (`None` for an empty value),
/// and where its key ends.
fn meta_value_range(meta: &MetaEntry) -> (Option<std::ops::Range<usize>>, usize) {
    let mut key_end = None;
    let mut range: Option<std::ops::Range<usize>> = None;
    for token in meta
        .syntax()
        .children_with_tokens()
        .filter_map(NodeOrToken::into_token)
    {
        let r = token.text_range();
        match token.kind() {
            SyntaxKind::META_KEY if key_end.is_none() => key_end = Some(offset(r.end())),
            kind if key_end.is_some() && !kind.is_trivia() => {
                let (s, e) = (offset(r.start()), offset(r.end()));
                range = Some(range.map_or(s..e, |old| old.start..e));
            }
            _ => {}
        }
    }
    // Value parts can be nodes too (an amount); take their range in.
    for child in meta.syntax().children() {
        if let Some(r) = content_range(&child) {
            range = Some(range.map_or(r.clone(), |old| old.start.min(r.start)..old.end.max(r.end)));
        }
    }
    (
        range,
        key_end.unwrap_or_else(|| offset(meta.syntax().text_range().end())),
    )
}

/// The range from the first to the last non-trivia token of `node`.
fn content_range(node: &SyntaxNode) -> Option<std::ops::Range<usize>> {
    let mut tokens = node
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|t| !t.kind().is_trivia());
    let first = tokens.next()?;
    let last = tokens.last().unwrap_or_else(|| first.clone());
    Some(offset(first.text_range().start())..offset(last.text_range().end()))
}

/// Where a new entry-level metadata line goes: after the last one, else
/// after the header line.
fn new_meta_at(node: &SyntaxNode) -> usize {
    if let Some(last) = node.children().filter_map(MetaEntry::cast).last() {
        return offset(last.syntax().text_range().end());
    }
    let content_start = first_content_token(node).map(|t| t.text_range().start());
    node.children_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .find(|t| {
            t.kind() == SyntaxKind::NEWLINE
                && content_start.is_some_and(|s| t.text_range().start() >= s)
        })
        .map_or_else(
            || offset(node.text_range().end()),
            |t| offset(t.text_range().end()),
        )
}

/// The indent of the entry's metadata lines, else of its postings, else two
/// spaces.
fn meta_indent(node: &SyntaxNode) -> String {
    let indent_before = |anchor: Option<SyntaxToken>| {
        anchor
            .and_then(|t| t.prev_token())
            .filter(|t| t.kind() == SyntaxKind::WHITESPACE)
            .map(|t| t.text().to_owned())
    };
    let from_meta = node
        .children()
        .filter_map(MetaEntry::cast)
        .find_map(|m| indent_before(m.key().map(|k| k.syntax().clone())));
    from_meta
        .or_else(|| {
            Transaction::cast(node.clone())?
                .postings()
                .find_map(|p| indent_before(first_content_token(p.syntax())))
        })
        .unwrap_or_else(|| "  ".to_owned())
}

/// Refuse a key the parser would not read back as that key.
fn check_key(key: &str) -> Result<(), EditError> {
    let probe = format!("2000-01-01 open Assets:Probe\n  {key}: TRUE\n");
    let parsed = rustledger_parser::parse(&probe);
    let reads_back = parsed.errors.is_empty()
        && parsed.directives.first().is_some_and(|d| {
            let meta = d.value.meta();
            meta.len() == 1 && meta.contains_key(key)
        });
    if reads_back {
        Ok(())
    } else {
        Err(EditError::InvalidKey(key.to_owned()))
    }
}

const fn meta_mut(directive: &mut Directive) -> &mut MetaMap {
    match directive {
        Directive::Transaction(d) => &mut d.meta,
        Directive::Balance(d) => &mut d.meta,
        Directive::Open(d) => &mut d.meta,
        Directive::Close(d) => &mut d.meta,
        Directive::Commodity(d) => &mut d.meta,
        Directive::Pad(d) => &mut d.meta,
        Directive::Event(d) => &mut d.meta,
        Directive::Query(d) => &mut d.meta,
        Directive::Note(d) => &mut d.meta,
        Directive::Document(d) => &mut d.meta,
        Directive::Price(d) => &mut d.meta,
        Directive::Custom(d) => &mut d.meta,
    }
}
