//! The component's WIT contract check (roadmap decision N5).
//!
//! rustledger owns its WIT contract (`crates/rustledger-ffi-component/wit/`,
//! package `rustledger:ledger@X.Y.Z`), not its embedders. This crate compares
//! the contract at two points in history and answers two questions:
//!
//! 1. **Is the new contract a compatible upgrade of the old one?** An embedder
//!    built against the old contract must be able to instantiate the new
//!    component. The verdict comes from the Component Model itself:
//!    [`wit_component::semver_check`] synthesizes a component of each shape
//!    and asks wasmparser's validator whether one can stand in for the other.
//!    That predicate is structural: a component may add exports and drop
//!    imports, and every type and function signature it keeps must be
//!    *identical* (the Component Model has no record-width or variant-width
//!    subtyping).
//! 2. **What changed, item by item?** [`compare`] walks both resolved worlds
//!    and lists every changed function, type, record field, variant case,
//!    enum case and interface, each classified by the same rules, so a
//!    failure names what broke and the release notes can list it.
//!
//! The listing and the verdict are cross-checked: if the validator rejects a
//! change the listing classified as compatible, the validator's error is
//! reported as an unclassified breaking item, so the verdict never rests on
//! this crate's own rules alone.
//!
//! [`Report::version_violation`] then applies the version rule: a breaking
//! change must bump the package's major version (its minor while the major is
//! 0, its patch while both are 0, as Cargo and wasmtime's linker read semver
//! compatibility).
//!
//! Limits: documentation is ignored (a doc-only edit is no change), and a
//! renamed item is reported as a removal plus an addition. Feature-gated
//! (`@unstable`) items are compared as if enabled.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context, Result, bail};
use semver::{Prerelease, Version};
use wit_parser::{
    Function, FunctionKind, Handle, InterfaceId, PackageId, Resolve, SourceMap, Type, TypeDefKind,
    TypeId, TypeOwner, WorldId, WorldItem, WorldKey,
};

/// The contract's directory, relative to the repository root.
pub const WIT_DIR: &str = "crates/rustledger-ffi-component/wit";

/// One WIT source file: its path (for error messages) and its text.
#[derive(Debug, Clone)]
pub struct WitFile {
    /// Path the file is reported under.
    pub path: String,
    /// The file's contents.
    pub contents: String,
}

impl WitFile {
    /// A file from its path and contents.
    pub fn new(path: impl Into<String>, contents: impl Into<String>) -> Self {
        Self {
            path: path.into(),
            contents: contents.into(),
        }
    }
}

/// Reads every `*.wit` file directly inside `dir`.
pub fn read_dir(dir: &Path) -> Result<Vec<WitFile>> {
    let mut files = Vec::new();
    for entry in std::fs::read_dir(dir).with_context(|| format!("reading {}", dir.display()))? {
        let path = entry?.path();
        if path.extension().is_some_and(|e| e == "wit") {
            let contents = std::fs::read_to_string(&path)
                .with_context(|| format!("reading {}", path.display()))?;
            files.push(WitFile::new(path.display().to_string(), contents));
        }
    }
    files.sort_by(|a, b| a.path.cmp(&b.path));
    if files.is_empty() {
        bail!("no .wit files in {}", dir.display());
    }
    Ok(files)
}

/// Whether a change keeps embedders of the old contract working.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    /// An embedder built against the old contract breaks.
    Breaking,
    /// An embedder built against the old contract keeps working.
    Compatible,
}

/// One classified difference between the two contracts.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Change {
    /// Breaking or compatible.
    pub severity: Severity,
    /// Where: `interface`, `interface.item`, or `interface.type.field`.
    pub item: String,
    /// What happened, e.g. `function removed`.
    pub what: String,
}

/// The result of comparing two contracts.
#[derive(Debug, Clone)]
pub struct Report {
    /// The package, `namespace:name`, without its version.
    pub package: String,
    /// The baseline's package version.
    pub base_version: Version,
    /// The current package version.
    pub current_version: Version,
    /// Every difference, breaking ones first.
    pub changes: Vec<Change>,
    /// The Component Model validator's rejection, if it rejected the upgrade.
    pub validator_error: Option<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Dir {
    /// Provided by the embedder: adding a requirement breaks it.
    Import,
    /// Provided by the component: removing something breaks the embedder.
    Export,
}

/// Compares the `base` contract with the `current` one.
pub fn compare(base: &[WitFile], current: &[WitFile]) -> Result<Report> {
    let mut resolve = Resolve::default();
    let (new_pkg, current_version) = push(&mut resolve, current, None)?;
    let package = {
        let n = &resolve.packages[new_pkg].name;
        format!("{}:{}", n.namespace, n.name)
    };
    // Both packages share one name. The baseline is pushed under a pre-release
    // of its own version so the two can coexist in one `Resolve` even when the
    // versions are equal (the case this check exists to catch);
    // `semver_check` clears every version before comparing.
    let (old_pkg, base_version) = push(&mut resolve, base, Some("contract-baseline"))?;
    let old_world = only_world(&resolve, old_pkg)?;
    let new_world = only_world(&resolve, new_pkg)?;

    let mut changes = Vec::new();
    diff_worlds(&resolve, old_world, new_world, &mut changes);
    changes.sort();
    changes.dedup();

    // `semver_check(prev, new)` asks whether a component of shape `prev` can
    // be used where a component of shape `new` is expected. Our question is
    // whether the NEW component can stand in for the OLD one, so the worlds
    // go in swapped.
    let validator_error = wit_component::semver_check(resolve, new_world, old_world)
        .err()
        .map(|e| {
            format!("{e:#}")
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
        });
    if let Some(err) = &validator_error
        && !changes.iter().any(|c| c.severity == Severity::Breaking)
    {
        changes.insert(
            0,
            Change {
                severity: Severity::Breaking,
                item: "(contract)".into(),
                what: format!("rejected by the Component Model validator: {err}"),
            },
        );
    }

    Ok(Report {
        package,
        base_version,
        current_version,
        changes,
        validator_error,
    })
}

fn push(
    resolve: &mut Resolve,
    files: &[WitFile],
    tag: Option<&str>,
) -> Result<(PackageId, Version)> {
    let mut map = SourceMap::new();
    for f in files {
        map.push_str(&f.path, f.contents.clone());
    }
    let mut group = map
        .parse()
        .map_err(|(map, e)| anyhow::anyhow!("{}", e.render(&map)))?;
    let Some(version) = group.main.name.version.clone() else {
        bail!("package {} has no version", group.main.name);
    };
    if let Some(tag) = tag {
        let mut v = version.clone();
        v.pre = Prerelease::new(tag)?;
        group.main.name.version = Some(v);
    }
    let pkg = resolve
        .push_group(group)
        .map_err(|e| anyhow::anyhow!("{e}"))?;
    Ok((pkg, version))
}

fn only_world(resolve: &Resolve, pkg: PackageId) -> Result<WorldId> {
    let worlds = &resolve.packages[pkg].worlds;
    match worlds.len() {
        1 => Ok(*worlds.values().next().expect("len is 1")),
        n => bail!(
            "expected exactly one world in {}, found {n}",
            resolve.packages[pkg].name
        ),
    }
}

/// One import or export of a world.
#[derive(Clone, Copy)]
enum Entry<'a> {
    Interface(InterfaceId),
    Function(&'a Function),
    Type(TypeId),
}

/// A world's items, keyed by a version-free name.
fn entries(resolve: &Resolve, world: WorldId, dir: Dir) -> Vec<(String, Entry<'_>)> {
    let w = &resolve.worlds[world];
    let items = match dir {
        Dir::Import => &w.imports,
        Dir::Export => &w.exports,
    };
    items
        .iter()
        .map(|(key, item)| {
            let name = match key {
                WorldKey::Name(n) => n.clone(),
                WorldKey::Interface(id) => interface_name(resolve, *id),
            };
            match item {
                WorldItem::Interface { id, .. } => (name, Entry::Interface(*id)),
                WorldItem::Function(f) => (name, Entry::Function(f)),
                WorldItem::Type { id, .. } => (name, Entry::Type(*id)),
            }
        })
        .collect()
}

/// `ns:pkg/iface` without the version, or the bare name for an interface
/// declared inline in a world.
fn interface_name(resolve: &Resolve, id: InterfaceId) -> String {
    let iface = &resolve.interfaces[id];
    let name = iface.name.clone().unwrap_or_else(|| "<anonymous>".into());
    match iface.package {
        Some(pkg) => {
            let p = &resolve.packages[pkg].name;
            format!("{}:{}/{name}", p.namespace, p.name)
        }
        None => name,
    }
}

fn diff_worlds(resolve: &Resolve, old: WorldId, new: WorldId, out: &mut Vec<Change>) {
    for dir in [Dir::Import, Dir::Export] {
        let olds = entries(resolve, old, dir);
        let news = entries(resolve, new, dir);
        let side = match dir {
            Dir::Import => "import",
            Dir::Export => "export",
        };
        for (name, o) in &olds {
            let Some((_, n)) = news.iter().find(|(m, _)| m == name) else {
                out.push(Change {
                    // The component no longer needs it, or no longer provides it.
                    severity: if dir == Dir::Export {
                        Severity::Breaking
                    } else {
                        Severity::Compatible
                    },
                    item: name.clone(),
                    what: format!("{side} removed"),
                });
                continue;
            };
            match (o, n) {
                (Entry::Interface(a), Entry::Interface(b)) => {
                    diff_interface(resolve, *a, *b, dir, out);
                }
                (Entry::Function(of), Entry::Function(nf)) => {
                    diff_function(resolve, name, of, nf, out);
                }
                (Entry::Type(a), Entry::Type(b)) => diff_type(resolve, name, *a, *b, out),
                _ => out.push(Change {
                    severity: Severity::Breaking,
                    item: name.clone(),
                    what: format!("{side} changed kind"),
                }),
            }
        }
        for (name, _) in &news {
            if !olds.iter().any(|(m, _)| m == name) {
                out.push(Change {
                    // The embedder must now provide it, or may ignore it.
                    severity: if dir == Dir::Import {
                        Severity::Breaking
                    } else {
                        Severity::Compatible
                    },
                    item: name.clone(),
                    what: format!("{side} added"),
                });
            }
        }
    }
}

fn short(resolve: &Resolve, id: InterfaceId) -> String {
    resolve.interfaces[id]
        .name
        .clone()
        .unwrap_or_else(|| "<anonymous>".into())
}

fn diff_interface(
    resolve: &Resolve,
    old: InterfaceId,
    new: InterfaceId,
    dir: Dir,
    out: &mut Vec<Change>,
) {
    let (oi, ni) = (&resolve.interfaces[old], &resolve.interfaces[new]);
    let iname = short(resolve, new);
    // Something the embedder provides (an import) may lose items, not gain
    // them; something it consumes (an export) may gain items, not lose them.
    let (removed, added) = match dir {
        Dir::Import => (Severity::Compatible, Severity::Breaking),
        Dir::Export => (Severity::Breaking, Severity::Compatible),
    };
    for (name, &old_ty) in &oi.types {
        match ni.types.get(name) {
            Some(&new_ty) => diff_type(resolve, &format!("{iname}.{name}"), old_ty, new_ty, out),
            None => out.push(Change {
                severity: removed,
                item: format!("{iname}.{name}"),
                what: format!("{} removed", kind_word(resolve, old_ty)),
            }),
        }
    }
    for (name, &new_ty) in &ni.types {
        if !oi.types.contains_key(name) {
            out.push(Change {
                // A new type alone requires nothing of either side; a function
                // that uses it is reported on its own.
                severity: Severity::Compatible,
                item: format!("{iname}.{name}"),
                what: format!("{} added", kind_word(resolve, new_ty)),
            });
        }
    }
    for (name, of) in &oi.functions {
        let item = format!("{iname}.{}", display_name(name));
        match ni.functions.get(name) {
            Some(nf) => diff_function(resolve, &item, of, nf, out),
            None => out.push(Change {
                severity: removed,
                item,
                what: "function removed".into(),
            }),
        }
    }
    for (name, nf) in &ni.functions {
        if !oi.functions.contains_key(name) {
            out.push(Change {
                severity: added,
                item: format!("{iname}.{}", display_name(name)),
                what: format!("function added: `{}`", signature(resolve, nf)),
            });
        }
    }
}

/// `[method]session.load` -> `session.load`.
fn display_name(name: &str) -> &str {
    match name.split_once(']') {
        Some((prefix, rest)) if prefix.starts_with('[') => rest,
        _ => name,
    }
}

fn diff_function(
    resolve: &Resolve,
    item: &str,
    old: &Function,
    new: &Function,
    out: &mut Vec<Change>,
) {
    let (o, n) = (signature(resolve, old), signature(resolve, new));
    if o != n {
        out.push(Change {
            severity: Severity::Breaking,
            item: item.to_string(),
            what: format!("signature changed: `{o}` -> `{n}`"),
        });
    }
}

fn signature(resolve: &Resolve, f: &Function) -> String {
    let kind = match &f.kind {
        FunctionKind::Freestanding => "func",
        FunctionKind::AsyncFreestanding => "async func",
        FunctionKind::Getter => "getter",
        FunctionKind::Setter => "setter",
        FunctionKind::MethodGetter(_) => "method getter",
        FunctionKind::MethodSetter(_) => "method setter",
        FunctionKind::StaticGetter(_) => "static getter",
        FunctionKind::StaticSetter(_) => "static setter",
        FunctionKind::Method(_) => "method",
        FunctionKind::AsyncMethod(_) => "async method",
        FunctionKind::Static(_) => "static func",
        FunctionKind::AsyncStatic(_) => "async static func",
        FunctionKind::Constructor(_) => "constructor",
    };
    let params = f
        .params
        .iter()
        .map(|p| format!("{}: {}", p.name, ty(resolve, &p.ty)))
        .collect::<Vec<_>>()
        .join(", ");
    match &f.result {
        Some(r) => format!("{kind}({params}) -> {}", ty(resolve, r)),
        None => format!("{kind}({params})"),
    }
}

fn kind_word(resolve: &Resolve, id: TypeId) -> &'static str {
    match &resolve.types[id].kind {
        TypeDefKind::Type(_) => "type alias",
        k => k.as_str(),
    }
}

/// A type as written at a use site: named types by `interface.name`,
/// anonymous ones structurally.
fn ty(resolve: &Resolve, t: &Type) -> String {
    match t {
        Type::Bool => "bool".into(),
        Type::U8 => "u8".into(),
        Type::U16 => "u16".into(),
        Type::U32 => "u32".into(),
        Type::U64 => "u64".into(),
        Type::S8 => "s8".into(),
        Type::S16 => "s16".into(),
        Type::S32 => "s32".into(),
        Type::S64 => "s64".into(),
        Type::F32 => "f32".into(),
        Type::F64 => "f64".into(),
        Type::Char => "char".into(),
        Type::String => "string".into(),
        Type::ErrorContext => "error-context".into(),
        Type::Id(id) => {
            // A `use`d type is an alias owned by the using interface; name
            // it by its definition (`types.directive`, not `builder.directive`).
            let mut id = *id;
            while let TypeDefKind::Type(Type::Id(next)) = resolve.types[id].kind {
                id = next;
            }
            let td = &resolve.types[id];
            match &td.name {
                Some(name) => match td.owner {
                    TypeOwner::Interface(i) => format!("{}.{name}", short(resolve, i)),
                    TypeOwner::World(_) | TypeOwner::None => name.clone(),
                },
                None => anonymous(resolve, &td.kind),
            }
        }
    }
}

fn opt(resolve: &Resolve, t: Option<&Type>) -> String {
    t.map_or_else(|| "_".into(), |t| ty(resolve, t))
}

fn anonymous(resolve: &Resolve, kind: &TypeDefKind) -> String {
    match kind {
        TypeDefKind::List(t) => format!("list<{}>", ty(resolve, t)),
        TypeDefKind::Map(k, v) => format!("map<{}, {}>", ty(resolve, k), ty(resolve, v)),
        TypeDefKind::FixedLengthList(t, n) => format!("list<{}, {n}>", ty(resolve, t)),
        TypeDefKind::Option(t) => format!("option<{}>", ty(resolve, t)),
        TypeDefKind::Result(r) => {
            format!(
                "result<{}, {}>",
                opt(resolve, r.ok.as_ref()),
                opt(resolve, r.err.as_ref())
            )
        }
        TypeDefKind::Tuple(t) => format!(
            "tuple<{}>",
            t.types
                .iter()
                .map(|t| ty(resolve, t))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        TypeDefKind::Handle(Handle::Own(id)) => format!("own<{}>", ty(resolve, &Type::Id(*id))),
        TypeDefKind::Handle(Handle::Borrow(id)) => {
            format!("borrow<{}>", ty(resolve, &Type::Id(*id)))
        }
        TypeDefKind::Future(t) => format!("future<{}>", opt(resolve, t.as_ref())),
        TypeDefKind::Stream(t) => format!("stream<{}>", opt(resolve, t.as_ref())),
        TypeDefKind::Type(t) => ty(resolve, t),
        TypeDefKind::Record(_)
        | TypeDefKind::Variant(_)
        | TypeDefKind::Enum(_)
        | TypeDefKind::Flags(_)
        | TypeDefKind::Resource
        | TypeDefKind::Unknown => kind.as_str().into(),
    }
}

/// Compares two named type definitions, member by member.
fn diff_type(resolve: &Resolve, item: &str, old: TypeId, new: TypeId, out: &mut Vec<Change>) {
    let (old_kind, new_kind) = (&resolve.types[old].kind, &resolve.types[new].kind);
    let mut push = |item: String, what: String| {
        out.push(Change {
            severity: Severity::Breaking,
            item,
            what,
        });
    };
    let members = |pairs_old: Vec<(String, String)>,
                   pairs_new: Vec<(String, String)>,
                   word: &str,
                   push: &mut dyn FnMut(String, String)| {
        for (name, t) in &pairs_old {
            match pairs_new.iter().find(|(m, _)| m == name) {
                None => push(format!("{item}.{name}"), format!("{word} removed")),
                Some((_, u)) if u != t => {
                    push(
                        format!("{item}.{name}"),
                        format!("{word} type changed: `{t}` -> `{u}`"),
                    );
                }
                Some(_) => {}
            }
        }
        for (name, t) in &pairs_new {
            if !pairs_old.iter().any(|(m, _)| m == name) {
                let shown = if t.is_empty() {
                    String::new()
                } else {
                    format!(": `{t}`")
                };
                push(format!("{item}.{name}"), format!("{word} added{shown}"));
            }
        }
        let common = |v: &[(String, String)], other: &[(String, String)]| {
            v.iter()
                .filter(|(m, _)| other.iter().any(|(k, _)| k == m))
                .map(|(m, _)| m.clone())
                .collect::<Vec<_>>()
        };
        if common(&pairs_old, &pairs_new) != common(&pairs_new, &pairs_old) {
            push(item.to_string(), format!("{word}s reordered"));
        }
    };
    match (old_kind, new_kind) {
        (TypeDefKind::Record(a), TypeDefKind::Record(b)) => {
            let f = |r: &wit_parser::Record| {
                r.fields
                    .iter()
                    .map(|f| (f.name.clone(), ty(resolve, &f.ty)))
                    .collect()
            };
            members(f(a), f(b), "field", &mut push);
        }
        (TypeDefKind::Variant(a), TypeDefKind::Variant(b)) => {
            let f = |v: &wit_parser::Variant| {
                v.cases
                    .iter()
                    .map(|c| {
                        (
                            c.name.clone(),
                            c.ty.map(|t| ty(resolve, &t)).unwrap_or_default(),
                        )
                    })
                    .collect()
            };
            members(f(a), f(b), "case", &mut push);
        }
        (TypeDefKind::Enum(a), TypeDefKind::Enum(b)) => {
            let f = |e: &wit_parser::Enum| {
                e.cases
                    .iter()
                    .map(|c| (c.name.clone(), String::new()))
                    .collect()
            };
            members(f(a), f(b), "case", &mut push);
        }
        (TypeDefKind::Flags(a), TypeDefKind::Flags(b)) => {
            let f = |e: &wit_parser::Flags| {
                e.flags
                    .iter()
                    .map(|c| (c.name.clone(), String::new()))
                    .collect()
            };
            members(f(a), f(b), "flag", &mut push);
        }
        (TypeDefKind::Resource, TypeDefKind::Resource) => {}
        _ => {
            let (a, b) = (definition(resolve, old_kind), definition(resolve, new_kind));
            if a != b {
                push(
                    item.to_string(),
                    format!("definition changed: `{a}` -> `{b}`"),
                );
            }
        }
    }
}

fn definition(resolve: &Resolve, kind: &TypeDefKind) -> String {
    match kind {
        TypeDefKind::Type(t) => format!("type = {}", ty(resolve, t)),
        k => anonymous(resolve, k),
    }
}

/// Whether `current` is a semver-incompatible release relative to `base`.
///
/// That is a higher major, or while the major is 0 a higher minor, or while both are
/// 0 a higher patch. This is the compatibility Cargo uses and wasmtime's
/// linker applies when it matches a versioned import.
#[must_use]
pub const fn is_breaking_bump(base: &Version, current: &Version) -> bool {
    if current.major != base.major {
        return current.major > base.major;
    }
    if base.major > 0 {
        return false;
    }
    if current.minor != base.minor {
        return current.minor > base.minor;
    }
    base.minor == 0 && current.patch > base.patch
}

impl Report {
    /// The breaking changes.
    pub fn breaking(&self) -> impl Iterator<Item = &Change> {
        self.changes
            .iter()
            .filter(|c| c.severity == Severity::Breaking)
    }

    /// The compatible changes.
    pub fn compatible(&self) -> impl Iterator<Item = &Change> {
        self.changes
            .iter()
            .filter(|c| c.severity == Severity::Compatible)
    }

    /// Whether any change breaks embedders of the baseline.
    #[must_use]
    pub fn is_breaking(&self) -> bool {
        self.breaking().next().is_some()
    }

    /// Why the version is wrong for these changes, if it is: the version went
    /// backwards, or a breaking change did not come with a breaking bump.
    #[must_use]
    pub fn version_violation(&self) -> Option<String> {
        let (b, c) = (&self.base_version, &self.current_version);
        if c < b {
            return Some(format!("the package version went backwards: {b} -> {c}"));
        }
        if self.is_breaking() && !is_breaking_bump(b, c) {
            let want = if b.major > 0 {
                format!("{}.0.0", b.major + 1)
            } else if b.minor > 0 {
                format!("0.{}.0", b.minor + 1)
            } else {
                format!("0.0.{}", b.patch + 1)
            };
            return Some(format!(
                "the contract changed incompatibly, but the package version moved {b} -> {c}, \
                 which is semver-compatible; a breaking change needs at least {want}"
            ));
        }
        None
    }

    /// A plain-text report for the terminal and CI logs.
    #[must_use]
    pub fn to_text(&self) -> String {
        let mut s = format!(
            "WIT contract: {}@{} -> @{}\n",
            self.package, self.base_version, self.current_version
        );
        if self.changes.is_empty() {
            s.push_str("no interface change\n");
        }
        for (label, list) in [
            ("BREAKING", self.breaking().collect::<Vec<_>>()),
            ("compatible", self.compatible().collect::<Vec<_>>()),
        ] {
            if !list.is_empty() {
                let _ = writeln!(s, "{label} ({}):", list.len());
                for c in list {
                    let _ = writeln!(s, "  {}: {}", c.item, c.what);
                }
            }
        }
        match &self.validator_error {
            Some(e) => {
                let _ = writeln!(s, "Component Model validator: incompatible ({e})");
            }
            None => s.push_str("Component Model validator: compatible\n"),
        }
        match self.version_violation() {
            Some(v) => {
                let _ = writeln!(s, "FAIL: {v}");
            }
            None => s.push_str("OK: the package version matches the changes\n"),
        }
        s
    }

    /// The release-notes section: the breaking changes as a list, and the
    /// compatible ones folded underneath. Empty when nothing changed.
    #[must_use]
    pub fn to_markdown(&self) -> String {
        if self.changes.is_empty() {
            return String::new();
        }
        let (p, b, c) = (&self.package, &self.base_version, &self.current_version);
        let mut s = String::new();
        let breaking: Vec<_> = self.breaking().collect();
        let compatible: Vec<_> = self.compatible().collect();
        if breaking.is_empty() {
            let _ = writeln!(
                s,
                "## WIT contract (`{p}@{b}` -> `@{c}`)\n\n\
                 No breaking change: an embedder built against `@{b}` keeps working.\n"
            );
        } else {
            let _ = writeln!(
                s,
                "## Breaking WIT contract changes (`{p}@{b}` -> `@{c}`)\n\n\
                 An embedder built against `@{b}` must be updated for these \
                 before it can load this release's component:\n"
            );
            for ch in &breaking {
                let _ = writeln!(s, "- `{}`: {}", ch.item, ch.what);
            }
            s.push('\n');
        }
        if !compatible.is_empty() {
            let _ = writeln!(
                s,
                "<details><summary>Compatible WIT additions ({})</summary>\n",
                compatible.len()
            );
            for ch in &compatible {
                let _ = writeln!(s, "- `{}`: {}", ch.item, ch.what);
            }
            s.push_str("\n</details>\n");
        }
        s
    }
}

/// Collects the contract's `*.wit` files as of a git revision, or `None`
/// when the directory does not exist there.
pub fn read_git_ref(repo: &Path, rev: &str) -> Result<Option<Vec<WitFile>>> {
    let git = |args: &[&str]| -> Result<String> {
        let out = std::process::Command::new("git")
            .arg("-C")
            .arg(repo)
            .args(args)
            .output()
            .context("running git")?;
        if !out.status.success() {
            bail!(
                "git {} failed: {}",
                args.join(" "),
                String::from_utf8_lossy(&out.stderr).trim()
            );
        }
        Ok(String::from_utf8(out.stdout)?)
    };
    git(&[
        "rev-parse",
        "--verify",
        "--quiet",
        &format!("{rev}^{{commit}}"),
    ])
    .with_context(|| format!("unknown revision {rev}"))?;
    let listing = git(&["ls-tree", "--name-only", rev, &format!("{WIT_DIR}/")])?;
    let names: BTreeSet<&str> = listing
        .lines()
        .filter(|l| Path::new(l).extension().is_some_and(|e| e == "wit"))
        .collect();
    if names.is_empty() {
        return Ok(None);
    }
    names
        .into_iter()
        .map(|path| {
            Ok(WitFile::new(
                format!("{rev}:{path}"),
                git(&["show", &format!("{rev}:{path}")])?,
            ))
        })
        .collect::<Result<Vec<_>>>()
        .map(Some)
}
