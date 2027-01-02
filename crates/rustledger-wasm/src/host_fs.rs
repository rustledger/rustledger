//! A [`FileSystem`] backed by host callbacks.
//!
//! The loader never touches a filesystem itself — it asks its [`FileSystem`]
//! for files. `DiskFileSystem` answers from the disk, `VirtualFileSystem` from
//! a map handed over in one go, and this one asks the JS host, one path at a
//! time, as the loader walks the include graph.
//!
//! # Why this exists
//!
//! Handing over a map first means the host has to know which files to hand
//! over, which means the host has to walk `include` directives itself — a
//! second, approximate implementation of the thing the loader already does.
//! The MCP server carried one, and it was wrong four separate ways before it
//! was replaced (#2100): globs unexpanded, a file reached twice counted twice,
//! a symlinked include counted twice, a symlinked entry point resolved against
//! the wrong directory. None of those are beancount questions.
//!
//! With this, the host supplies `readFile`, `glob`, `realpath` and `exists` — primitives
//! that encode nothing about beancount — and include semantics have one
//! implementation, the same one `rledger check` runs (#2101).
//!
//! # Why the callbacks live in a `thread_local` and not in the struct
//!
//! [`FileSystem`] requires `Send + Sync`, because the loader hands it to rayon
//! when the backend permits parallel reads. `js_sys::Function` is neither, and
//! this crate is `#![forbid(unsafe_code)]`, so it cannot be asserted away.
//!
//! [`HostFs`] therefore holds NOTHING — a unit struct is `Send + Sync` for
//! free — and reads the callbacks from a thread-local installed for the
//! duration of one call. That mirrors how the WASI component satisfies the
//! same trait for `host.decrypt` (#1667): the capability is an ambient host
//! function, not a handle carried around in the struct.
//!
//! `supports_parallel_read` answers `false`, so the rayon path this bound
//! exists for is never taken here anyway; wasm is single-threaded.

use std::cell::RefCell;
use std::path::{Path, PathBuf};

use rustledger_loader::{FileSystem, LoadError, SourceText, normalize_path_text};
use wasm_bindgen::JsValue;

/// The host functions installed for the duration of one entry-point call.
struct HostCallbacks {
    /// The object the callbacks came from, used as their `this`. A host is
    /// free to write `{ readFile(p) { return this.cache.get(p); } }`, and
    /// calling that with a null receiver breaks it at runtime.
    receiver: JsValue,
    /// `(path: string) => string | null`: contents, or null if the file does
    /// not exist. A throw is not-found too, unless it carries a `code` other
    /// than `ENOENT` (`EACCES`, `EISDIR`, ...): a file that could not be read.
    read_file: js_sys::Function,
    /// `(pattern: string) => string[]` — optional; without it a glob include
    /// reports the same "does not match any files" the disk backend does.
    glob: Option<js_sys::Function>,
    /// `(path: string) => string` — optional. This is where symlink and
    /// case-fold collapsing belongs: the loader de-duplicates by the path this
    /// returns, so a host that answers with a real path gets a file reached
    /// two ways loaded once, for free.
    realpath: Option<js_sys::Function>,
    /// `(path: string) => boolean` — optional. Whether a file exists, asked
    /// of each `document` directive's file (#3621). Without it, a file exists
    /// when `readFile` returns its contents, which reads a whole statement
    /// PDF to answer a yes-or-no question.
    exists: Option<js_sys::Function>,
}

thread_local! {
    static HOST: RefCell<Option<HostCallbacks>> = const { RefCell::new(None) };
}

/// Installs host callbacks for as long as it is alive, and clears them on
/// drop — including on an early return, so a failed load cannot leave a stale
/// callback installed for the next call.
pub struct HostScope;

impl HostScope {
    /// Reads `readFile`, `glob`, `realpath` and `exists` off a JS object and
    /// installs them.
    ///
    /// # Errors
    ///
    /// When `readFile` is absent or is not callable. The others are
    /// optional; the loader degrades the way a backend without them does.
    pub fn install(host: &JsValue) -> Result<Self, String> {
        // Refuse rather than clobber. An inner scope would overwrite the outer
        // one's callbacks and then clear them on drop, leaving the OUTER load
        // to fail with "no host filesystem installed" — a confusing error a
        // long way from its cause. This can only happen if a host callback
        // re-enters, which is legal but not something the loader can be in the
        // middle of.
        let occupied = HOST.with(|h| h.borrow().is_some());
        if occupied {
            return Err(
                "a host filesystem is already installed — a host callback cannot re-enter \
                 `validateWithHost` or `queryWithHost` while a load is in progress"
                    .to_string(),
            );
        }

        let read_file = js_fn(host, "readFile")?
            .ok_or_else(|| "host must provide a `readFile(path) => string | null`".to_string())?;
        let glob = js_fn(host, "glob")?;
        let realpath = js_fn(host, "realpath")?;
        let exists = js_fn(host, "exists")?;

        HOST.with(|h| {
            *h.borrow_mut() = Some(HostCallbacks {
                receiver: host.clone(),
                read_file,
                glob,
                realpath,
                exists,
            });
        });
        Ok(Self)
    }
}

impl Drop for HostScope {
    fn drop(&mut self) {
        HOST.with(|h| {
            *h.borrow_mut() = None;
        });
    }
}

/// Reads an optional function-valued property, erroring when it is present but
/// not callable — a silent skip there would look like an unsupported
/// capability rather than a typo.
fn js_fn(host: &JsValue, name: &str) -> Result<Option<js_sys::Function>, String> {
    let value = js_sys::Reflect::get(host, &JsValue::from_str(name))
        .map_err(|_| format!("could not read `{name}` from the host object"))?;
    if value.is_undefined() || value.is_null() {
        return Ok(None);
    }
    value
        .dyn_into::<js_sys::Function>()
        .map(Some)
        .map_err(|_| format!("host property `{name}` is not a function"))
}

use wasm_bindgen::JsCast;

/// A [`FileSystem`] that asks the JS host for each file as the loader reaches
/// it. See the module docs for why it is a unit struct.
#[derive(Debug)]
pub struct HostFs;

impl HostFs {
    fn call1(f: &js_sys::Function, receiver: &JsValue, arg: &str) -> Result<JsValue, String> {
        f.call1(receiver, &JsValue::from_str(arg)).map_err(|e| {
            e.as_string()
                .unwrap_or_else(|| "host callback threw".to_string())
        })
    }
}

impl FileSystem for HostFs {
    fn read(&self, path: &Path) -> Result<SourceText, LoadError> {
        let display = path.display().to_string();
        // Clone the handle out and DROP the borrow before calling into JS. A
        // callback is free to re-enter — a caching or logging host might — and
        // re-entering while this borrow is live panics the `RefCell`. Cloning
        // a `js_sys::Function` copies a handle, not a function.
        let pair = HOST.with(|h| {
            h.borrow()
                .as_ref()
                .map(|host| (host.read_file.clone(), host.receiver.clone()))
        });
        let (f, receiver) = pair.ok_or_else(|| not_found(path, "no host filesystem installed"))?;
        // A throw carrying an error `code` other than `ENOENT` (Node's `fs`
        // sets `EACCES`, `EISDIR`, ...) is a file the host could not read, NOT a
        // missing one: calling it missing let a query answer without the file
        // (#2861), where `rledger query` and bean-query refuse an include they
        // cannot read. A throw without a `code` stays "not found", the contract
        // these entry points shipped with (v0.22.0).
        let value = f
            .call1(&receiver, &JsValue::from_str(&display))
            .map_err(|thrown| read_failure(path, &thrown))?;
        value
            .as_string()
            .map(SourceText::from)
            // `null` is the host saying it cannot read this path. It is NOT an
            // error to raise here — a missing include is reported against the
            // file that asked for it, with that file's span.
            .ok_or_else(|| not_found(path, "file not found"))
    }

    fn exists(&self, path: &Path) -> bool {
        // Same reason as `read`: the borrow must not span the JS call.
        let pair = HOST.with(|h| {
            h.borrow()
                .as_ref()
                .and_then(|host| host.exists.clone().map(|f| (f, host.receiver.clone())))
        });
        match pair {
            // A throw is "no": the host could not say the file is there.
            Some((f, receiver)) => {
                Self::call1(&f, &receiver, &path.display().to_string()).is_ok_and(|v| v.is_truthy())
            }
            None => self.read(path).is_ok(),
        }
    }

    fn dir_exists(&self, _path: &Path) -> bool {
        // Same answer as the virtual backend: there are no directories to
        // interrogate, and answering `false` would warn on every
        // `option "documents"` root. See `FileSystem::dir_exists`.
        true
    }

    fn is_encrypted(&self, _path: &Path) -> bool {
        // The host hands over contents, not ciphertext; if it wants to serve a
        // `.gpg` ledger it decrypts before returning, as the WASI component's
        // embedder does for `host.decrypt`.
        false
    }

    fn normalize(&self, path: &Path) -> PathBuf {
        let display = path.display().to_string();
        let pair = HOST.with(|h| {
            h.borrow()
                .as_ref()
                .and_then(|host| host.realpath.clone().map(|f| (f, host.receiver.clone())))
        });
        match pair
            .and_then(|(f, r)| Self::call1(&f, &r, &display).ok())
            .and_then(|v| v.as_string())
        {
            Some(real) => PathBuf::from(real),
            // No `realpath`, or the host could not resolve it. Fall back to
            // the loader's textual normalization, so `./j/x` and `j/x` stay
            // ONE file — otherwise the loader reads it twice and doubles
            // everything in it. What this cannot collapse is a symlink or a
            // case-fold, which is what `realpath` is for.
            None => normalize_path_text(path),
        }
    }

    fn normalize_lexical(&self, path: &Path) -> PathBuf {
        // The path as opened, without `realpath`: includes resolve next to a
        // symlink, as beancount resolves them (#2635). `normalize` above
        // stays the file's identity.
        normalize_path_text(path)
    }

    fn supports_parallel_read(&self) -> bool {
        // Never: the callbacks are JS, wasm is single-threaded, and the
        // `Send + Sync` bound this would exercise is satisfied only because
        // the struct is empty.
        false
    }

    fn glob(&self, pattern: &str) -> Result<Vec<PathBuf>, String> {
        // Same reason as `read`: the borrow must not span the JS call.
        let pair = HOST.with(|h| {
            h.borrow()
                .as_ref()
                .and_then(|host| host.glob.clone().map(|f| (f, host.receiver.clone())))
        });
        let Some((f, receiver)) = pair else {
            return Err("glob is not supported by this filesystem".to_string());
        };
        let value = Self::call1(&f, &receiver, pattern)?;
        let array = js_sys::Array::from(&value);
        host_matches(pattern, array.iter().filter_map(|v| v.as_string()))
    }
}

/// The paths a host's `glob` answered with that the loader's own rule matches
/// too (#3518): glob libraries differ on hidden files, and the ledger must not
/// depend on the host's. Pattern and paths get the same clean-up first, which
/// the loader applies to a match anyway. Sorted, as the disk backend's are:
/// the assembled ledger must not depend on the order a host listed in.
fn host_matches(
    pattern: &str,
    answer: impl Iterator<Item = String>,
) -> Result<Vec<PathBuf>, String> {
    rustledger_loader::match_include_glob(
        &normalize_path_text(Path::new(pattern)).to_string_lossy(),
        answer.map(|path| normalize_path_text(Path::new(&path))),
        // A host's paths are compared as text; a wasm target is no Windows
        // target, so `GlobCase::DISK` would be this too (#3526).
        rustledger_loader::GlobCase::Sensitive,
    )
}

/// The load error for a `readFile` that threw `thrown`: an I/O error, which
/// stops a query (`LoadError::blocks_queries`, #2861), when it carries an
/// error `code` other than `ENOENT` (as Node's `fs` sets one), else
/// not-found, as every throw was before.
fn read_failure(path: &Path, thrown: &JsValue) -> LoadError {
    let message = thrown
        .as_string()
        .or_else(|| {
            js_sys::Reflect::get(thrown, &JsValue::from_str("message"))
                .ok()
                .and_then(|m| m.as_string())
        })
        .unwrap_or_else(|| "host callback threw".to_string());
    let code = js_sys::Reflect::get(thrown, &JsValue::from_str("code"))
        .ok()
        .and_then(|c| c.as_string());
    read_failure_from(path, code.as_deref(), &message)
}

/// [`read_failure`]'s decision, apart from the JS value so it is testable
/// natively: no `code`, or `ENOENT`, is not-found; any other code an I/O
/// error.
fn read_failure_from(path: &Path, code: Option<&str>, message: &str) -> LoadError {
    if matches!(code, None | Some("ENOENT")) {
        return not_found(path, message);
    }
    LoadError::Io {
        path: path.to_path_buf(),
        error: std::io::Error::other(message.to_string()),
        include_site: None,
    }
}

fn not_found(path: &Path, message: &str) -> LoadError {
    LoadError::Io {
        path: path.to_path_buf(),
        error: std::io::Error::new(std::io::ErrorKind::NotFound, message.to_string()),
        include_site: None,
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    /// A `readFile` that threw an error `code` other than `ENOENT` is a file
    /// the host could not read, which stops a query (#2861). With no `code`
    /// it stays not-found, which a query answers over, as the shipped
    /// contract promised; so does `ENOENT`.
    #[test]
    fn test_read_failure_blocks_only_on_a_code_other_than_enoent() {
        use std::path::Path;
        let blocks = |code| {
            super::read_failure_from(Path::new("x.beancount"), code, "boom").blocks_queries()
        };
        assert!(!blocks(Some("ENOENT")));
        assert!(blocks(Some("EACCES")));
        assert!(blocks(Some("EISDIR")));
        assert!(!blocks(None));
    }

    /// `HostFs`'s spelling of `path` with no host installed: `normalize` falls
    /// back to the textual normalization when there is no `realpath`, and
    /// `normalize_lexical` always applies it. Both must agree.
    fn spelled(path: &str) -> PathBuf {
        use rustledger_loader::FileSystem;
        let path = std::path::Path::new(path);
        let lexical = super::HostFs.normalize_lexical(path);
        assert_eq!(super::HostFs.normalize(path), lexical, "{}", path.display());
        lexical
    }

    /// A host whose glob also lists hidden files, in its own order and
    /// spelling, gives the matches the disk backend gives.
    #[test]
    fn test_host_matches_leaves_out_hidden_files() {
        let answer = ["./j/b.bean", "j/.a.bean", "j\\a.bean", "j/.git/c.bean"];
        let matches = |pattern| super::host_matches(pattern, answer.map(String::from).into_iter());
        assert_eq!(
            matches("./j/*.bean"),
            Ok(vec![PathBuf::from("j/a.bean"), PathBuf::from("j/b.bean")])
        );
        assert_eq!(matches("j/.*.bean"), Ok(vec![PathBuf::from("j/.a.bean")]));
    }

    /// #3525: a glob above a relative root keeps its `..`, in the pattern and
    /// in the host's answer, so it matches the files outside the root and not
    /// same-named ones inside it.
    #[test]
    fn test_host_matches_keeps_a_leading_dotdot() {
        let answer = ["../j/a.bean", "./../j/b.bean", "j/c.bean"];
        let matched = super::host_matches("../j/*.bean", answer.map(String::from).into_iter());
        assert_eq!(
            matched,
            Ok(vec![
                PathBuf::from("../j/a.bean"),
                PathBuf::from("../j/b.bean")
            ])
        );
    }

    #[test]
    fn the_fallback_collapses_paths_that_name_one_file() {
        // Without a host `realpath`, this is all that keeps `./j/x` and `j/x`
        // from being two entries in the loader's "already loaded" set — and
        // two entries means the file's directives are read twice and every
        // amount in it doubles.
        for spelling in [
            "j/x.beancount",
            "./j/x.beancount",
            "j/./x.beancount",
            "j/y/../x.beancount",
        ] {
            assert_eq!(
                spelled(spelling),
                PathBuf::from("j/x.beancount"),
                "{spelling} names the same file"
            );
        }
        assert_eq!(
            spelled("j\\x.beancount"),
            PathBuf::from("j/x.beancount"),
            "a Windows separator names the same file too"
        );
    }

    #[test]
    fn the_fallback_keeps_an_absolute_path_absolute() {
        assert_eq!(
            spelled("/ledger/./j/../main.beancount"),
            PathBuf::from("/ledger/main.beancount")
        );
        assert_eq!(
            spelled("/ledger/../../main.beancount"),
            PathBuf::from("/main.beancount")
        );
    }

    /// #3525: a `..` above a relative root names a file outside it, so it is
    /// kept. The copy of the normalization this used popped an empty stack,
    /// so `../x/a.bean` was opened as `x/a.bean`.
    #[test]
    fn the_fallback_keeps_a_leading_dotdot() {
        for (spelling, expected) in [
            ("../x/a.bean", "../x/a.bean"),
            ("./../x/a.bean", "../x/a.bean"),
            ("sub/../../x/a.bean", "../x/a.bean"),
            ("../../x/../a.bean", "../../a.bean"),
            ("..\\x\\a.bean", "../x/a.bean"),
        ] {
            assert_eq!(spelled(spelling), PathBuf::from(expected), "{spelling}");
        }
    }
}
